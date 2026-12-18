---
title: Neural Boolean Gates
marimo-version: 0.23.16
---

# Learning Boolean gates inside an exact token machine

This notebook comes from
[discopy/discopy#677](https://github.com/discopy/discopy/pull/677), a line of
experiments on neural lambda terms started in
[discopy/discopy#401](https://github.com/discopy/discopy/pull/401), and the
[Church arithmetic notebook](neural-church.html) generalises it.

Linear lambda calculus is PTIME-complete: Mairson (JFP 2002) encodes
Boolean logic as linear terms, so any circuit becomes a term whose normal
form is its output. This notebook builds the geometry-of-interaction
token machine for linear terms as a **fixed, parameter-free function** —
auxiliary entry pushes a one-hot of its port, principal entry pops and
routes — and checks that Böhm-tree readback is then *exact by
construction* on constant-less maps. All the learning concentrates in the
constants: the gates `xor, and, or, nand, nor, mux` are opaque boxes whose
required behaviour, by GoI compositionality, is their reference term's own
execution formula — a plain function from incoming token stack to outgoing
token stack, learnable by supervised regression in seconds of JAX.

The result, asserted cell by cell: the trained boxes decode every truth
table exactly, compose into never-seen half adders exactly, and — pointing
the decoder at the eta-expansion `λp.λq.gate(p)(q)`, or `λs.λa.λb.mux(s)(a)(b)`
for the one gate of arity three — the machine **reads back the Mairson
lambda term of every gate from its learned weights**, node by node.

```python {.marimo}
import random
import time
from functools import partial

import marimo as mo

import jax
import jax.numpy as jnp
import numpy as np

from discopy import symmetric
from discopy.closed.copydiscard import (
    Lambda, Application, Constant, Ty, Unitype, Variable)
from discopy.python.finset import Permutation

o = Ty(Unitype())
```

## Mairson's linear encoding

Booleans are pairs — the first component is the value, the second is
garbage that preserves linearity — and the garbage collector `gid` turns a
boolean into the identity. Every bound variable occurs exactly once, so
the maps are pure gamma: `to_map`, the one of the [Church
notebook](neural-church.html), produces only `@` and `λ` nodes on them, and a
univalent box for each constant. A Böhm tree is read off a term by
`reduce` and flattened by `tree_nodes` into a table
`{address: (binders, head, arity)}`, which is what the machine will have to
reproduce.

```python {.marimo}
true = o(lambda x: o(lambda y: o(lambda z: z(x)(y))))
false = o(lambda x: o(lambda y: o(lambda z: z(y)(x))))
pair = o(lambda x: o(lambda y: o(lambda z: z(x)(y))))
identity = o(lambda x: x)
gid = o(lambda b: b(identity)(identity)(identity))
collect = o(lambda u: o(lambda v: gid(v)(u)))
not_ = o(lambda p: o(lambda x: o(lambda y: p(y)(x))))
and_ref = o(lambda p: o(lambda q: p(q)(false)(collect)))
or_ref = o(lambda p: o(lambda q: p(true)(q)(collect)))
copy = o(lambda p: p(pair(true)(true))(pair(false)(false))(o(
    lambda u: o(lambda v: u(o(lambda u1: o(lambda u2: v(o(
        lambda v1: o(lambda v2: pair(gid(v1)(u1))(gid(v2)(u2))))))))))))
xor_ref = o(lambda p: o(lambda q: copy(q)(o(lambda q1: o(lambda q2:
    p(not_(q1))(q2)(collect))))))
nand_ref = o(lambda p: o(lambda q: not_(and_ref(p)(q))))
nor_ref = o(lambda p: o(lambda q: not_(or_ref(p)(q))))
mux_ref = o(lambda s: o(lambda a: o(lambda b: s(a)(b)(collect))))

bits = {0: false, 1: true}
GATES = {
    "xor": (o("xor"), xor_ref, 2, lambda a, b: a ^ b),
    "and": (o("and"), and_ref, 2, lambda a, b: a & b),
    "or": (o("or"), or_ref, 2, lambda a, b: a | b),
    "nand": (o("nand"), nand_ref, 2, lambda a, b: 1 - (a & b)),
    "nor": (o("nor"), nor_ref, 2, lambda a, b: 1 - (a | b)),
    "mux": (o("mux"), mux_ref, 3, lambda s, a, b: a if s else b)}


def inputs_of(arity):
    return [tuple((n >> k) & 1 for k in reversed(range(arity)))
            for n in range(2 ** arity)]


def apply_all(head, args):
    for arg in args:
        head = head(arg)
    return head


def eta(head, arity):
    """The eta-expansion of a head of the given arity, e.g. λp.λq.f(p)(q)."""
    xs = [Variable(f"p{k}", o) for k in range(arity)]
    body = apply_all(head, xs)
    for var in reversed(xs):
        body = Lambda(var, body)
    return body


def tree_nodes(term):
    """The Böhm tree of a term, as {address: (binders, head, arity)}."""
    result = {}

    def walk(tree, address, scope):
        result[address] = (
            len(tree.variables) - scope, tree.head, len(tree.spine))
        for j in range(len(tree.spine)):
            walk(tree[j], address + (j, ), len(tree.variables))
    walk(term.reduce(), (), 0)
    return result


x = symmetric.Ty("x")


def to_map(term):
    """The map of a closed almost-linear term, its root the one output."""
    boxes, wires = [], []

    def node(name, dom, cod):
        boxes.append(symmetric.Box(name, dom, cod))
        return len(boxes) - 1

    def wire(term, target):
        if isinstance(term, Variable):
            return [(term, target)]
        if isinstance(term, Constant):
            wires.append(((node(term.name, x[:0], x), 0), target))
            return []
        if isinstance(term, Application):
            index = node("@", x @ x, x)
            wires.append(((index, 2), target))
            return wire(term.function, (index, 0))\
                + wire(term.argument, (index, 1))
        if isinstance(term, Lambda):
            index = node("λ", x, x @ x)
            wires.append(((index, 1), target))
            occurrences = wire(term.body, (index, 0))
            ports = [port for var, port in occurrences if var == term.var]
            if not ports:
                wires.append(((index, 2), (node("ε", x, x[:0]), 0)))
            elif len(ports) == 1:
                wires.append(((index, 2), ports[0]))
            else:
                delta = node("δ", x, x ** len(ports))
                wires.append(((index, 2), (delta, 0)))
                wires.extend(((delta, 1 + k), port)
                             for k, port in enumerate(ports))
            return [(var, port) for var, port in occurrences
                    if var != term.var]
        raise TypeError(f"Expected an almost-linear term, got {term}.")

    if wire(term, None):
        raise ValueError(f"Expected a closed term, got {term}.")
    starts = [0]
    for box in boxes:
        starts.append(starts[-1] + len(box.dom) + len(box.cod))

    def global_index(port):
        if port is None:
            return starts[-1]
        index, position = port
        box = boxes[index]
        return starts[index] + symmetric.CMap.logical_order(
            len(box.dom), len(box.cod))[position]

    edges = Permutation.from_transpositions(
        [(global_index(s), global_index(t)) for s, t in wires],
        starts[-1] + 1)
    return symmetric.CMap(x[:0], x, boxes, edges)


for _name, (_, _ref, _arity, _op) in GATES.items():
    for _args in inputs_of(_arity):
        _term = apply_all(_ref, [bits[_bit] for _bit in _args])
        assert tree_nodes(_term) == tree_nodes(bits[_op(*_args)])
    assert {box.name for box in to_map(_ref).boxes} == {"@", "λ"}
print("truth tables of the six reference gates, pure gamma maps: OK")
```

## The exact token machine

One token, one stack. The two rules are fixed and parameter-free:

* entering a box through an **auxiliary** port pushes the symbol of that
  port and exits through the principal;
* entering through the **principal** pops the top symbol and routes the
  rest out of the auxiliary it names — *by index, whichever kind pushed
  it*: a beta redex is a principal-principal cut, so `@`-pushed symbols
  are popped by `λ` boxes, and that is exactly beta reduction.

The machine also keeps the **watermark**, the lowest depth the stack falls
to on the way: the rows below it ride through untouched. An opaque box is a
strategy that answers a stack with the stack it exits with and the depth it
read down to, so the watermark stays exact through boxes.

Böhm-tree readback is game semantics made operational. Probing a node
with `EntryPath + [λ0×pad]` returns

```
reverse(climb(μ)) + [λ0×l, λ1, @0×k, λ0×(pad−n)]
```

where `n` is the node's binder count, `k` its arity, `μ` the ancestor
whose chain binds its head at local position `l`, and `climb(μ)` — the
bounce's push-sequence ascending back to the root — is fully predictable
from already-decoded ancestors. `EntryPath` and `HeadPath` build
recursively exactly as the decoder walks the tree, so extraction is
deterministic and exact. It stops after `max_nodes` nodes, and raises
rather than return a truncated tree when nodes are still waiting.

```python {.marimo}
ROLES = {"@": (0, (2, 1)), "λ": (1, (0, 2))}
L0, L1, A0, A1 = ("λ", 0), ("λ", 1), ("@", 0), ("@", 1)


def port_table(cmap):
    """The ports of each node in logical order, and the node of each port."""
    box_ports, table, start = [], {}, len(cmap.dom)
    for index, box in enumerate(cmap.boxes):
        box_ports.append(tuple(
            start + offset for offset in cmap.logical_order(
            len(box.dom), len(box.cod))))
        start += len(box.dom) + len(box.cod)
        for wire, port in enumerate(box_ports[-1]):
            table[port] = (index, box.name, wire)
    return box_ports, table


def run(cmap, stack, boxes=None, max_steps=5_000_000):
    """Run the token from the root: its exit stack, or ``None``, and the
    depth the stack was read down to."""
    root, (box_ports, table) = cmap.n_ports - 1, port_table(cmap)
    edges = [cmap.edges[i] for i in range(cmap.n_ports)]
    port, stack, low = edges[root], tuple(stack), len(stack)
    for _ in range(max_steps):
        if port == root:
            return stack, low
        if port not in table:
            return None, low
        index, name, wire = table[port]
        if name in ROLES:
            principal, auxes = ROLES[name]
            if wire == principal:
                if not stack:
                    return None, 0
                (_, j), stack = stack[0], stack[1:]
                low, out_wire = min(low, len(stack)), auxes[j]
            else:
                stack = ((name, auxes.index(wire)), ) + stack
                out_wire = principal
        else:
            answer = boxes[name](stack)
            if answer is None:
                return None, low
            low = min(low, len(stack) - answer[1])
            stack, out_wire = answer[0], wire
        port = edges[box_ports[index][out_wire]]
    return None, low


def strip_run(seq, symbol):
    count = 0
    while count < len(seq) and seq[count] == symbol:
        count += 1
    return count, seq[count:]


def parse_own(rest, pad):
    local, rest = strip_run(rest, L0)
    if not rest or rest[0] != L1:
        return None
    arity, rest = strip_run(rest[1:], A0)
    tail, rest = strip_run(rest, L0)
    return None if rest else (local, arity, pad - tail)


def extract(cmap, pad=12, max_nodes=100, max_steps=5_000_000, boxes=None):
    """Exact Böhm-tree readback: {address: (binders, head, arity)}."""
    nodes, entry_paths, head_paths = {}, {}, {}
    scopes, level_of, mu_of = {}, {}, {}

    def climb(node):
        if node == ():
            return ()
        parent = node[:-1]
        hops = (A1, ) + (A0, ) * node[-1] + (L1, )
        local = level_of[parent] - scopes[mu_of[parent][:-1]]\
            if mu_of[parent] else level_of[parent]
        return hops + (L0, ) * local + climb(mu_of[parent])

    todo = [((), ())]
    while todo and len(nodes) < max_nodes:
        address, entry = todo.pop(0)
        response, _ = run(cmap, entry + (L0, ) * pad,
                          max_steps=max_steps, boxes=boxes)
        parsed = None
        if response is not None:
            candidates = sorted(
                [address[:d] for d in range(len(address), -1, -1)],
                key=lambda mu: -len(climb(mu)))
            for mu in candidates:
                junk = tuple(reversed(climb(mu)))
                own = parse_own(response[len(junk):], pad)\
                    if response[:len(junk)] == junk else None
                if own is not None:
                    parsed = (mu, ) + own
                    break
        if parsed is None:
            nodes[address] = None
            continue
        mu, local, arity, n_binders = parsed
        scopes[address] = (scopes[address[:-1]] if address else 0) + n_binders
        level = (scopes[mu[:-1]] if mu else 0) + local
        nodes[address] = (n_binders, level, arity)
        level_of[address], mu_of[address] = level, mu
        entry_paths[address] = entry
        head_paths[address] = entry_paths[mu] + (L0, ) * local + (L1, )
        for j in range(arity):
            todo.append((address + (j, ),
                         head_paths[address] + (A0, ) * j + (A1, )))
    if todo:
        raise RuntimeError(
            f"The Böhm tree has more than max_nodes={max_nodes} nodes.")
    return nodes
```

The machine is exact on every constant-less linear term: the Boolean
encodings and twenty random closed linear terms, checked against syntactic
beta reduction. A tree larger than the cap raises.

```python {.marimo}
def random_linear_term(size, rng, retries=2000):
    """A random closed linear lambda term with ``size`` internal nodes."""
    counter = [0]

    def fresh():
        counter[0] += 1
        return Variable(f"v{counter[0]}", o)

    def sample(size, free):
        if size == 0:
            return free[0] if len(free) == 1 else None
        if not free or rng.random() < 0.45:
            var = fresh()
            body = sample(size - 1, free + [var])
            return None if body is None else Lambda(var, body)
        rng.shuffle(free)
        cut = rng.randint(0, len(free))
        split = rng.randint(0, size - 1)
        func = sample(split, free[:cut])
        if func is None:
            return None
        args = sample(size - split - 1, free[cut:])
        return None if args is None else func(args)

    for _ in range(retries):
        term = sample(size, [])
        if term is not None:
            return term
    raise ValueError(f"Could not sample a linear term of size {size}.")


_rng = random.Random(0)
_suite = [true, false, not_(true), gid(true), copy(true), copy(false),
          pair(true)(false), xor_ref(bits[1])(bits[0])]
_suite += [random_linear_term(2 * _rng.randint(1, 5) + 1, _rng)
           for _ in range(20)]
for _term in _suite:
    assert extract(to_map(_term)) == tree_nodes(_term), _term
try:
    extract(to_map(copy(true)), max_nodes=1)
    raise AssertionError("a truncated tree went through")
except RuntimeError:
    pass
print(f"exact Böhm-tree readback, zero parameters: "
      f"{len(_suite)}/{len(_suite)}; the node cap raises")
```

The same machine vectorizes to JAX: stacks become one-hot arrays
`(L, D)`, routing multiplies by the popped head's channels (exact on
one-hots, differentiable in general), and `lax.scan` over rounds jit-fuses
the whole map into one XLA program — the QNLP trick applied to the
execution formula. We keep the discrete machine below because it is the
faster harness for *this* notebook's supervised pipeline; the JAX machine
is what end-to-end gradient experiments plug into.

```python {.marimo}
L, D = 48, 4
SYM = {L0: 0, L1: 1, A0: 2, A1: 3}
INV = {v: k for k, v in SYM.items()}


def push_v(stack, symbol):
    top = jnp.broadcast_to(symbol, stack.shape[:-2] + (1, D))
    return jnp.concatenate([top, stack[..., :-1, :]], axis=-2)


def pop_v(stack):
    zero = jnp.zeros_like(stack[..., :1, :])
    return stack[..., 0, :], jnp.concatenate(
        [stack[..., 1:, :], zero], axis=-2)


def gamma_step(kind, x_p, a_p, x_auxes, a_auxes):
    sym = [jnp.eye(D)[SYM[(kind, j)]] for j in range(2)]
    out_p = sum(a[..., None, None] * push_v(stack, s)
                for stack, a, s in zip(x_auxes, a_auxes, sym))
    head, tail = pop_v(x_p)
    outs, acts = [], []
    for j in range(2):
        weight = a_p * (head[..., SYM[("λ", j)]] + head[..., SYM[("@", j)]])
        outs.append(weight[..., None, None] * tail)
        acts.append(weight)
    return out_p, sum(a_auxes), outs, acts


def machine(cmap, rounds):
    """The jitted machine: queries ``(Q, L, D)`` to answers and activity."""
    root = cmap.n_ports - 1
    entry = int(cmap.edges[root])
    box_ports, _ = port_table(cmap)
    boxes = list(zip([box.name for box in cmap.boxes], box_ports))
    edges = np.array([cmap.edges[p] for p in range(cmap.n_ports)])
    n_ports = cmap.n_ports

    @jax.jit
    def respond(queries):
        q = queries.shape[0]
        stacks = jnp.zeros((q, n_ports, L, D)).at[:, entry].set(queries)
        acts = jnp.zeros((q, n_ports)).at[:, entry].set(1.)

        def body(state, _):
            stacks, acts = state
            out_s = [jnp.zeros_like(stacks[:, 0])] * n_ports
            out_a = [jnp.zeros_like(acts[:, 0])] * n_ports
            for name, ports in boxes:
                principal, auxes = ROLES[name]
                p, a0, a1 = (ports[principal],
                             ports[auxes[0]], ports[auxes[1]])
                o_p, oa_p, (o_0, o_1), (oa_0, oa_1) = gamma_step(
                    name, stacks[:, p], acts[:, p],
                    [stacks[:, a0], stacks[:, a1]],
                    [acts[:, a0], acts[:, a1]])
                for port, s, a in [(p, o_p, oa_p), (a0, o_0, oa_0),
                                   (a1, o_1, oa_1)]:
                    out_s[port] = out_s[port] + s
                    out_a[port] = out_a[port] + a
            outgoing = jnp.stack(out_s, axis=1)[:, edges]
            outgoing_a = jnp.stack(out_a, axis=1)[:, edges]
            outgoing = outgoing.at[:, root].add(stacks[:, root])
            outgoing_a = outgoing_a.at[:, root].add(acts[:, root])
            return (outgoing, outgoing_a), None

        (stacks, acts), _ = jax.lax.scan(
            body, (stacks, acts), None, length=rounds)
        return stacks[:, root], acts[:, root]
    return respond


def encode(symbols):
    stack = np.zeros((L, D))
    for row, s in enumerate(symbols):
        stack[row, SYM[s]] = 1.
    return stack


def decode_stack(stack, activity):
    if activity < 0.5:
        return None
    symbols = []
    for row in np.asarray(stack):
        if row.sum() < 0.5:
            break
        symbols.append(INV[int(row.argmax())])
    return tuple(symbols)


_start, _map = time.time(), to_map(copy(true))
_response, _activity = machine(_map, rounds=2048)(
    jnp.asarray(encode((L0, ) * 12))[None])
assert decode_stack(_response[0], float(_activity[0]))\
    == run(_map, (L0, ) * 12)[0]
print(f"the jitted machine agrees with the discrete one "
      f"({time.time() - _start:.1f}s compile+run, "
      f"{len(_map.boxes)} boxes, 2048 fused rounds)")
```

## GoI compositionality: the box's job is its term's execution formula

A gate in a circuit map is a single univalent box. What must it do? By
compositionality of the execution formula, exactly what its reference
term's map does through its root port. So an **oracle box** that runs the
reference map on every incoming token makes the hybrid machine exact — and
every oracle call is a labelled training example ``stack_in -> stack_out``
for the learned box.

Two things make the dataset small and the learning easy:

* **the watermark**: the rows below the read depth ride through
  untouched, so a visit reduces to the **rule** ``in[:read] -> head`` with
  ``out = head + in[read:]``. Since the run only depends on the rows it
  reads, a rule answers every later visit whose stack starts with its
  prefix: the oracle runs its reference map only on a visit that no rule
  answers yet, so the rules it records are prefix-free, and the visits
  are counted without being run again. The oracle also keeps the top
  `T = 16` rows of each visit with its read depth: the window a learned
  box will read;
* **structural boxes**: `copy`, `pair` and `not` are boxed too. GoI paths
  grow exponentially through inlined wiring (the classical cost of the
  unmemoized interaction machine), while a box answers in one step.

The training circuits are truth-table applications, partial applications
with one open slot, and gate outputs under `not`/`pair`/`copy` and
two-gate compositions. Half adders and the eta-expansions of the gates are
held out.

```python {.marimo}
T = 16


class Oracle:
    """The execution formula of a reference map, as a box that records
    its visits as watermarked rules, and the top ``T`` rows of each visit
    with its read depth."""

    def __init__(self, ref_map):
        self.ref_map, self.rules, self.windows = ref_map, {}, {}
        self.visits = 0

    def __call__(self, stack):
        self.visits += 1
        answer = self.lookup(stack)
        if answer is None:
            answer, low = run(self.ref_map, stack)
            if answer is None:
                return None
            read = len(stack) - low
            head = answer[:len(answer) - low]
            assert answer[len(head):] == stack[read:]
            assert not any(key[:read] == stack[:read] for key in self.rules)
            self.rules[stack[:read]] = head
            answer = (answer, read)
        self.windows[stack[:T]] = answer[1]
        return answer

    def lookup(self, stack):
        for read in range(len(stack) + 1):
            if stack[:read] in self.rules:
                return self.rules[stack[:read]] + stack[read:], read
        return None


STRUCTURAL = {"copy": copy, "pair": pair, "not": not_}
copy_box, pair_box, not_box = (o(name) for name in STRUCTURAL)
ORACLES = {name: Oracle(to_map(ref)) for name, ref in STRUCTURAL.items()}
ORACLES.update({name: Oracle(to_map(ref))
                for name, (_, ref, _, _) in GATES.items()})


def circuits():
    out = []
    for name, (c, r, arity, op) in GATES.items():
        for args in inputs_of(arity):
            terms = [bits[bit] for bit in args]
            out.append((apply_all(c, terms), apply_all(r, terms)))
        for slot in range(arity):
            for bit in (0, 1):
                filled = [bits[bit]] * (arity - 1)

                def build(head, slot=slot, filled=filled):
                    return o(lambda hole: apply_all(
                        head, filled[:slot] + [hole] + filled[slot:]))
                out.append((build(c), build(r)))
    for name in ("xor", "and", "or"):
        c, r, _, op = GATES[name]
        for a in (0, 1):
            for b in (0, 1):
                ca, cb = bits[a], bits[b]
                out += [(not_box(c(ca)(cb)), not_(r(ca)(cb))),
                        (pair_box(c(ca)(cb))(ca), pair(r(ca)(cb))(ca)),
                        (copy_box(c(ca)(cb)), copy(r(ca)(cb)))]
    for a in (0, 1):
        out += [(not_box(bits[a]), not_(bits[a])),
                (copy_box(bits[a]), copy(bits[a]))]
        for b in (0, 1):
            out.append((pair_box(bits[a])(bits[b]), pair(bits[a])(bits[b])))
    for n1, n2 in [("xor", "and"), ("and", "or"), ("or", "xor"),
                   ("nand", "xor"), ("nor", "and"), ("xor", "nand")]:
        c1, r1 = GATES[n1][0], GATES[n1][1]
        c2, r2 = GATES[n2][0], GATES[n2][1]
        for a in (0, 1):
            for b in (0, 1):
                for bit in (0, 1):
                    out.append((c1(c2(bits[a])(bits[b]))(bits[bit]),
                                r1(r2(bits[a])(bits[b]))(bits[bit])))
    return out


_start, training = time.time(), circuits()
for _term, _reference in training:
    assert extract(to_map(_term), boxes=ORACLES) == tree_nodes(_reference)
print(f"hybrid extraction with oracle boxes: {len(training)}/"
      f"{len(training)} exact ({time.time() - _start:.0f}s)")
```

## From visits to a few dozen rules

The watermark collapses the visits: rows below the read depth are
provably unread, so the strategies are tiny — this is the gate's *innocent
strategy* in game-semantics terms, and its finiteness is why the gates are
learnable at all.

```python {.marimo}
RULES = {name: ORACLES[name].rules for name in GATES}
for _name in GATES:
    assert ORACLES[_name].visits > len(RULES[_name]) > 0
    print(f"{_name}: {ORACLES[_name].visits} visits"
          f" -> {len(RULES[_name])} rules")
```

## Training the gates in JAX

Each gate is a two-layer MLP predicting ``(read depth, rewritten head)``
from the top `T = 16` rows of the stack, its window; the machine appends
the untouched tail itself. It trains on the rules and on the window of
every visit the oracle answered, half of them with the rows below the read
depth replaced by a random stack, which teaches the net that they are
unread: the invariance that makes open-term traffic (the eta probes below)
decode correctly. The whole training loop is one `lax.scan`. The net must
answer every visited window exactly; on random stacks below each rule it
is measured, not required to be exact. `xor`, with the most rules, gets
twice the steps.

```python {.marimo}
HEAD_ROWS, BLANK = 22, D
N_CLASSES = D + 1


def grid(symbols, rows):
    out = np.full(rows, BLANK, dtype=np.int32)
    for row, s in enumerate(symbols[:rows]):
        out[row] = SYM[s]
    return out


def forward(params, xs):
    h = jax.nn.one_hot(xs, N_CLASSES).reshape(xs.shape[0], -1)
    for depth, (w, b) in enumerate(params):
        h = h @ w + b
        if depth + 1 < len(params):
            h = jax.nn.relu(h)
    return h[:, :T + 1], h[:, T + 1:].reshape(-1, HEAD_ROWS, N_CLASSES)


def loss_fn(params, xs, read, head):
    read_logits, head_logits = forward(params, xs)
    ce_read = -jax.nn.log_softmax(read_logits)[
        jnp.arange(xs.shape[0]), read]
    ce_head = -jnp.take_along_axis(
        jax.nn.log_softmax(head_logits, axis=-1),
        head[..., None], axis=-1)[..., 0]
    return ce_read.mean() + ce_head.mean() * HEAD_ROWS


def augment(key, xs, read, rate=1.):
    """Fill the rows below the read depth of a fraction ``rate`` of the
    windows with a random stack: random symbols to a random depth, then
    blanks."""
    k1, k2, k3 = jax.random.split(key, 3)
    depth = jax.random.randint(k1, read.shape, read, T + 1)
    noise = jax.random.randint(k2, xs.shape, 0, D)
    rows = jnp.arange(T)[None, :]
    fill = (rows >= read[:, None]) & jax.random.bernoulli(
        k3, rate, read.shape)[:, None]
    return jnp.where(fill, jnp.where(rows < depth[:, None], noise, BLANK), xs)


@partial(jax.jit, static_argnames=("steps", "batch"))
def fit(params, key, xs, read, head, steps, batch):
    """Adam on random batches of the rules, under random unread rows."""
    def body(carry, step):
        params, (m, v), key = carry
        key, k1, k2 = jax.random.split(key, 3)
        idx = jax.random.randint(k1, (batch, ), 0, xs.shape[0])
        grads = jax.grad(loss_fn)(params, augment(
            k2, xs[idx], read[idx], rate=.5), read[idx], head[idx])
        m = jax.tree.map(lambda a, g: 0.9 * a + 0.1 * g, m, grads)
        v = jax.tree.map(lambda a, g: 0.999 * a + 0.001 * g * g, v, grads)
        lr = jnp.where(step < 0.8 * steps, 1e-3, 2e-4)
        c1, c2 = 1 - 0.9 ** step, 1 - 0.999 ** step
        params = jax.tree.map(
            lambda p, mm, vv: p - lr * (mm / c1)
            / (jnp.sqrt(vv / c2) + 1e-8), params, m, v)
        return (params, (m, v), key), None

    zeros = jax.tree.map(jnp.zeros_like, params)
    (params, _, _), _ = jax.lax.scan(
        body, (params, (zeros, zeros), key), jnp.arange(1, steps + 1))
    return params


def accuracy(params, xs, read, head):
    """The rate of exact answers."""
    read_logits, head_logits = forward(params, xs)
    return np.mean(np.asarray((read_logits.argmax(-1) == read)
                              & (head_logits.argmax(-1) == head).all(axis=1)))


def train_gate(oracle, key, hidden=256, steps=3000, batch=512):
    """Train on the rules and the visited windows, half of them under
    random unread rows: return the net, its accuracy on the windows and
    on 512 draws of random unread rows below each rule."""
    stacks = sorted(oracle.rules) + sorted(oracle.windows)
    read = [len(k) for k in sorted(oracle.rules)]\
        + [oracle.windows[w] for w in sorted(oracle.windows)]
    head = jnp.asarray(np.stack([
        grid(oracle.rules[s[:r]], HEAD_ROWS) for s, r in zip(stacks, read)]))
    xs = jnp.asarray(np.stack([grid(s, T) for s in stacks]))
    read = jnp.asarray(read, dtype=jnp.int32)
    sizes = [T * N_CLASSES, hidden, hidden,
             (T + 1) + HEAD_ROWS * N_CLASSES]
    params = []
    for depth in range(len(sizes) - 1):
        key, sub = jax.random.split(key)
        params.append((
            jax.random.normal(sub, (sizes[depth], sizes[depth + 1]))
            * np.sqrt(2. / sizes[depth]), jnp.zeros(sizes[depth + 1])))
    key, sub = jax.random.split(key)
    params = fit(params, sub, xs, read, head, steps, batch)
    n = len(oracle.rules)
    noisy = [jnp.repeat(a[:n], 512, axis=0) for a in (xs, read, head)]
    noisy[0] = augment(key, noisy[0], noisy[1])
    return (params, accuracy(params, xs[n:], read[n:], head[n:]),
            accuracy(params, *noisy))


_key, NETS = jax.random.PRNGKey(0), {}
for _name in GATES:
    _start = time.time()
    _key, _sub = jax.random.split(_key)
    NETS[_name], _visited, _noisy = train_gate(
        ORACLES[_name], _sub, steps=6000 if _name == "xor" else 3000)
    assert _visited == 1 and _noisy > .99, (_name, _visited, _noisy)
    print(f"{_name}: {len(ORACLES[_name].windows)} windows, all exact;"
          f" {_noisy:.5f} exact under random unread rows"
          f" ({time.time() - _start:.0f}s)")
```

## The scorecard: everything decodes exactly

The learned boxes replace the oracles; `copy`/`pair`/`not` stay exact
oracles. Held out: the half adders (circuits never seen in training) and
the eta-expansions of the gates — `λp.λq.gate(p)(q)` for the five binary
gates and `λs.λa.λb.mux(s)(a)(b)` — which read the Mairson term back out of
the trained weights, node by node, from terms that are not in training.

```python {.marimo}
_forward = jax.jit(forward)


def net_box(params):
    """The learned strategy, its answers cached by the window it reads."""
    answers = {}

    def strategy(stack):
        window = tuple(stack[:T])
        if window not in answers:
            read_logits, head_logits = _forward(
                params, jnp.asarray(grid(window, T))[None])
            head = []
            for row in np.asarray(head_logits[0]).argmax(-1):
                if row == BLANK:
                    break
                head.append(INV[int(row)])
            answers[window] = (
                tuple(head), int(np.asarray(read_logits[0]).argmax()))
        head, read = answers[window]
        return head + tuple(stack[read:]), read
    return strategy


LEARNED = {name: net_box(NETS[name]) for name in GATES}
LEARNED.update({name: ORACLES[name] for name in STRUCTURAL})


def decodes(term, reference):
    return extract(to_map(term), boxes=LEARNED) == tree_nodes(reference)


_start = time.time()
for _name, (_c, _r, _arity, _) in GATES.items():
    for _args in inputs_of(_arity):
        _terms = [bits[_bit] for _bit in _args]
        assert decodes(apply_all(_c, _terms), apply_all(_r, _terms)),\
            (_name, _args)
print(f"truth tables: {sum(2 ** g[2] for g in GATES.values())} rows,"
      f" all exact ({time.time() - _start:.0f}s)")
```

```python {.marimo}
_xor, _and = GATES["xor"][0], GATES["and"][0]
half = o(lambda a: o(lambda b:
    copy_box(a)(o(lambda a1: o(lambda a2:
    copy_box(b)(o(lambda b1: o(lambda b2:
    pair_box(_xor(a1)(b1))(_and(a2)(b2))))))))))
half_ref = o(lambda a: o(lambda b:
    copy(a)(o(lambda a1: o(lambda a2:
    copy(b)(o(lambda b1: o(lambda b2:
    pair(xor_ref(a1)(b1))(and_ref(a2)(b2))))))))))
_start = time.time()
for _a in (0, 1):
    for _b in (0, 1):
        assert decodes(half(bits[_a])(bits[_b]),
                       half_ref(bits[_a])(bits[_b])), (_a, _b)
print(f"held out, half adders: 4/4 exact ({time.time() - _start:.0f}s)")
_start = time.time()
for _name, (_c, _r, _arity, _) in GATES.items():
    assert decodes(eta(_c, _arity), eta(_r, _arity)), _name
print(f"held out, every gate's term read back from its weights,"
      f" mux included: 6/6 exact ({time.time() - _start:.0f}s)")
```

## What this shows, and what comes next

The v1 experiments of
[discopy/discopy#401](https://github.com/discopy/discopy/pull/401) learned
everything end-to-end — shared neural gamma/delta cores, a learned root —
and plateaued: truth tables were learnable, composition and term readback
were not. Fixing the machine and moving all parameters into the constants
inverts every one of those results, at a fraction of the compute: visits
collapse to dozens of rules per gate, training takes seconds per box, and
truth tables, unseen half adders and the gate terms themselves all decode
exactly.

Two structural lessons travel beyond Booleans. First, GoI
compositionality turns end-to-end learning into supervised learning at
box interfaces — the oracle is the reference term's own execution
formula. Second, interaction length is the real cost: paths through
inlined wiring grow exponentially (the classical unmemoized-IAM
slowdown), and boxing a subterm compresses its internal paths to one
step — learned strategies double as accelerators of the token machine.

Next: the almost-linear fragment with **two stacks** (multiplicative and
exponential), where copying is a delta node of arbitrary arity, and a
synthetic dataset of **Church arithmetic** — constants `zero, one, two,
three, plus, times, square` — learned from equations between their
compositions, in the [Church arithmetic notebook](neural-church.html).
