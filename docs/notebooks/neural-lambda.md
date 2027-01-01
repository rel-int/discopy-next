---
title: Neural Lambda Terms
marimo-version: 0.23.16
---

# Differentiable normalization of almost-linear lambda terms

This notebook comes from
[discopy/discopy#401](https://github.com/discopy/discopy/pull/401), which
wrote it against a module of bidirectional networks that `discopy.neural`
has since replaced. That module's message passing, one module call per box
per round, is written out below in torch, **batched by node kind**: each
round makes one call for all the gamma nodes of all the maps, one for all
the delta nodes and one per constant. The data, the model, its
initialisation and its 550 training steps are those of the original, and
its results are asserted as it reported them, honest failures included. The
[Church arithmetic notebook](neural-church.html) is what these failures
led to.

Linear lambda terms are rooted trivalent maps over one generator, which is
Zeilberger's isomorphism. The *almost-linear* fragment, where variables may
be copied, encodes as rooted maps with **two generators**: gamma
(trivalent: abstraction `λ` and application `@`) and delta (any arity: one
node per copied variable, with one port per occurrence).

The geometry of interaction interprets such a map as a **token machine**
(Danos–Régnier, Mackie): a query travels from the root into the term
carrying two stacks, a *multiplicative* (gamma) stack that records the path
through `@`/`λ` nodes, and an *exponential* (delta) stack that records which
copy of each shared subterm it is in. Crossing a node through an auxiliary
port *pushes* a symbol on the corresponding stack; crossing through the
principal port *pops* one and routes accordingly. The principal ports are
the function port of `@`, the root port of `λ` and the binder port of `δ`,
so that a beta redex is a principal–principal cut.

This notebook relaxes the token machine into a neural network:

* stack symbols become $d$-dimensional vectors and stacks become
  fixed-capacity differentiable stacks, each wire of the map carrying a
  **pair of sequences**,
* routing becomes a softmax, so message passing, the execution formula, is
  differentiable end to end,
* one shared torch module drives all gamma nodes, one all delta nodes, and
  each *constant* gets its own module, whose weights are the unknown: here
  the constants are **`plus` and `times` themselves**, and the main
  supervision is examples `plus(church(m))(church(n)) ↦ church(m + n)`.

Böhm-tree readback becomes decoding: a **root network** encodes the address
of a hole in a partially built Böhm tree on the gamma stack, message passing
returns the answer, and a readout classifies it into a Böhm-tree node: one
node per query, so decoding time is proportional to the depth of the normal
form and the loop halts iff the term normalizes. Ground truth comes from
syntactic head reduction, `reduce`. At the end we point the decoder at the
constants themselves and try to read back the lambda term for addition.

```python {.marimo}
import random
import time

import marimo as mo

import matplotlib.pyplot as plt
import numpy as np
import torch

from discopy import symmetric
from discopy.closed.copydiscard import (
    Lambda, Application, Constant, Ty, Unitype, Variable)
from discopy.python.finset import Permutation

torch.manual_seed(42)
torch.set_num_threads(1)
D, L = 8, 16  # vector dimension and stack capacity
o = Ty(Unitype())
```

## Terms, maps and Böhm trees

Church numerals with addition and multiplication are almost-linear: with the
unitype `o`, which is its own exponential, they typecheck even though they
are not simply typed. `to_map` is the one of the Church notebook: copying
`f` in a numeral goes to one delta node with one port per occurrence. A
Böhm tree is read off a term by `reduce` and flattened by `tree_nodes` into
a table `{address: (binders, head, arity)}`.

```python {.marimo}
def church(n):
    def body(f):
        def inner(x):
            result = x
            for _ in range(n):
                result = f(result)
            return result
        return o(inner)
    return o(body)


add = o(lambda m: o(lambda n: o(lambda f: o(lambda x: m(f)(n(f)(x))))))
mult = o(lambda m: o(lambda n: o(lambda f: m(n(f)))))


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
        return starts[index] + symmetric.Map.logical_order(
            len(box.dom), len(box.cod))[position]

    edges = Permutation.from_transpositions(
        [(global_index(s), global_index(t)) for s, t in wires],
        starts[-1] + 1)
    return symmetric.Map(x[:0], x, boxes, edges)


assert sorted(box.name for box in to_map(church(3)).boxes)\
    == ["@", "@", "@", "δ", "λ", "λ"]
to_map(church(3)).draw()
```

Head reduction computes the arithmetic, and with a budget of beta redexes
it stops early: the nodes it did not reach are holes, which raise.

```python {.marimo}
two, three = church(2), church(3)
assert tree_nodes(add(two)(three)) == tree_nodes(church(5))
assert tree_nodes(mult(two)(three)) == tree_nodes(church(6))


def reached(tree):
    """The nodes of a lazy Böhm tree reached before its budget ran out."""
    try:
        return 1 + sum(reached(tree[j]) for j in range(len(tree.spine)))
    except ValueError:
        return 1


assert reached(mult(two)(three).reduce(budget=5)) == 3
assert reached(mult(two)(three).reduce()) == len(tree_nodes(church(6))) == 7
```

## The three shared networks

Differentiable stacks are `(Q, L, D)` tensors: `Q` parallel queries, depth
`L`, vectors of dimension `D`. Pushing shifts the rows down, popping reads
the top row and shifts up.

* **`GammaCore`** is shared by all `@` and `λ` boxes: it pops and pushes on
  the *gamma* stacks only. A token entering through an auxiliary port gets
  a `(kind, aux)` tag pushed, a token entering through the principal port
  has its head popped and soft-routed to the auxiliaries, while the delta
  stacks ride through untouched, scaled by the routing weights.
* **`DeltaCore`** is the exact dual, on the *delta* stacks, and must work
  for **any arity** with one set of weights: routing is attention over a
  table of index embeddings, so a delta with $n$ ports scores the popped
  head against the first $n$ indices.
* Each **constant** gets its own module answering queries on its single
  wire, with hidden width proportional to the number of generators in its
  type. It is a *convolution over the stack rows*: stack edits are local
  and shift-equivariant, the right inductive bias for behaviour that should
  not depend on how deep the query is.
* The **root network** turns hole addresses into queries and classifies the
  answers into Böhm-tree nodes `(binders, head, arity)`. Its readout only
  sees the *top three rows* of the returned stacks: the answer must arrive
  at the top wherever the query started, matching the token machine where
  the address is consumed on arrival.
* `route` switches between softmax routing (training, differentiable) and
  one-hot routing (optionally at decode time, an actual token machine).

Each core takes all the boxes of its kind at once, with every message a
tensor and a boolean saying whether it is there at all: an empty message is
zero, and masking by the booleans makes each output what the original box
computed, or zero where the original sent nothing.

```python {.marimo}
def push(stack, head):
    return torch.cat([head.unsqueeze(-2), stack[..., :-1, :]], dim=-2)


def pop(stack):
    zero = torch.zeros_like(stack[..., :1, :])
    return stack[..., 0, :], torch.cat([stack[..., 1:, :], zero], dim=-2)


def route(scores, hard=False):
    """Softmax routing, or one-hot routing on its argmax when ``hard``."""
    weights = torch.softmax(scores, dim=-1)
    if hard:
        weights = torch.nn.functional.one_hot(
            weights.argmax(dim=-1), weights.shape[-1]).to(weights.dtype)
    return weights


def flags(on):
    return on.to(torch.float32)[..., None, None]


class GammaCore(torch.nn.Module):
    def __init__(self):
        super().__init__()
        self.tags = torch.nn.Embedding(4, D)
        self.routers = torch.nn.ModuleList(
            [torch.nn.Linear(D, 2) for _ in range(2)])
        self.pop_transform = torch.nn.Linear(D, D)
        self.push_transform = torch.nn.Linear(D, D)

    def forward(self, kind, on, g_p, d_p, g_a0, g_a1, d_a0, d_a1, hard):
        """Every @ (kind 0) and λ (kind 1) box at once: their principal
        messages then the auxiliary ones, and ``on`` the presence of these
        six. Returns the outgoing messages in the same order."""
        on = flags(on)
        head, tail = pop(g_p)
        weights = route(torch.where(
            kind[:, None] == 0, self.routers[0](head), self.routers[1](head)),
            hard)[..., None, None]
        content = torch.tanh(self.pop_transform(tail)) * on[0]
        riding = d_p * on[0] * on[1]
        pushed = torch.tanh(self.push_transform(torch.cat([g_a0, g_a1])))
        p_g = torch.zeros_like(g_p)
        for i, rows in enumerate(pushed.split(len(kind))):
            p_g = p_g + push(rows, self.tags(2 * kind + i)) * on[2 + i]
        p_d = torch.zeros_like(d_p) + d_a0 + d_a1
        any_aux = on[2:].amax(0)
        return [p_g * any_aux, p_d * any_aux,
                weights[:, 0] * content, weights[:, 1] * content,
                weights[:, 0] * riding, weights[:, 1] * riding]


class DeltaCore(torch.nn.Module):
    def __init__(self, max_arity=8):
        super().__init__()
        self.tags = torch.nn.Embedding(max_arity, D)
        self.query = torch.nn.Linear(D, D)
        self.pop_transform = torch.nn.Linear(D, D)
        self.push_transform = torch.nn.Linear(D, D)

    def forward(self, valid, on, g_p, d_p, g_a, d_a, hard):
        """Every delta box at once, padded to the largest arity: ``valid``
        says which auxiliary ports exist, ``on`` is the presence of the
        principal messages, then of the auxiliary gamma and delta ones."""
        on_p, on_g_a, on_d_a = on
        on_p = flags(on_p)
        n, arity = valid.shape
        keys = self.tags(torch.arange(arity))
        head, tail = pop(d_p)
        scores = torch.einsum("qd,ad->qa", self.query(head), keys)
        weights = route(scores.masked_fill(~valid, -torch.inf), hard)
        weights = weights[..., None, None]
        aux_d = weights * (
            torch.tanh(self.pop_transform(tail)) * on_p[1])[:, None]
        aux_g = weights * (g_p * on_p[0] * on_p[1])[:, None]
        pushed = push(torch.tanh(self.push_transform(d_a)),
                      keys.expand(n, -1, -1)) * flags(on_d_a)
        p_g, p_d = torch.zeros_like(g_p), torch.zeros_like(d_p)
        for rows, riding in zip(pushed.unbind(1), g_a.unbind(1)):
            p_d = p_d + rows
            p_g = p_g + riding
        any_aux = flags((on_g_a | on_d_a).any(1))
        return p_g * any_aux, p_d * any_aux, aux_g, aux_d


class ConstantModule(torch.nn.Module):
    def __init__(self, n_atoms=1, base_width=16):
        super().__init__()
        hidden = n_atoms * base_width
        self.net = torch.nn.Sequential(
            torch.nn.Conv1d(2 * D, hidden, 3, padding=1), torch.nn.Tanh(),
            torch.nn.Conv1d(hidden, hidden, 3, padding=1), torch.nn.Tanh(),
            torch.nn.Conv1d(hidden, 2 * D, 3, padding=1))

    def forward(self, gamma, delta):
        rows = torch.cat([gamma, delta], dim=-1).transpose(1, 2)
        result = self.net(rows).transpose(1, 2)
        return result[..., :D], result[..., D:]


class RootModule(torch.nn.Module):
    def __init__(self, n_classes, n_branches=1, hidden=64, k=3):
        super().__init__()
        self.symbols = torch.nn.Embedding(n_branches + 1, D)
        self.stop, self.k = n_branches, k
        self.readout = torch.nn.Sequential(
            torch.nn.Linear(2 * self.k * D, hidden), torch.nn.Tanh(),
            torch.nn.Linear(hidden, n_classes))

    def query(self, addresses):
        """The gamma stacks of the queries: the branches, then a stop."""
        index = torch.full((len(addresses), L), -1)
        for q, address in enumerate(addresses):
            index[q, :len(address) + 1] = torch.tensor([*address, self.stop])
        return self.symbols(index.clamp(min=0)) * flags(index >= 0)[..., 0]

    def classify(self, gamma, delta):
        q = gamma.shape[0]
        flat = torch.cat([gamma[:, :self.k].reshape(q, -1),
                          delta[:, :self.k].reshape(q, -1)], dim=-1)
        return self.readout(flat)
```

## Message passing, batched by node kind

The original turned each term map into a map of networks, doubling every
wire into a gamma and a delta port, and ran `CMap.pass_messages`: each
round, every box reads one message per port, `None` for the empty message,
writes one per port, and all the messages travel along the wires, with the
queries re-injected at the root. Which messages are empty depends on the
map alone, not on the weights, so `Layout` computes it once with booleans,
and `Batch` lays out the ports of all the queries of all the maps side by
side. A round then gathers every incoming message in one indexing, makes
one call per node kind, and the next round gathers from its outputs. It
runs only the boxes with a message on some port, of the maps whose rounds,
one per box as in the original, are not over.

One detail of the original wiring is kept on purpose. It doubled a wire from
port `p` to port `q` as atom `2p + t` to atom `2q + t`, but a box stores
its codomain reversed, atoms included, so every wire out of a codomain
port **crosses the two stacks**: the gamma stack a box sends arrives as the
delta stack of its neighbour. Every wire of a term map runs from a
codomain to a domain, the root included, so every wire crosses.
`Layout.partner` reproduces this, since it is the model whose results are
asserted; uncrossing it would be a different experiment.

```python {.marimo}
GAMMA = {"@": (0, (2, 1)), "λ": (1, (0, 2))}  # principal and auxiliaries


class Layout:
    """The structure of a term map, as slots 2 * port + stack, with stack
    0 for gamma and 1 for delta, independent of the weights."""
    def __init__(self, term_map):
        n = term_map.n_ports
        self.n_slots, self.root = 2 * n, n - 1
        codomain = np.zeros(n, dtype=bool)
        self.boxes = []  # (name, ports in logical order)
        for box, ports in zip(term_map.boxes, term_map._box_port_indices):
            order = symmetric.Map.logical_order(len(box.dom), len(box.cod))
            logical = [ports[k] for k in order]
            codomain[logical[len(box.dom):]] = True
            self.boxes.append((box.name, logical))
        edges = [term_map.edges[p] for p in range(n)]
        self.partner = np.array([
            2 * edges[p] + (s ^ codomain[p] ^ codomain[edges[p]])
            for p in range(n) for s in (0, 1)])
        self.inject = self.partner[2 * self.root:2 * self.root + 2]
        self.n_rounds = len(term_map.boxes)
        self._presence = []

    def presence(self, n_rounds):
        """Which slots carry a message before each round."""
        if len(self._presence) >= n_rounds:
            return self._presence[:n_rounds]
        incoming, result = np.zeros(self.n_slots, dtype=bool), []
        incoming[self.inject] = True
        for _ in range(n_rounds):
            result.append(incoming)
            out = np.zeros(self.n_slots, dtype=bool)
            for name, ports in self.boxes:
                g, d = incoming[2 * np.array(ports)], incoming[
                    2 * np.array(ports) + 1]
                if name in GAMMA:
                    principal, auxes = GAMMA[name]
                    for aux in auxes:
                        out[2 * ports[aux]] = g[principal]
                        out[2 * ports[aux] + 1] = g[principal] & d[principal]
                    out[2 * ports[principal] + np.arange(2)] = any(
                        g[a] or d[a] for a in auxes)
                elif name == "δ":
                    out[2 * np.array(ports[1:])] = g[0] & d[0]
                    out[2 * np.array(ports[1:]) + 1] = d[0]
                    out[2 * ports[0] + np.arange(2)] = (g[1:] | d[1:]).any()
                else:  # a constant always answers
                    out[2 * ports[0] + np.arange(2)] = True
            incoming = out[self.partner]
            incoming[self.inject] = True
        self._presence = result
        return result


class Batch:
    """The index tensors of message passing on many maps at once, each with
    its own number of queries, round by round."""
    def __init__(self, layouts, counts):
        self.size = sum(counts)
        self.n_rounds = max(layout.n_rounds for layout in layouts)
        partner, presence, inject, root, finish, boxes = [], [], [], [], [], []
        for layout, count in zip(layouts, counts):
            pres = np.array(layout.presence(self.n_rounds))
            for _ in range(count):
                off = len(partner)
                partner += list(layout.partner + off)
                presence.append(pres)
                inject += list(layout.inject + off)
                root.append((off + 2 * layout.root, off + 2 * layout.root + 1))
                finish.append(layout.n_rounds)
                boxes += [
                    (name, layout.n_rounds,
                     [off + 2 * p + s for p in ports for s in (0, 1)])
                    for name, ports in layout.boxes]
        presence = np.concatenate(presence, axis=1)
        # the injected rows: a zero row, the gamma queries, the delta ones
        injected = {slot: 1 + (k % 2) * self.size + k // 2
                    for k, slot in enumerate(inject)}
        self.rounds, previous = [], {}
        for r in range(self.n_rounds):
            self.rounds.append(self.make_round(
                r, boxes, presence[r], partner, injected, previous))
            previous = self.rounds[-1].pop("outputs")
            done = [i for i, f in enumerate(finish) if f == r + 1]
            self.rounds[-1]["done"] = torch.tensor(done, dtype=torch.long)
            self.rounds[-1]["answers"] = torch.tensor([
                len(previous) + injected[root[i][k]] if root[i][k] in injected
                else previous.get(partner[root[i][k]], len(previous))
                for k in (0, 1) for i in done], dtype=torch.long)

    @staticmethod
    def make_round(r, boxes, presence, partner, injected, previous):
        gamma, kinds, delta, arities, constants = [], [], [], [], {}
        for name, n_rounds, slots in boxes:
            if n_rounds <= r:
                continue
            if name in GAMMA and presence[slots].any():
                principal, auxes = GAMMA[name]
                gamma.append([slots[2 * principal], slots[2 * principal + 1]]
                             + [slots[2 * a] for a in auxes]
                             + [slots[2 * a + 1] for a in auxes])
                kinds.append(list(GAMMA).index(name))
            elif name == "δ" and presence[slots].any():
                delta.append(slots)
                arities.append(len(slots) // 2 - 1)
            elif name not in GAMMA and name != "δ":
                constants.setdefault(name, []).append(slots)
        arity = max(arities, default=0)
        delta = [row + [None] * (2 + 2 * arity - len(row)) for row in delta]
        slots = [row[k] for k in range(6) for row in gamma]
        sizes = [len(gamma)] * 6 if gamma else []
        for k in range(2):
            slots += [row[k] for row in delta]
        for k in range(2):
            slots += [row[2 + 2 * i + k] for row in delta
                      for i in range(arity)]
        sizes += [len(delta)] * 2 + [len(delta) * arity] * 2 if delta else []
        for rows in constants.values():
            slots += [row[0] for row in rows] + [row[1] for row in rows]
            sizes += [len(rows)] * 2
        n_gamma, n_delta = 6 * len(gamma), len(delta) * (2 + 2 * arity)
        outputs = slots[:n_gamma] + [
            s for s in slots[n_gamma:n_gamma + n_delta] if s is not None]\
            + slots[n_gamma + n_delta:]
        on = torch.tensor([s is not None and bool(presence[s])
                           for s in slots])
        on_delta = on[n_gamma:n_gamma + n_delta]
        # where each incoming message is: in the outputs of the last round,
        # then a zero row, then the injected rows
        source = [len(previous) if s is None
                  else len(previous) + injected[s] if s in injected
                  else previous.get(partner[s], len(previous))
                  for s in slots]
        return {
            "source": torch.tensor(source, dtype=torch.long),
            "sizes": sizes, "constants": list(constants),
            "kinds": torch.tensor(kinds, dtype=torch.long),
            "gamma_on": on[:n_gamma].reshape(6, len(gamma)),
            "valid": torch.arange(arity)[None] < torch.tensor(
                arities, dtype=torch.long).reshape(-1, 1),
            "delta_on": (
                on_delta[:2 * len(delta)].reshape(2, len(delta)),
                *on_delta[2 * len(delta):].reshape(2, len(delta), arity)),
            "flat_valid": torch.tensor(
                [i * arity + k for i, a in enumerate(arities)
                 for k in range(a)], dtype=torch.long),
            "outputs": {s: i for i, s in enumerate(outputs)}}
```

`run` is the batched `pass_messages`: it returns, for each query, the
messages that reach the root after the rounds of its own map, one per box.

```python {.marimo}
def run(batch, cores, gamma_query, hard=False):
    gamma_core, delta_core, constants = cores
    size = batch.size
    tail = torch.cat([torch.zeros(1, L, D), gamma_query,
                      torch.zeros(size, L, D)])
    outgoing, answers = torch.zeros(0, L, D), torch.zeros(2 * size, L, D)
    for rnd in batch.rounds:
        chunks = iter(torch.cat([outgoing, tail])[rnd["source"]].split(
            rnd["sizes"]))
        messages = []
        if len(rnd["kinds"]):
            messages += gamma_core(rnd["kinds"], rnd["gamma_on"],
                                   *(next(chunks) for _ in range(6)), hard)
        n, arity = rnd["valid"].shape
        if n:
            g_p, d_p, g_a, d_a = (next(chunks) for _ in range(4))
            p_g, p_d, aux_g, aux_d = delta_core(
                rnd["valid"], rnd["delta_on"], g_p, d_p,
                g_a.reshape(n, arity, L, D), d_a.reshape(n, arity, L, D),
                hard)
            messages += [p_g, p_d] + [
                aux.reshape(n * arity, L, D)[rnd["flat_valid"]]
                for aux in (aux_g, aux_d)]
        for name in rnd["constants"]:
            messages += constants[name](next(chunks), next(chunks))
        outgoing = torch.cat(messages)
        if len(rnd["done"]):
            answers = answers.index_copy(
                0, torch.cat([rnd["done"], rnd["done"] + size]),
                torch.cat([outgoing, tail])[rnd["answers"]])
    return answers[:size], answers[size:]


_layout = Layout(to_map(church(3)))
assert (_layout.partner[_layout.partner] == np.arange(_layout.n_slots)).all()
assert (_layout.partner % 2 != np.arange(_layout.n_slots) % 2).all()
assert _layout.presence(7)[-1].all()  # every port busy after six rounds
```

## The dataset: train small, test bigger

Three parts, as one synthetic dataset of almost-linear terms with their
normal forms:

1. **naive random linear lambda terms**, sampled by recursively splitting
   the free variables between function and argument;
2. **addition and multiplication, learned from examples**: the constants
   `plus` and `times` are *unknown*, their boxes carry their own weights and
   the main supervision is input-output examples
   `plus(church(m))(church(n)) ↦ church(m + n)` for all pairs with
   `m + n ≤ 4`, and `times` likewise for `m · n ≤ 4`. The network must
   invent, inside one box, the token-passing behaviour that the lambda term
   `λm.λn.λf.λx. m(f)(n(f)(x))` would have;
3. **partial applications**, terms like `λu. plus(u)(church(2))` where one
   argument stays a bound variable, labelled with the Böhm tree of the
   corresponding partial application of the *reference* term. These labels
   say how `plus` behaves on a symbolic argument: intensional supervision
   halfway between the io pairs and the term itself, and the bridge the
   final section walks across.

The io test set only contains pairs whose results are *strictly larger than
anything seen in training*: sums and products of 5 and 6, i.e.
extrapolation, not interpolation.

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
random_terms, _seen = [], set()
while len(random_terms) < 8:
    _term = random_linear_term(2 * _rng.randint(1, 4) + 1, _rng)
    _tree = tree_nodes(_term)
    if tuple(_tree.items()) not in _seen:
        _seen.add(tuple(_tree.items()))
        random_terms.append((_term, _tree))
for _term, _ in random_terms[:3]:
    print(_term)
```

```python {.marimo}
plus, times = o("plus"), o("times")

train_pairs = {
    "plus": [(m, n) for m in range(1, 4) for n in range(1, 4) if m + n <= 4],
    "times": [(m, n) for m in range(1, 5) for n in range(1, 5)
              if m * n <= 4]}
test_pairs = {
    "plus": [(2, 3), (3, 2), (4, 1), (3, 3)],   # sums 5, 5, 5, 6
    "times": [(2, 3), (3, 2)]}                   # products 6
operations = {
    "plus": (plus, lambda m, n: m + n),
    "times": (times, lambda m, n: m * n)}


def instance(name, m, n):
    constant, value = operations[name]
    return (Layout(to_map(constant(church(m))(church(n)))),
            tree_nodes(church(value(m, n))))


train_maps = {(name, m, n): instance(name, m, n)
              for name, pairs in train_pairs.items() for m, n in pairs}
assert train_pairs == {
    "plus": [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)],
    "times": [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1), (4, 1)]}

refs = {"plus": add, "times": mult}
partial_maps = []
for _name, (_constant, _) in operations.items():
    for _k in (1, 2, 3):
        for _term, _truth in [
                (o(lambda u: _constant(u)(church(_k))),
                 o(lambda u: refs[_name](u)(church(_k)))),
                (o(lambda v: _constant(church(_k))(v)),
                 o(lambda v: refs[_name](church(_k))(v)))]:
            partial_maps.append((Layout(to_map(_term)), tree_nodes(_truth)))
assert (len(train_maps), len(partial_maps), len(random_terms)) == (14, 12, 8)
```

## Training

Queries only depend on their address, so all the nodes of one target train
in parallel, and all the targets of all the maps in one `run` per step,
with the teacher-forced cross-entropy on the Böhm-tree node classes of each
map averaged over its nodes and summed over the maps, as in the original.
The same `plus` module appears in every map that mentions it, so it is
trained in many different contexts at once.

The class vocabulary, i.e. which `(binders, head, arity)` nodes the readout
can name, is built from all the target trees, *including* the Böhm trees of
`add` and `mult` themselves: knowing the alphabet is metadata, not knowing
the answer.

```python {.marimo}
eta_truth = {
    "plus": tree_nodes(o(lambda u: o(lambda v: add(u)(v)))),
    "times": tree_nodes(o(lambda u: o(lambda v: mult(u)(v))))}
random_maps = [(Layout(to_map(term)), tree) for term, tree in random_terms]
data = list(train_maps.values()) + partial_maps + random_maps
classes = sorted({node for _, tree in data + [
    (None, tree_nodes(church(6))), *((None, t) for t in eta_truth.values())]
    for node in tree.values()})
n_branches = max(arity for _, _, arity in classes)

gamma_core, delta_core = GammaCore(), DeltaCore()
constants = {"plus": ConstantModule(n_atoms=3),
             "times": ConstantModule(n_atoms=3)}
root = RootModule(n_classes=len(classes), n_branches=n_branches)
cores = (gamma_core, delta_core, constants)


def answer(batch, addresses, hard=False):
    """Send one query per address into the roots, classify the answers."""
    return root.classify(*run(batch, cores, root.query(addresses), hard))


_batch = Batch([layout for layout, _ in data], [len(t) for _, t in data])
_addresses = [address for _, tree in data for address in tree]
_labels = torch.tensor([classes.index(node) for _, tree in data
                        for node in tree.values()])
_which = torch.tensor([i for i, (_, tree) in enumerate(data) for _ in tree])
_counts = torch.tensor([len(tree) for _, tree in data], dtype=torch.float32)

_parameters = [*gamma_core.parameters(), *delta_core.parameters(),
               *root.parameters()]
for _module in constants.values():
    _parameters += list(_module.parameters())
_optimizer = torch.optim.Adam(_parameters, lr=3e-3)

losses, _start = [], time.time()
for _step in range(550):
    _optimizer.zero_grad()
    _loss = torch.zeros(len(data)).index_add(
        0, _which, torch.nn.functional.cross_entropy(
            answer(_batch, _addresses), _labels, reduction="none")) / _counts
    _loss = _loss.sum()
    _loss.backward()
    _optimizer.step()
    losses.append(_loss.item())
training_time = time.time() - _start
# the first loss of the original, one module call per box, to the digit
assert round(losses[0], 2) == 104.93
assert losses[-1] < losses[0] / 15
print(f"550 steps in {training_time:.0f}s, loss {losses[0]:.2f}"
      f" -> {losses[-1]:.2f}")
plt.figure(figsize=(6, 3))
plt.plot(losses)
plt.xlabel("step"), plt.ylabel("cross-entropy")
plt.title("teacher-forced Böhm-tree decoding loss")
plt.gca()
```

## The learned addition and multiplication tables

One query per hole, leftmost-outermost, until the tree is complete: the
number of queries is the size of the normal form and their depth is its
depth, so the loop halts iff the decoded tree does. `decode` runs the
decoders of many maps in lockstep, one hole of each per `run`.

```python {.marimo}
def decode(layouts, hard=False, max_nodes=25):
    """The decoded node tables of the maps, each at most ``max_nodes``."""
    holes, nodes = [[()] for _ in layouts], [{} for _ in layouts]
    while True:
        active, addresses = [], []
        for i in range(len(layouts)):
            while holes[i] and len(nodes[i]) < max_nodes:
                address = holes[i].pop(0)
                if len(address) >= L - 1:  # deeper ones do not fit the stack
                    nodes[i][address] = None
                    continue
                active.append(i)
                addresses.append(address)
                break
        if not active:
            return nodes
        with torch.no_grad():
            logits = answer(Batch([layouts[i] for i in active],
                                  [1] * len(active)), addresses, hard)
        for i, address, row in zip(active, addresses, logits):
            nodes[i][address] = classes[int(row.argmax())]
            holes[i] += [address + (j, ) for j in range(nodes[i][address][2])]


def value_of(nodes):
    """The numeral decoded, i.e. its number of successor nodes."""
    return sum(node is not None and node[1:] == (0, 1)
               for node in nodes.values())


train_values = [value_of(nodes) for nodes in decode(
    [layout for layout, _ in train_maps.values()])]
for (_name, _m, _n), _got in zip(train_maps, train_values):
    print(f"{_name}({_m}, {_n}) -> {_got}")
assert train_values == [operations[_name][1](_m, _n)
                        for _name, _m, _n in train_maps]

_decoded = decode([layout for layout, _ in random_maps])
_exact = sum(got == tree for got, (_, tree) in zip(_decoded, random_maps))
print(f"random linear terms decoded exactly: {_exact}/{len(random_maps)}")
assert _exact == 6
```

## Extrapolation: sums bigger than anything seen in training

The io headline test, and an honest failure. The learned boxes reproduce
the training tables exactly, but on pairs whose results exceed everything
seen in training the decoded values clamp at the training maximum or run
to the decoder's depth: the system solved the training set as
classification rather than by learning depth-generalizing token dynamics.

```python {.marimo}
test_keys = [(name, m, n) for name, pairs in test_pairs.items()
             for m, n in pairs]
test_layouts = [instance(*key)[0] for key in test_keys]
test_values = [value_of(nodes) for nodes in decode(test_layouts)]
for (_name, _m, _n), _got in zip(test_keys, test_values):
    print(f"{_name}({_m}, {_n}) -> {_got}"
          f" (true {operations[_name][1](_m, _n)})")
assert all(got != operations[name][1](m, n)
           for (name, m, n), got in zip(test_keys, test_values))
assert test_values == [4, 15, 4, 15, 4, 15]
```

The same tables with one-hot routing, reading the trained weights as an
actual token machine rather than a superposition of paths: it loses three
training pairs and gains a single extrapolation, `plus(2, 3) = 5`.

```python {.marimo}
_hits = sum(value_of(nodes) == operations[name][1](m, n)
            for (name, m, n), nodes in zip(train_maps, decode(
                [layout for layout, _ in train_maps.values()], hard=True)))
_hard = [value_of(nodes) for nodes in decode(test_layouts, hard=True)]
print(f"training tables with hard routing: {_hits}/{len(train_maps)}")
print("test pairs with hard routing:", dict(zip(test_keys, _hard)))
assert _hits == 11 and _hard == [5, 15, 4, 15, 4, 15]
```

## Decoding the term for addition itself

The tables above decode *applications* of `plus`; the constant itself is a
single box of learned weights. Can we read the lambda term back out of it?
Up to eta, the Böhm tree of `plus` is that of the closed term
`λu.λv. plus(u)(v)`, whose map the same decoder can query node by node.
The ground truth is the Böhm tree of `λu.λv. add(u)(v)`, and comparing the
node tables, which name variables by their level, is alpha-invariant.

Two honest caveats frame the results. First, trained on the io examples
alone (a run not repeated in this notebook), the readback fails at the very
root: the decoder has only ever answered numeral-shaped queries. Second,
the partial applications *are* training targets, so decoding them below is
free-running readback of trees the loss has seen, not generalization. What
it demonstrates is that open terms with binders survive the round trip
through the learned token machine: when a decode is exact, `nodes_to_term`
rebuilds the lambda term recovered from the weights of the `plus` and
`times` boxes.

```python {.marimo}
def nodes_to_term(nodes, address=(), scope=()):
    """The lambda term of a decoded node table."""
    n_vars, head, n_args = nodes[address]
    new = tuple(Variable(f"x{len(scope) + i}", o) for i in range(n_vars))
    term = (scope + new)[head]
    for i in range(n_args):
        term = term(nodes_to_term(nodes, address + (i, ), scope + new))
    for var in reversed(new):
        term = Lambda(var, term)
    return term


_exact, _scores = 0, []
for _got, (_, _truth) in zip(
        decode([layout for layout, _ in partial_maps]), partial_maps):
    _scores.append(sum(_got.get(a) == node for a, node in _truth.items()))
    if _got == _truth:
        _exact += 1
        assert tree_nodes(nodes_to_term(_got)) == _truth
        print("decoded term:", nodes_to_term(_got))
    else:
        print(f"{_scores[-1]}/{len(_truth)} nodes")
print(f"partial applications decoded exactly: {_exact}/{len(partial_maps)}")
assert _exact == 3
assert _scores == [3, 2, 5, 2, 4, 2, 2, 2, 4, 5, 3, 4]
```

The eta-expansion itself is held out: no training map applies `plus` to two
variables at once. This is where the pilot honestly stops, a numeral-shaped
root and nothing below it:

```python {.marimo}
_layouts = [
    Layout(to_map(o(lambda u: o(lambda v: operations[_name][0](u)(v)))))
    for _name in eta_truth]
for _name, _got in zip(eta_truth, decode(_layouts)):
    _hits = sum(_got.get(a) == node for a, node in eta_truth[_name].items())
    print(f"{_name}: {_hits}/{len(eta_truth[_name])} nodes correct,"
          f" decoded {_got}")
    assert _hits == 0 and _got == {(): (0, 2, 0)}
```

## Where to go from here

The system learns the full addition and multiplication tables it is
trained on, from input-output examples alone, through nothing but
differentiable message passing on the maps of almost-linear lambda terms:
the constants `plus` and `times` are single boxes whose weights must
reproduce the behaviour of four-binder lambda terms, shared across all the
examples that mention them.

Reading back the term for addition itself is within reach of the machinery
but not of this training set: partial applications of `plus` and `times`
decode exactly into lambda terms with binders, printed above straight from
the boxes' weights, while the held-out eta-expansion `λu.λv. plus(u)(v)`
still decodes as a numeral-shaped root, and the extrapolation tables
delimit the same boundary: depth generalization does not emerge at this
scale, even with the shift-equivariant readout and constants and with hard
routing at decode time. This is the classical length-generalization
problem. The [Church arithmetic notebook](neural-church.html) takes the
structural way out: it keeps the token machine exact and parameter-free,
learns only the constants, each against its reference term's execution
formula, and then extrapolates to numerals ten times larger than any in
training.

Everything is generic: `to_map` turns *any* almost-linear term into a map,
`Layout` and `Batch` into a trainable token machine, `run` executes the
formula on all of them at once, and the same three shared networks transfer
across all term graphs: string diagrams as neural architectures, with the
geometry of interaction as their operational semantics.
