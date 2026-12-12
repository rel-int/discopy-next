---
title: Fbqc Protocol
marimo-version: 0.24.0
---

```python {.marimo}
import marimo as mo
```

# The FBQC memory as one diagram

The letter's architecture (iii) beats the passive persistence bound with a
constant-wait six-ring fusion-based quantum memory (Sec. S5.1 of
[rel-int/PhotonicFeedback](https://github.com/rel-int/PhotonicFeedback) at
`0bceadb`). This notebook draws that protocol as `discopy.photonic` diagrams at
four levels of abstraction, each obtained from the one above by a functor or by
unrolling:

0. **three architectures**: one tick of (i), (ii) and (iii), closed with feedback;
1. **chip and controller**: one module of the memory, a feedback loop on its
   held photons and on the bits of its controller;
2. **opened**: the chip as six-ring sources, storage, routing, fusions and
   corrections, the controller as a ZX diagram on bits around a decoder;
3. **error channels**: the semantic functor, sending every box to dual-rail
   optics with source loss, storage loss per tick, detector loss, the internal
   states of the photons and the boosted fusion of
   `modes.BoostedFusionTypeII`.

The latency $\tau = 1$ is the tick each photon waits in `store` before it is
fused, and the controller's register, fed back one tick later.

```python {.marimo}
import itertools
from collections import defaultdict

import numpy as np

from discopy.photonic import classical, modes, qubits
from discopy.photonic.channel import (
    Box, Channel, Diagram, Functor, Ty, bit, mode, qmode, qubit)
from discopy.photonic.classical import BitControlledGate, ClassicalFunction
from discopy.photonic.core import diagram, zw
from discopy.photonic.core.path import occupation_numbers

BF = modes.BoostedFusionTypeII
```

## Level 0: three architectures

A source feeds a chip `U` each tick. (i) releases or detects everything at
once; (ii) keeps a loop mode with transmission $\gamma$; (iii) also counts
photons and feeds the counts to a controller `f` whose state `x` sets the chip.

```python {.marimo}
LOOP, RELEASED, DETECTED = Ty("loop"), Ty("released"), Ty("detected")
SETTINGS, STATE, LIGHT = Ty("x"), Ty("state"), Ty("light")
source = Box("source", Ty(), LIGHT)
circuit = source >> Box("U", LIGHT, RELEASED @ DETECTED)
loop = source @ Ty() >> Box(
    "U", LIGHT @ LOOP, RELEASED @ LOOP).feedback(mem=LOOP)
feedforward = source @ Ty() >> (
    Box("U(x)", LIGHT @ LOOP @ SETTINGS, RELEASED @ LOOP @ DETECTED) @ STATE
    >> RELEASED @ LOOP @ Box("f", DETECTED @ STATE, SETTINGS @ STATE)
).feedback(mem=LOOP @ SETTINGS @ STATE)

circuit.draw(figsize=(2.5, 3))
```

```python {.marimo}
loop.draw(figsize=(3, 3.5))
```

```python {.marimo}
feedforward.draw(figsize=(5, 4))
```

## Level 1: chip and controller

Architecture (iii) for the memory: each tick a module receives two qubits from
its neighbours in the layer, releases two and one data qubit, holds seven
qubits in the photonic loop and sends six syndrome bits to the controller,
which sets the five control bits of the next tick and keeps a register.

```python {.marimo}
NEIGHBOURS, MEMORY, CONTROLS, SYNDROME, REGISTER = map(Ty, (
    "neighbours", "memory", "controls", "syndrome", "register"))
chip = Box("chip", NEIGHBOURS @ MEMORY @ CONTROLS,
           NEIGHBOURS @ qubit @ MEMORY @ SYNDROME)
controller = Box("controller", SYNDROME @ REGISTER, CONTROLS @ REGISTER)
fbqc_tick = chip @ REGISTER >> NEIGHBOURS @ qubit @ MEMORY @ controller
fbqc = fbqc_tick.feedback(mem=MEMORY @ CONTROLS @ REGISTER)
fbqc.draw(figsize=(6, 4.5))
```

Unrolling the loop gives the stream of ticks, the controller of one tick
setting the chip of the next:

```python {.marimo}
fbqc.unroll(2).draw(figsize=(12, 7))
```

## Level 2: the module and its ZX controller

The `opening` functor sends `chip` to the module below and `controller` to a
ZX diagram on bits. In the module, the six photons of a fresh ring are stored
one tick, the held photons fuse with those of the neighbours along $x$ and $y$
and with the next layer along $z$, and `route` releases the held data qubit
when the controller says so, after `correct` applies its Pauli frame.

```python {.marimo}
ring = Box("six-ring", Ty(), qubit ** 6)
store = Box("store", qubit, qubit)
fuse = Box("fuse", bit @ qubit @ qubit, bit @ bit)
route = Box("route", bit @ qubit, qubit @ qubit)
correct = Box("correct", bit @ qubit, qubit)
decoder = Box("decoder", bit ** 6 @ bit, bit @ bit @ bit)


@Diagram.from_callable(
    dom=qubit ** 2 @ qubit ** 7 @ bit ** 5,
    cod=qubit ** 2 @ qubit @ qubit ** 7 @ bit ** 6)
def module(in_x, in_y, *rest):
    held, (b_x, b_y, b_z, correction, release) = rest[:7], rest[7:]
    px, mx, py, my, pz, mz = held[:6]
    to_fuse, released = route(release, held[6])
    syndrome = (*fuse(b_x, px, in_x), *fuse(b_y, py, in_y),
                *fuse(b_z, to_fuse, mz))
    fresh = [store(q) for q in ring()]
    return (mx, my, correct(correction, released), *fresh, store(pz),
            *syndrome)


module.draw(figsize=(12, 8))
```

The controller works on bits only. Its register holds the fusion basis, the
Pauli frame and the decoder's state. A Z spider copies the basis to the three
fusions and an X spider of phase 1/2 negates it, so that neighbouring fusions
alternate in the checkerboard $(x + y + z) \bmod 2$. An X spider XORs the
decoder's correction into the frame, and a Z spider copies the frame out to
`correct` and back to the register. The decoder, union-find on the syndrome
graph, stays a box on bits.

```python {.marimo}
NOT, COPY = classical.X(1, 1, .5), classical.Z(1, 2)
SQRT2 = classical.Scalar(2 ** .5)
XOR = classical.X(2, 1) @ classical.ClassicalBox(  # normalised: XOR on bits
    "√2", SQRT2.density_matrix, SQRT2.dom, SQRT2.cod)


@Diagram.from_callable(dom=bit ** 6 @ bit ** 3, cod=bit ** 5 @ bit ** 3)
def zx_controller(*bits):
    syndrome, (basis, frame, state) = bits[:6], bits[6:]
    b_x, b_y, b_z, b_next = classical.Z(1, 4)(basis)
    state, correction, release = decoder(*syndrome, state)
    frame_out, frame_next = COPY(XOR(frame, correction))
    return (b_x, NOT(b_y), b_z, frame_out, release,
            NOT(b_next), frame_next, state)


sizes = {NEIGHBOURS: qubit ** 2, MEMORY: qubit ** 7, CONTROLS: bit ** 5,
         SYNDROME: bit ** 6, REGISTER: bit ** 3}
opening = Functor(
    ob_map=lambda x: sizes.get(x, x),
    ar_map=lambda box: {chip: module, controller: zx_controller}.get(box, box))
opened = opening(fbqc_tick).feedback(mem=opening(MEMORY @ CONTROLS @ REGISTER))
zx_controller.draw(figsize=(8, 6))
```

The NOT, XOR and copy are the spiders they should be, on bits:

```python {.marimo}
def bits_of(state):
    return np.round(state.double().to_tensor().eval().array.real, 6)


assert (bits_of(classical.Bit(0) >> NOT) == [0, 1]).all()
for _a, _b in itertools.product((0, 1), repeat=2):
    _out = bits_of(classical.Bit(_a) @ classical.Bit(_b) >> XOR)
    assert np.allclose(_out, np.eye(2)[_a ^ _b], atol=1e-5)
assert (bits_of(classical.Bit(1) >> COPY) == [[0, 0], [0, 1]]).all()
opened.draw(figsize=(16, 12), wire_labels=False)
```

## Level 3: the semantic functor

The semantic functor sends a qubit to two modes, the dual rail, and each box to
the optics that implements it, every error source a box:

- `six-ring`: the ring graph state in dual rail, its photons in
  `internal_states` (distinguishability $p$), each kept with the source
  efficiency $\eta_s$;
- `store`: a tick in the loop, loss $\delta$ on both rails;
- `fuse`: Grice's boosted fusion, $q = 3/4$, with detector efficiency
  $\eta_d$, read in the basis its control bit sets: an erasure flag and a
  parity, $XX$ on type-A edges and $ZZ$ on type-B edges;
- `route`, `correct`: a switch and a Pauli $X$ controlled by bits.

```python {.marimo}
SWAP = modes.Gate(np.array([[0, 1], [1, 0]]), 2, 2, "X")
KEEP = modes.Gate(np.eye(2), 2, 2, "keep")
ROUTE = modes.Gate(np.kron([[0, 1], [1, 0]], np.eye(2)), 4, 4, "route")
KEEP4 = modes.Gate(np.eye(4), 4, 4, "keep")


def read(bits):
    """The erasure flag and parity of a fusion in the basis it is told."""
    basis, z_known, zz, x_known, xx = bits
    return [int(not z_known), zz] if basis else [int(not x_known), xx]


@Diagram.from_callable(dom=Ty(), cod=qubit ** 6)
def ring_state():
    legs = [qubits.Z(0, 3)() for _ in range(6)]
    for i in range(6):
        qubits.Z(2, 0)(qubits.H()(legs[i][2]), legs[(i + 1) % 6][1])
    return tuple(leg[0] for leg in legs)


def losses(gamma, n):
    return Diagram.id().tensor(*[modes.PhotonLoss(gamma)] * n)


def semantics(delta, eta_s=1, eta_d=1, internal_states=None):
    boxes = {
        ring: ring_state >> modes.DualRail(6, internal_states)
        >> losses(eta_s, 12),
        store: losses(1 - delta, 2),
        fuse: bit @ (qmode ** 4 @ BF.ancilla() >> BF.network()
                     >> losses(eta_d, 8) >> modes.NumberResolvingMeasurement(8)
                     >> ClassicalFunction(BF.outcome, mode ** 8, bit ** 4))
        >> ClassicalFunction(read, bit ** 5, bit ** 2),
        route: bit @ qmode ** 2 @ modes.Create(0, 0)
        >> BitControlledGate(ROUTE, KEEP4),
        correct: BitControlledGate(SWAP, KEEP),
    }
    return Functor(ob_map={qubit: qmode ** 2},
                   ar_map=lambda box: boxes.get(box, box))


S = semantics(.02, .99, .98)
S(ring).draw(figsize=(7, 6))
```

```python {.marimo}
S(fuse).draw(figsize=(7, 6))
```

The whole tick under the semantic functor is one diagram of
`discopy.photonic` channels, closed with feedback on its photons and bits:

```python {.marimo}
one_diagram = S(opening(fbqc_tick)).feedback(
    mem=S(opening(MEMORY @ CONTROLS @ REGISTER)))
assert one_diagram.dom == S(opening(NEIGHBOURS))
one_diagram.draw(figsize=(24, 18), wire_labels=False)
```

## The numbers of one fusion edge

An edge of the fusion network is a Bell pair of dual-rail qubits held $w$ ticks
in total, then fused. Its law, computed from the optics of the semantic
functor, is the input of the decoder.

```python {.marimo}
def bell(z, x, states=None):
    rails = [(1, 0, 1 - z, z), (0, 1, z, 1 - z)]
    return Channel("Bell", (
        zw.Create(*rails[0], internal_states=states)
        + zw.Create(*rails[1], internal_states=states)
        @ diagram.Scalar((-1) ** x)) @ diagram.Scalar(.5 ** .5))


def edge_law(waits, basis, delta, eta_s=1., eta_d=1.):
    """Probabilities that an edge is erased, flipped or read right."""
    law = defaultdict(float)
    for z, x in itertools.product((0, 1), repeat=2):
        held = Diagram.id().tensor(*[
            modes.PhotonLoss(eta_s * (1 - delta) ** w)
            for w in (waits[0], waits[0], waits[1], waits[1])])
        optics = (bell(z, x) >> held @ BF.ancilla() >> BF.network()
                  >> losses(eta_d, 8)).dilate()
        amplitudes = np.asarray(optics.to_path().eval(0).array).ravel()
        for counts, a in zip(occupation_numbers(4, len(optics.cod)),
                             amplitudes):
            if abs(a) < 1e-14:
                continue
            erased, parity = read([basis, *BF.outcome(counts[:8])])\
                if sum(counts[:8]) == 4 else (1, 0)
            law["erased" if erased else "flip" if parity != (z if basis else x)
                else "ok"] += abs(a) ** 2 / 4
    return law


_rows = []
for _waits, _basis, _delta, _eta_s, _eta_d in (
        ((1, 1), 0, .02, 1, 1), ((1, 1), 1, .02, 1, 1),
        ((2, 1), 0, .02, 1, 1), ((1, 1), 0, .02, .99, .98)):
    _law = edge_law(_waits, _basis, _delta, _eta_s, _eta_d)
    _kept = _eta_s ** 2 * _eta_d ** 4 * (1 - _delta) ** sum(_waits)
    _formula = 1 - _kept * (.75 if _basis == 0 else 1)
    assert np.isclose(_law["erased"], _formula) and not _law["flip"]
    _rows.append(f"| {_waits} | {'XX (A)' if _basis == 0 else 'ZZ (B)'} | "
                 f"{_eta_s}, {_eta_d} | {_law['erased']:.6f} | {_formula:.6f} |")
mo.md("\n".join([
    "| waits | type | $\\eta_s, \\eta_d$ | erasure, diagram | erasure, letter |",
    "|---|---|---|---|---|"] + _rows))
```

At $p = 1$ the diagram gives the letter's rates exactly: a type-A edge is
erased with probability $1 - \tfrac34 (1 - \delta)^w$ and a type-B edge with
$1 - (1 - \delta)^w$, and neither flips. Source and detector efficiencies
multiply the survival as $\eta_s^2 \eta_d^4$: the two data photons pass a
source and all four photons a detector. The letter folds
$\eta = \eta_s \eta_d$ into Proposition 3 and leaves it out of Fig. 3, so its
decoder sees $\eta_s = \eta_d = 1$.

The letter's earlier version, `91ea323`, used a uniform failure of $1/8$ on
every edge, the average of the checkerboard's $1/4$ and $0$. The diagram, like
the letter, puts all the failures on the type-A edges.

### Distinguishability

With every photon in the shared internal mode with probability $p$ and in a
private one otherwise (Renema's model), the law of a fusion is a polynomial in
$p$. To first order in $1 - p$ it is the sum over which single photon is
distinguishable, four diagrams with `inflate`:

```python {.marimo}
def private_law(private):
    """The fusion's law when the photons flagged in `private` are each in
    an internal mode of their own. Each parity is read on its own, so a
    trial that flips both ZZ and XX counts as a flip of each."""
    k = 1 + sum(private)
    basis, j, states = np.eye(k), 1, []
    for flag in private:
        states.append(list(basis[j] if flag else basis[0]))
        j += flag
    law = defaultdict(float)
    for z, x in itertools.product((0, 1), repeat=2):
        optics = (bell(z, x, states[:2]) @ BF.ancilla(states[2:])
                  >> BF.network()).inflate(k)
        amplitudes = np.asarray(
            optics.get_kraus().to_path().eval(0).array).ravel()
        for counts, a in zip(occupation_numbers(4, 8 * k), amplitudes):
            if abs(a) < 1e-14:
                continue
            zk, zz, xk, xx = BF.outcome(
                [sum(counts[m * k:(m + 1) * k]) for m in range(8)])
            weight = abs(a) ** 2 / 4
            law["nonid"] += weight * (not zk)
            law["zz_flip"] += weight * (zk and zz != z)
            law["xx_er"] += weight * (zk and not xk)
            law["xx_flip"] += weight * (zk and xk and xx != x)
            law["xx_ok"] += weight * (zk and xk and xx == x)
    return law


slopes = defaultdict(float)
for _i in range(4):
    for _key, _value in private_law(
            [int(_j == _i) for _j in range(4)]).items():
        slopes[_key] += _value
slopes["xx_er"] -= 4 * .25
slopes["xx_ok"] -= 4 * .75
slopes["eps_xx"] = slopes["xx_flip"] / .75  # flip rate given XX is read
slopes["eps_zz"] = slopes["zz_flip"]
letter = {"nonid": 10 / 8, "xx_flip": 40 / 32, "zz_flip": 0,
          "eps_xx": 40 / 24, "eps_zz": 0}
assert np.allclose([slopes[k] for k in letter],
                   [9 / 8, 17 / 16, 5 / 8, 17 / 12, 5 / 8])
mo.md("\n".join(["| quantity | $d/d(1-p)$ at $p = 1$, diagram | letter |",
                 "|---|---|---|"] + [
    f"| {k} | {slopes[k]:.4f} | {v:.4f} |" for k, v in letter.items()]))
```

Here the diagram and the letter disagree. To first order in $1 - p$:

- the diagram flags heralded non-ideal patterns at rate $9/8$, the letter at
  $10/8$;
- the diagram flips $XX$ with probability $17/16$, the letter $40/32$, over
  all outcomes, trials that also flip $ZZ$ included; dividing by the $XX$
  success $3/4$ gives the flip rate the decoder uses,
  $\varepsilon_{XX} \approx \tfrac{17}{12} (1 - p)$ for the diagram and
  $\varepsilon_{XX} \approx \tfrac53 (1 - p)$ for the letter;
- the diagram also flips $ZZ$, at rate $5/8$, from a distinguishable ancilla
  photon, and the letter has $\varepsilon_{ZZ} = 0$.

Either the letter's interferometer or ancilla differs from the one of
`BoostedFusionTypeII`, which reaches $q = 3/4$ and agrees with the letter at
$p = 1$, or its closed forms are wrong. The letter's code states the formulas
but not the enumeration behind them, so this notebook cannot tell which. The
distinguishability panel of Fig. 3 rests on them.
