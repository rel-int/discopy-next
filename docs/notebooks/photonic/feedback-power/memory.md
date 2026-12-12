---
title: Memory
marimo-version: 0.24.0
---

```python {.marimo}
import marimo as mo
```

# Entanglement persistence

This notebook reproduces the entanglement-persistence section of the letter
*Quantifying the power of feedback in photonic quantum computing* (de Felice and
Le Douarec,
[rel-int/PhotonicFeedback](https://github.com/rel-int/PhotonicFeedback) at
`0bceadb`): its Proposition 4, proved in Sec. S5 of the Supplemental Material,
the protocols it compares and its Fig. 3. The protocols are ranked by how long
the entanglement of the light they release survives a gap in time:

1. **no optical memory**, a circuit (i) or an electronic loop alone: nothing
   survives a tick;
2. **a photonic loop** (ii): whatever the chip, entanglement decays as
   $\gamma^{\Delta/2}$, so it survives $O(\delta^{-1} \log L)$ ticks;
3. **both loops** (iii): a constant-wait six-ring fusion-based quantum memory
   keeps a logical Bell pair for a time exponential in its code distance.

Every protocol is a `discopy.photonic` diagram. The decoder simulation of Fig. 3
replaces `figures/persistence.py` of the letter and reproduces its
`persistence.json` exactly.

```python {.marimo}
import itertools
import math
from collections import defaultdict, deque

import matplotlib.pyplot as plt
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from scipy.stats import beta, unitary_group

from discopy.photonic import modes
from discopy.photonic.channel import Diagram, bit, mode, qmode
from discopy.photonic.classical import (
    Bit, BitControlledGate, ClassicalBox, ClassicalFunction)
from discopy.photonic.qubits import Ket, Z
from discopy.photonic.core.path import npperm, occupation_numbers
from discopy.photonic.sampling import Interferometer

count = modes.NumberResolvingMeasurement


def density_matrix(diagram):
    """The density matrix of a state on qmodes, kets before bras: eval
    returns its axes alternating ket and bra, mode by mode."""
    rho = diagram.eval().density_matrix
    n = rho.ndim // 2
    return rho.transpose(*range(0, 2 * n, 2), *range(1, 2 * n, 2))


def reduce(rho, keep):
    """The marginal on the modes `keep` of a density matrix with one axis
    per ket and per bra, as a matrix."""
    n = rho.ndim // 2
    for i in sorted(set(range(n)) - set(keep), reverse=True):
        rho = np.trace(rho, axis1=i, axis2=i + rho.ndim // 2)
    side = int(np.prod(rho.shape[:rho.ndim // 2]))
    return rho.reshape(side, side)
```

## 1. Gap-$\Delta$ entanglement

Cut the stationary stream of released light at tick $t$, discard the $\Delta$
ticks $t + 1, \dots, t + \Delta$, and let $\omega^{(\ell)}_\Delta$ be the state of
the light released in the past $P = [t - \ell + 1, t]$ and the future
$F_\Delta = [t + \Delta + 1, t + \Delta + \ell]$, averaged over every internal
outcome, those of the gap included. Its distance to the separable states, and the
longest gap over which it stays above $\epsilon$, are

$$D_{\mathrm{sep}}(\Delta) = \lim_{\ell \to \infty} \inf_{\sigma \in \mathrm{SEP}}
\tfrac12 \bigl\|\omega^{(\ell)}_\Delta - \sigma\bigr\|_1, \qquad
\Delta_\star(\epsilon) = \sup\{\Delta \geq 0 : D_{\mathrm{sep}}(\Delta) \geq \epsilon\}.$$

**Proposition 4** (entanglement persistence). For every device that converges,
fed light whose one-photon matrix obeys $\Gamma \leq \lambda I$ ($\lambda = \eta_s
\bar q$ for Fock sources), with $c_\lambda = \sqrt{\lambda(\lambda + 1)}$:

- (i) without optical memory, $D_{\mathrm{sep}}(\Delta) = 0$ for every $\Delta$;
- (ii) for every passive photonic loop, whatever $U$, $N$, $M$, $L$, $\delta > 0$
  and $p$, with $A = \sqrt\gamma\, U_{LL}$,
  $$D_{\mathrm{sep}}(\Delta) \leq 2 c_\lambda \sum_{r=1}^L \arcsin \sigma_r(A^\Delta)
  \leq \pi c_\lambda L \gamma^{\Delta/2}, \qquad
  \Delta_\star(\epsilon) \leq \frac{2 \ln(\pi c_\lambda L / \epsilon)}{-\ln(1 - \delta)};$$
- (iii) every POVM element $0 \leq M \leq I$ on $P \cup F_\Delta$ with separable
  ceiling $w_{\mathrm{sep}} = \sup_{\sigma \in \mathrm{SEP}} \mathrm{tr}(M\sigma)$
  certifies $D_{\mathrm{sep}}(\Delta) \geq \mathrm{tr}(M \omega_\Delta) -
  w_{\mathrm{sep}}$: a Bell projection, with $w_{\mathrm{sep}} = 1/2$, certifies
  $F_{\Phi^+} - 1/2$, and a CHSH value $S$ certifies $(S - 2)/(4\sqrt 2)$. With
  both loops, $\Delta_\star(\epsilon)$ is unbounded in $1/\delta$.

## 2. No optical memory

A circuit (i) sends every photon of a tick to a detector or a port in that tick,
so the ticks are independent and $\omega_\Delta = \rho_P \otimes \rho_{F_\Delta}$.
An electronic loop alone remembers outcomes but no light: the released light is
a mixture $\sum_r P(r)\, \rho_P(r) \otimes \rho_{F_\Delta}(r)$ over the record $r$,
correlated but separable. In the loop below, each tick sends a photon through a
balanced beam splitter, releases one output and counts the other, and routes a
fresh photon to one of two ports according to the count of the previous tick. The
controller's memory is one bit, fed back as a feedback loop on `bit`.

```python {.marimo}
SWAP = modes.Gate(np.array([[0, 1], [1, 0]]), 2, 2, "swap")
KEEP = modes.Gate(np.eye(2), 2, 2, "keep")
ZERO = ClassicalBox("0", Bit(0).density_matrix, Bit(0).dom, bit)


@Diagram.from_callable(dom=bit, cod=qmode ** 3 @ bit)
def routed_tick(last):
    released, counted = modes.HadamardBS()(*modes.Create(1, 0)())
    routed = BitControlledGate(SWAP, KEEP)(last, *modes.Create(1, 0)())
    clicked = ClassicalFunction(lambda x: [min(x[0], 1)], mode, bit)(count(1)(counted))
    return (released, *routed, clicked)


electronic_loop = routed_tick.feedback(mem=bit, state=ZERO)
electronic_loop.draw(figsize=(6, 5))
```

Two ticks unrolled: the light of the first tick fixes which port the photon of the
second uses, one bit of mutual information, yet the state is diagonal in the
photon numbers, hence separable, and its partial transpose is positive.

```python {.marimo}
def entropy(values):
    values = np.asarray(values)
    values = values[values > 1e-12]
    return float(-values @ np.log2(values))


_rho = density_matrix(electronic_loop.unroll(1)).reshape(2 ** 6, 2 ** 6)
_joint = np.diag(_rho).real.reshape(2 ** 3, 2 ** 3)
assert np.allclose(_rho, np.diag(np.diag(_rho)))
_partial_transpose = _rho.reshape((8, 8) * 2).transpose(2, 1, 0, 3).reshape(64, 64)
assert np.linalg.eigvalsh(_partial_transpose).min() > -1e-12
_information = entropy(_joint.sum(1)) + entropy(_joint.sum(0)) - entropy(_joint.ravel())
assert np.isclose(_information, 1)
mo.md(f"Mutual information between the two ticks: {_information:.3f} bit; "
      "smallest eigenvalue of the partial transpose: "
      f"{np.linalg.eigvalsh(_partial_transpose).min():.1e}.")
```

This is why $D_{\mathrm{sep}}$ is unconditioned: mutual information, or
entanglement conditioned on the outcomes of the gap, would credit an electronic
loop with correlations that no quantum memory carries.

## 3. A photonic loop: passive decay

A passive loop forgets: the amplitude that reaches $F_\Delta$ from the memory at
the cut crosses all $\Delta$ ticks of the gap, so it is bounded by the singular
values of $A^\Delta$. The bound depends on the memory size $L$ only, so the
passive cap on the persistence time grows as $\delta^{-1} \log L$. At
$\delta = 0.02$, single photons ($\lambda = 1$) and $\epsilon = 0.05$, for the
memory sizes of Sec. 4:

```python {.marimo}
EPS, DELTA = .05, .02


def passive_cap(gap, L, delta, lam=1.):
    """Proposition 4(ii): D_sep(gap) <= pi c_lambda L gamma^(gap / 2)."""
    return min(1., math.pi * math.sqrt(lam * (lam + 1)) * L * (1 - delta) ** (gap / 2))


def passive_persistence(L, delta, eps=EPS, lam=1.):
    """Proposition 4(ii): the longest gap a passive loop of L modes can bridge."""
    return 2 / -math.log(1 - delta) * math.log(
        math.pi * math.sqrt(lam * (lam + 1)) * L / eps)


assert round(passive_persistence(686, DELTA), 1) == 1090.7
assert round(passive_persistence(1134, DELTA), 1) == 1140.5
assert f"{passive_cap(3000, 1134, DELTA):.4e}" == "3.4785e-10"
mo.md("\n".join(["| $L$ | passive cap on $\\Delta_\\star(0.05)$ | cap on $D_{\\mathrm{sep}}(3000)$ |",
                 "|---|---|---|"]
                + [f"| {_L} | {passive_persistence(_L, DELTA):.1f} | "
                   f"{passive_cap(3000, _L, DELTA):.1e} |" for _L in (686, 1134)]))
```

The simplest passive protocol that carries entanglement across a gap is a delay
line. At every tick a photon meets a balanced beam splitter: one output is
released at once and the other enters a shift register of $k$ memory modes, each
with transmission $\gamma$, and is released $k$ ticks later. The two halves of a
photon are then $\Delta = k - 1$ ticks apart.

```python {.marimo}
def delay_line(k, gamma):
    """(memory) -> (released now, released k ticks late, memory)."""
    @Diagram.from_callable(dom=qmode ** k, cod=qmode ** (2 + k))
    def tick(*memory):
        now, stored = modes.HadamardBS()(*modes.Create(1, 0)())
        held = [modes.PhotonLoss(gamma)(x) for x in (stored, *memory[:-1])]
        return (now, memory[-1], *held)
    return tick.feedback(mem=qmode ** k, state=modes.Create(*[0] * k))


delay_line(2, .995).draw(figsize=(6, 5))
```

Unrolled over $k + 1$ ticks, the released mode of the first tick and the late mode
of the last are in $(|10\rangle + \sqrt{\gamma^k}|01\rangle)/\sqrt2$ mixed with the
vacuum, with Bell fidelity $F = (1 + \gamma^{k/2})^2/4$. By Proposition 4(iii) the
parties certify $D_{\mathrm{sep}}(\Delta) \geq F - 1/2$ on those two modes. The
mode matrix of the same diagram, `Interferometer.from_diagram(...).block`, gives
the only singular value of $A^\Delta$, $\gamma^{\Delta/2}$, which bounds
$D_{\mathrm{sep}}$ from above.

```python {.marimo}
def bell_fidelity(k, gamma):
    rho = reduce(density_matrix(delay_line(k, gamma).unroll(k)), (0, 2 * k + 1))
    bell = np.array([0, 1, 1, 0]) / np.sqrt(2)
    return float(bell @ rho.real @ bell)


_rows = []
for _k in (1, 2, 3):
    _gamma = .8
    _F = bell_fidelity(_k, _gamma)
    assert np.isclose(_F, (1 + _gamma ** (_k / 2)) ** 2 / 4)
    _A = Interferometer.from_diagram(delay_line(_k, _gamma)).block
    _sigma = np.linalg.svd(np.linalg.matrix_power(_A, _k - 1), compute_uv=False)
    assert np.allclose(sorted(_sigma), [0] * (_k - 1) + [_gamma ** ((_k - 1) / 2)])
    _bound = 2 * math.sqrt(2) * sum(np.arcsin(np.minimum(_sigma, 1)))
    _rows.append(f"| {_k - 1} | {_F:.4f} | {_F - .5:.4f} | {max(_sigma):.4f} | {min(1, _bound):.4f} |")
mo.md("\n".join(["| $\\Delta$ | $F_{\\Phi^+}$ | lower bound | $\\sigma_1(A^\\Delta)$ | upper bound |",
                 "|---|---|---|---|---|"] + _rows) + "\n\nat $\\gamma = 0.8$.")
```

Against the gap, at $\delta = 0.02$: the delay line's certificate vanishes once
$\gamma^{(\Delta + 1)/2} < \sqrt 2 - 1$, after about 85 ticks, and the upper bound
of Proposition 4(ii) falls below $\epsilon = 0.05$ after about 400. A
Haar-random chip with $L = 4$ memory modes and $M = 4$ sources forgets within tens
of ticks: its block $U_{LL}$ contracts on its own, so the uniform bound
$\pi c_\lambda L \gamma^{\Delta/2}$, which holds for every chip, is far from tight
for it.

```python {.marimo}
_gaps = np.arange(0, 801, 5)
_gamma = 1 - DELTA
_witness = np.maximum(0, (1 + _gamma ** ((_gaps + 1) / 2)) ** 2 / 4 - .5)
_delay_bound = np.minimum(1, 2 * math.sqrt(2) * np.arcsin(_gamma ** (_gaps / 2)))
_haar = Interferometer(unitary_group.rvs(8, random_state=4), loop=4, inputs=(1, ) * 4,
                       transmissivity=_gamma).block
_haar_bound = [min(1, 2 * math.sqrt(2) * np.arcsin(np.minimum(1, np.linalg.svd(
    np.linalg.matrix_power(_haar, int(_g)), compute_uv=False))).sum()) for _g in _gaps]
_uniform = [passive_cap(_g, 4, DELTA) for _g in _gaps]
assert all(_w <= _b for _w, _b in zip(_witness, _delay_bound))
assert 80 < _gaps[_witness > 0].max() < 90

fig_passive, _ax = plt.subplots(figsize=(6, 3))
_ax.plot(_gaps, _witness, color="#dc2626", label="delay line, certified lower bound")
_ax.plot(_gaps, _delay_bound, color="#dc2626", ls="--", label="delay line, upper bound")
_ax.plot(_gaps, _haar_bound, color="#2563eb", label="Haar chip $L = 4$, upper bound")
_ax.plot(_gaps, _uniform, color="#2563eb", ls=":", label="$\\pi c_\\lambda L \\gamma^{\\Delta/2}$, $L = 4$")
_ax.axhline(EPS, color="gray", lw=.6)
_ax.set_xlabel("gap $\\Delta$ (ticks)")
_ax.set_ylabel("$D_{\\mathrm{sep}}(\\Delta)$")
_ax.set_title(f"Passive loops at $\\delta = {DELTA}$", fontsize=9)
_ax.legend(fontsize=7, frameon=False)
fig_passive.tight_layout()
fig_passive
```

## 4. Both loops: constant-wait six-ring fusion-based memory

With both loops, the device of Sec. S5.1 keeps a logical Bell pair in a distance-$d$
surface code. At every tick $d^2$ resource-state modules emit a full $d \times d$ layer
of dual-rail six-ring states, one layer per tick. Every photon of a ring waits $\tau$
ticks in the loop for its herald and switching, and the photon of the $z$ fusion one
more tick to meet the next layer, so the loop holds

$$L(d, \tau) = 2d^2(1 + 6\tau)$$

modes, 686 for $d = 7$ and 1134 for $d = 9$ at $\tau = 1$. A renewal cycle of
$T_{\mathrm{run}} = 2\Delta$ ticks releases the reference half of a logical Bell pair
at a start marker and carries the logical half through $R = 2\Delta - \tau$ layers of
fusions while the controller records erasures and parities. It then unencodes the
logical half onto one photon, held $\tau$ more ticks while the last outcomes reach the
decoder, applies the Pauli frame that Union-Find decodes and releases it with an end
marker. [fbqc-protocol.md](fbqc-protocol.html) draws this protocol as one diagram.

```python {.marimo}
def memory_modes(d, tau=1):
    """Optical memory modes of the constant-wait six-ring FBQC memory."""
    return 2 * d * d * (1 + 6 * tau)


assert (memory_modes(7), memory_modes(9)) == (686, 1134)
```

### One fusion edge

An edge of the fusion network is two dual-rail photons held in the loop for $w$
ticks in total, $w = 2\tau$ along $x$ and $y$ and $w = 1 + 2\tau$ along $z$,
independently of $d$, then fused by Grice's boosted type-II fusion,
`modes.BoostedFusionTypeII`, of success $q = 3/4$. Loss in a dual-rail memory is an
erasure: it removes a photon, and the detectors see three photons instead of four.

```python {.marimo}
BF = modes.BoostedFusionTypeII


def fusion_edge(waits, gamma):
    """Two dual-rail qubits held waits[0] and waits[1] ticks, then fused."""
    held = Diagram.id().tensor(*[modes.PhotonLoss(gamma ** w)
                                 for w in (waits[0], waits[0], waits[1], waits[1])])
    return held >> BF()


fusion_edge((1, 1), .98).draw(figsize=(9, 7))
```

The photons that survive the waits of an edge, from the diagram:

```python {.marimo}
_rows = []
for _waits in ((1, 1), (2, 1), (3, 2)):
    _pair = (Ket("+") @ Ket("+") >> modes.DualRail(2)
             >> Diagram.id().tensor(*[modes.PhotonLoss((1 - DELTA) ** w) for w in
                                      (_waits[0], _waits[0], _waits[1], _waits[1])])
             >> count(4))
    _kept = sum(v for k, v in _pair.eval().prob_dist().items() if sum(k) == 2)
    assert np.isclose(_kept, (1 - DELTA) ** sum(_waits))
    _rows.append(f"| {_waits} | {_kept:.6f} | {(1 - DELTA) ** sum(_waits):.6f} |")
mo.md("\n".join(["| waits | both photons kept, diagram | $(1 - \\delta)^w$ |",
                 "|---|---|---|"] + _rows))
```

The fusions are oriented in a checkerboard: in the primal syndrome graph, a fusion
at $(x, y, z)$ measures $XX$ when $x + y + z$ is even (type A) and $ZZ$ otherwise
(type B), and the shift by one lattice step that exchanges them makes the primal and
dual graphs isomorphic. The boosted fusion always reads $ZZ$ and reads $XX$ three
times out of four, so at $p = 1$ a type-A edge is erased with probability
$1 - \tfrac34 (1 - \delta)^w$, a type-B edge with $1 - (1 - \delta)^w$, and neither
flips; [fbqc-protocol.md](fbqc-protocol.html) computes these rates from the optics.
The letter at `91ea323` spread the failure evenly instead, $1/8$ on every edge.

### Distinguishability: two sets of rates

Partly distinguishable photons erase more fusions and flip some parities, unheralded.
In Renema's model each of the four photons of a fusion is in the shared internal mode
with probability $p$ and in a private one otherwise. The letter states closed forms
for the four-photon Grice channel:

$$p_{\mathrm{nonid}} = \frac{3 - p^2 - 2p^4}{8},\quad
p_{XX\text{-er}} = \frac{1 + 3p^4}{16},\quad
\varepsilon_{XX} = \frac{9 + 2p^2 - 11p^4}{18 + 4p^2 + 2p^4},\quad
\varepsilon_{ZZ} = 0.$$

The same channel, computed from `BoostedFusionTypeII` by permanents over the $2^4$
assignments of private photons, gives other rates. Fig. 3(c) below is drawn with both
until the letter says which fusion network it enumerates.

```python {.marimo}
def letter_rates(p):
    """The letter's per-edge survival of a fusion and its flip rate, by type."""
    p2, p4 = p * p, p ** 4
    nonid, xx_erased = (3 - p2 - 2 * p4) / 8, (1 + 3 * p4) / 16
    ok, flip = (9 + 2 * p2 + 13 * p4) / 32, (9 + 2 * p2 - 11 * p4) / 32
    return dict(keep_a=1 - nonid - xx_erased, flip_a=flip / (ok + flip),
                keep_b=1 - nonid, flip_b=0.)


def fusion_laws():
    """For each set of private photons, the probabilities that the boosted
    fusion erases or flips a type-A (XX) and a type-B (ZZ) edge."""
    network = np.asarray(BF.network().get_kraus().to_path().eval(1).array).T

    def amplitude(inputs, outputs):
        rows = [k for k, n in enumerate(outputs) for _ in range(n)]
        cols = [k for k, n in enumerate(inputs) for _ in range(n)]
        return npperm(network[np.ix_(rows, cols)]) / np.sqrt(
            math.prod(map(math.factorial, outputs + inputs)))

    laws = {}
    for private in itertools.product((0, 1), repeat=4):
        labels = [i + 1 if flag else 0 for i, flag in enumerate(private)]
        groups = sorted(set(labels))
        law = defaultdict(float)
        for z, x in itertools.product((0, 1), repeat=2):
            terms = [((-1) ** (x * a) / 2, ((0, 1)[a], (2, 3)[a ^ z], c0, c1))
                     for a in (0, 1) for c0, c1 in ((4, 5), (6, 7))]
            for combo in itertools.product(*[
                    occupation_numbers(labels.count(g), 8) for g in groups]):
                total = 0
                for coefficient, ports in terms:
                    for g, outputs in zip(groups, combo):
                        inputs = [0] * 8
                        for port, label in zip(ports, labels):
                            inputs[port] += label == g
                        coefficient *= amplitude(tuple(inputs), outputs)
                    total += coefficient
                if abs(total) < 1e-14:
                    continue
                z_known, zz, x_known, xx = BF.outcome(np.sum(combo, axis=0))
                weight = abs(total) ** 2 / 4
                law["erased_a"] += weight * (not (z_known and x_known))
                law["flip_a"] += weight * (z_known and x_known and xx != x)
                law["erased_b"] += weight * (not z_known)
                law["flip_b"] += weight * (z_known and zz != z)
        laws[private] = law
    return laws


LAWS = fusion_laws()


def diagram_rates(p):
    """The per-edge survival and flip rate of `BoostedFusionTypeII`."""
    total = defaultdict(float)
    for private, law in LAWS.items():
        weight = math.prod((1 - p) if flag else p for flag in private)
        for key, value in law.items():
            total[key] += weight * value
    return dict(keep_a=1 - total["erased_a"],
                flip_a=total["flip_a"] / (1 - total["erased_a"]),
                keep_b=1 - total["erased_b"],
                flip_b=total["flip_b"] / (1 - total["erased_b"]))


assert all(np.isclose(diagram_rates(1.)[k], v) for k, v in letter_rates(1.).items())
_x = 1e-6
assert np.isclose(diagram_rates(1 - _x)["flip_a"] / _x, 17 / 12, rtol=1e-4)
assert np.isclose(diagram_rates(1 - _x)["flip_b"] / _x, 5 / 8, rtol=1e-4)
_rows = []
for _p in (1 - 1e-3, 1 - 1e-2):
    _l, _d = letter_rates(_p), diagram_rates(_p)
    _rows += [f"| {1 - _p:.0e} | {_k} | {_l[_k]:.3e} | {_d[_k]:.3e} |" for _k in _l]
mo.md("\n".join(["| $1 - p$ | rate | letter | diagram |", "|---|---|---|---|"] + _rows))
```

To first order in $1 - p$ the diagram flips $XX$ at
$\varepsilon_{XX} \approx \tfrac{17}{12} (1 - p)$, not $\tfrac53 (1 - p)$, counting
the trials that flip $ZZ$ too, but it also flips $ZZ$, at $\tfrac58 (1 - p)$, when an
ancilla photon is distinguishable, which the letter's closed forms rule out.

### The renewal witness

A cut falls between the start and end markers of one cycle, with both inside the
windows, with probability $q_{\mathrm{str}}(\Delta) = \Delta/(2\Delta + 1)$: the start
must lie in the last $\Delta$ ticks before the cut, out of a cycle of mean length
$2\Delta + 1$ (a geometric idle wait of mean one tick). Matching the two markers at
lag $T_{\mathrm{run}}$ gives a POVM element of separable ceiling $1/2$. The union
bound over the primal and dual logical errors, and the survival of the unencoded half
through the $\tau$ ticks of the decoding hold, give a released Bell fidelity
$F \geq (1 - \delta)^\tau [1 - 2 p_{\log}(R)]$, so Proposition 4(iii) certifies

$$D_{\mathrm{sep}}(\Delta) \geq \frac{\Delta}{2\Delta + 1}
\max\left(0, (1 - \delta)^\tau\,[1 - 2 p_{\log}(2\Delta - \tau)] - \tfrac12\right).$$

The persistence $\Delta_\star(0.05)$ is the largest gap at which this bound, with its
renewal factor, is at least $\epsilon$; at `91ea323` the letter dropped the factor and
the $\tau$ hold.

### The decoder

$p_{\log}(R)$ is sampled on the primal cubic syndrome graph, $(d - 1) \times d
\times R$ bulk checks with rough boundaries along $x$, each edge erased and flipped
at the rate of its type. Without flips the logical fails with probability one half
exactly when the erased edges join the two rough boundaries. With them, the half-edge
Union-Find decoder grows clusters around odd syndromes, peels a correction from their
spanning forests, and fails when correction and error differ across the boundaries.
Both use the random draws of `figures/persistence.py` in the same order, so they
reproduce its numbers exactly.

```python {.marimo}
SEED, HORIZON, R_BLOCK = 20261211, 3000, 60


def syndrome_graph(d, R):
    """The primal syndrome graph: per (z, y) the edge from the left boundary,
    the x edges and the edge to the right boundary, then the y and z edges,
    each with its kind (0 within a layer, 1 across) and checkerboard type."""
    nx, ny, nz = d - 1, d, R
    bulk = nx * ny * nz
    ids = np.arange(bulk).reshape(nz, ny, nx)
    rows_u = np.concatenate([np.full((nz, ny, 1), bulk), ids], axis=2)
    rows_v = np.concatenate([ids, np.full((nz, ny, 1), bulk + 1)], axis=2)
    z, y, x = np.indices((nz, ny, nx + 1))
    zz, yy, xx = np.indices((nz, ny, nx))
    u = np.concatenate([rows_u.ravel(), ids[:, :-1].ravel(), ids[:-1].ravel()])
    v = np.concatenate([rows_v.ravel(), ids[:, 1:].ravel(), ids[1:].ravel()])
    kind = np.concatenate([np.zeros(rows_u.size + ids[:, :-1].size),
                           np.ones(ids[:-1].size)]).astype(np.int8)
    parity = np.concatenate([(x + y + z).ravel(), (xx + yy + zz + 1)[:, :-1].ravel(),
                             (xx + yy + zz)[:-1].ravel()]) % 2
    boundary = np.zeros(len(u), bool)
    boundary[:rows_u.size] = (rows_u == bulk).ravel()
    return dict(d=d, bulk=bulk, u=u, v=v, kind=kind, type_b=parity == 1,
                boundary=boundary)


def failures(graph, delta, rates, tau, samples, rng):
    """Failed runs out of `samples`, and whether every error was erased: then
    a run fails when the erasures span the rough boundaries, and is a
    logical error with probability one half."""
    bulk, u, v, type_b = graph["bulk"], graph["u"], graph["v"], graph["type_b"]
    survival = (1 - delta) ** np.array([2 * tau, 1 + 2 * tau])[graph["kind"]]
    p_erasure = 1 - survival * np.where(type_b, rates["keep_b"], rates["keep_a"])
    flip = np.where(type_b, rates["flip_b"], rates["flip_a"])
    fails = 0
    if not flip.any():
        for _ in range(samples):
            erased = rng.random(len(u)) < p_erasure
            label = connected_components(coo_matrix(
                (np.ones(erased.sum()), (u[erased], v[erased])),
                shape=(bulk + 2, bulk + 2)), directed=False)[1]
            fails += int(label[bulk] == label[bulk + 1])
        return fails, True
    incident = [[] for _ in range(bulk + 2)]
    for e, (a, b) in enumerate(zip(u.tolist(), v.tolist())):
        incident[a].append(e)
        incident[b].append(e)
    for _ in range(samples):
        erased = rng.random(len(u)) < p_erasure
        draw = rng.random(len(u))
        fails += union_find(graph, incident, erased,
                            np.where(erased, draw < .5, draw < flip))
    return fails, False


def union_find(graph, incident, erased, error):
    """Half-edge Union-Find then peeling: 1 if the correction leaves a
    logical flip across the rough boundaries."""
    u, v, boundary, bulk = graph["u"], graph["v"], graph["boundary"], graph["bulk"]
    nodes = bulk + 2
    left, right = bulk, bulk + 1
    syndrome = np.zeros(nodes, np.int8)
    np.bitwise_xor.at(syndrome, u[error], 1)
    np.bitwise_xor.at(syndrome, v[error], 1)
    syndrome[[left, right]] = 0
    parent, parity = list(range(nodes)), syndrome.tolist()
    touches = [False] * bulk + [True, True]
    members = [[i] for i in range(nodes)]

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        a, b = find(a), find(b)
        if a == b:
            return a
        if len(members[a]) < len(members[b]):
            a, b = b, a
        parent[b] = a
        parity[a] ^= parity[b]
        touches[a] = touches[a] or touches[b]
        members[a].extend(members[b])
        members[b] = []
        return a

    def odd(root):
        return parity[root] == 1 and not touches[root]

    grown = np.zeros(len(u), np.int8)
    for e in np.flatnonzero(erased):
        grown[e] = 2
        union(int(u[e]), int(v[e]))
    roots = {find(x) for x in range(bulk) if odd(find(x))}
    while roots:
        edges = set()
        for r in list(roots):
            if not odd(find(r)):
                roots.discard(r)
                continue
            for x in members[find(r)]:
                edges.update(e for e in incident[x] if grown[e] < 2)
        if not edges:
            break
        full = []
        for e in edges:
            grown[e] += odd(find(int(u[e]))) + odd(find(int(v[e])))
            if grown[e] >= 2:
                grown[e] = 2
                full.append(e)
        merged = {union(int(u[e]), int(v[e])) for e in full}
        roots = {r for r in merged if odd(r)} | {
            find(r) for r in roots if odd(find(r))}
    return peel(u, v, boundary, bulk, syndrome, error, grown == 2)


def peel(u, v, boundary, bulk, syndrome, error, support):
    """Peel the grown forest from the leaves, flipping the syndrome; 1 if the
    correction and the error differ by a path between the boundaries."""
    nodes = bulk + 2
    neighbours = [[] for _ in range(nodes)]
    for e in np.flatnonzero(support):
        neighbours[u[e]].append((int(v[e]), e))
        neighbours[v[e]].append((int(u[e]), e))
    seen, order = [False] * nodes, []
    up = [(-1, -1)] * nodes
    for start in [bulk, bulk + 1] + list(range(bulk)):
        if seen[start] or start < bulk and not neighbours[start]:
            continue
        seen[start] = True
        queue = deque([start])
        while queue:
            x = queue.popleft()
            order.append(x)
            for y, e in neighbours[x]:
                if not seen[y]:
                    seen[y] = True
                    up[y] = (x, e)
                    queue.append(y)
    syndrome, crossing = syndrome.copy(), 0
    for x in reversed(order):
        parent, e = up[x]
        if e != -1 and syndrome[x]:
            syndrome[x] ^= 1
            syndrome[parent] ^= 1
            crossing ^= int(boundary[e])
    return (int(np.sum(error & boundary)) & 1) ^ crossing


def p_log(fails, samples, erasure, upper=False):
    """The logical error rate, or its one-sided 95% Clopper-Pearson upper
    bound: half the spanning rate when every error is erased."""
    scale = .5 if erasure else 1.
    if not upper:
        return scale * fails / samples
    return scale * (1. if fails >= samples else
                    float(beta.ppf(.95, fails + 1, samples - fails)))


def d_sep(gap, p, delta, tau=1):
    """The certified lower bound on D_sep(gap) of the renewal witness."""
    fidelity = (1 - delta) ** tau * max(0., 1 - 2 * p)
    return gap / (2 * gap + 1) * max(0., fidelity - .5)


def persistence(p_block, delta, tau=1, eps=EPS, horizon=HORIZON, R=R_BLOCK):
    """Delta_star(eps): the largest gap at which the witness certifies eps,
    with p_log over R = 2 gap - tau layers extrapolated from R_BLOCK layers
    as 1 - 2 p_log(R) = (1 - 2 p_block)^(R / R_BLOCK)."""
    base = 1 - 2 * p_block
    if base <= 0 or (1 - delta) ** tau <= .5:
        return 0
    gaps = np.arange(tau, horizon + 1)
    layers = np.maximum(1, 2 * gaps - tau)
    witness = gaps / (2 * gaps + 1) * ((1 - delta) ** tau * base ** (layers / R) - .5)
    certified = gaps[witness >= eps]
    return int(certified.max()) if certified.size else 0
```

### Fig. 3: gap, loss and distinguishability

Panel (a) samples $p_{\log}$ over the $R = 2\Delta - 1$ layers of each gap, 120
samples a point; panels (b) and (c) sample it over blocks of 60 layers and
extrapolate to the gap at which the certificate falls to $\epsilon = 0.05$, against
a horizon of 3000 ticks, with common random numbers along each curve. Every failure
count, and so every point, equals the one in the letter's `persistence.json`
(seed 20261211). Panel (c) also runs the same draws with the rates of the diagram.

```python {.marimo}
LETTER = {  # failure counts of the letter's persistence.json at 0bceadb
    "a_d9": [0, 4, 3, 11, 9, 15, 18, 19, 23, 30],
    "a_d7": [7, 24, 48, 54, 71, 79, 95, 97, 100, 106],
    "a_above": [120] * 10, "a_block_3e-3": 14,
    "b_d9": [0, 0, 0, 0, 0, 1, 2, 4, 20, 66, 162, 306, 393, 400],
    "b_d7": [2, 4, 4, 6, 12, 19, 27, 39, 78, 159, 258, 369, 394, 399],
    "b_d9_3e-3": [2, 4, 2, 4, 6, 16, 28, 36, 49, 72, 103, 117, 116, 135],
    "c_d9": [0, 0, 0, 0, 0, 2, 3, 9, 15, 28, 59, 95, 116, 126, 112],
    "c_d7": [7, 8, 8, 10, 10, 8, 11, 18, 33, 44, 85, 108, 121, 135, 118],
    "latency_d9": [0, 23, 179, 295, 300]}
LETTER_STAR = {  # and the persistence times it derives from them
    "b_d9": [3000] * 6 + [2899, 1432, 277, 78, 26, 9, 3, 0],
    "b_d9_lo": [2006, 1999, 1991, 1981, 1969, 1234, 921, 626, 191, 63, 23, 8, 3, 0],
    "b_d7": [2997, 1489, 1483, 981, 484, 301, 208, 140, 65, 28, 13, 5, 3, 2],
    "b_d9_3e-3": [894, 441, 887, 437, 287, 102, 55, 40, 27, 15, 7, 3, 4, 0],
    "c_d9": [3000] * 5 + [876, 581, 189, 110, 55, 22, 9, 4, 0, 5],
    "c_d9_lo": [586] * 5 + [275, 222, 106, 70, 39, 16, 6, 0, 0, 0],
    "c_d7": [245, 213, 213, 169, 169, 213, 153, 90, 46, 32, 12, 6, 0, 0, 3],
    "latency_d9": [3000, 177, 16, 5, 0]}

GAPS = [150, 300, 600, 900, 1200, 1500, 1800, 2200, 2600, 3000]
LOSSES = np.geomspace(1e-2, 8e-2, 14)
DISTINGUISHABILITY = np.geomspace(2e-4, 3e-2, 15)
IDEAL = letter_rates(1.)
block7, block9 = syndrome_graph(7, R_BLOCK), syndrome_graph(9, R_BLOCK)

_k, _ = failures(block9, DELTA, letter_rates(1 - 3e-3), 1, 240,
                 np.random.default_rng(SEED + 10))
assert _k == LETTER["a_block_3e-3"]
_p_block = p_log(_k, 240, False)
panel_a = defaultdict(list)
for _i, _gap in enumerate(GAPS):
    _R = 2 * _gap - 1
    _g9, _g7 = syndrome_graph(9, _R), syndrome_graph(7, _R)
    _k9, _ = failures(_g9, DELTA, IDEAL, 1, 120, np.random.default_rng(SEED + 20 + _i))
    _k7, _ = failures(_g7, DELTA, IDEAL, 1, 120, np.random.default_rng(SEED + 40 + _i))
    _kh, _ = failures(_g7, .06, IDEAL, 1, 120, np.random.default_rng(SEED + 60 + _i))
    assert (_k9, _k7, _kh) == (LETTER["a_d9"][_i], LETTER["a_d7"][_i], LETTER["a_above"][_i])
    panel_a["d9"].append(d_sep(_gap, p_log(_k9, 120, True), DELTA))
    panel_a["d9_lo"].append(d_sep(_gap, p_log(_k9, 120, True, upper=True), DELTA))
    panel_a["d7"].append(d_sep(_gap, p_log(_k7, 120, True), DELTA))
    panel_a["above"].append(d_sep(_gap, p_log(_kh, 120, True), .06))
    panel_a["d9_3e-3"].append(d_sep(_gap, .5 * (1 - max(0, 1 - 2 * _p_block) ** (_R / R_BLOCK)), DELTA))

panel_b = defaultdict(list)
for _i, _delta in enumerate(LOSSES):
    _k9, _ = failures(block9, _delta, IDEAL, 1, 400, np.random.default_rng(SEED + 101))
    _k7, _ = failures(block7, _delta, IDEAL, 1, 400, np.random.default_rng(SEED + 102))
    _k3, _ = failures(block9, _delta, letter_rates(1 - 3e-3), 1, 240,
                      np.random.default_rng(SEED + 103))
    assert (_k9, _k7, _k3) == tuple(LETTER[k][_i] for k in ("b_d9", "b_d7", "b_d9_3e-3"))
    panel_b["d9"].append(persistence(p_log(_k9, 400, True), _delta))
    panel_b["d9_lo"].append(persistence(p_log(_k9, 400, True, upper=True), _delta))
    panel_b["d7"].append(persistence(p_log(_k7, 400, True), _delta))
    panel_b["d9_3e-3"].append(persistence(p_log(_k3, 240, False), _delta))

panel_c = defaultdict(list)
for _i, _x in enumerate(DISTINGUISHABILITY):
    for _name, _rates in (("", letter_rates(1 - _x)), ("_diagram", diagram_rates(1 - _x))):
        _k9, _ = failures(block9, DELTA, _rates, 1, 240, np.random.default_rng(SEED + 201))
        _k7, _ = failures(block7, DELTA, _rates, 1, 240, np.random.default_rng(SEED + 202))
        if not _name:
            assert (_k9, _k7) == (LETTER["c_d9"][_i], LETTER["c_d7"][_i])
        panel_c["d9" + _name].append(persistence(p_log(_k9, 240, False), DELTA))
        panel_c["d9_lo" + _name].append(persistence(p_log(_k9, 240, False, upper=True), DELTA))
        panel_c["d7" + _name].append(persistence(p_log(_k7, 240, False), DELTA))

for _key in ("b_d9", "b_d9_lo", "b_d7", "b_d9_3e-3", "c_d9", "c_d9_lo", "c_d7"):
    _panel = panel_b if _key[0] == "b" else panel_c
    assert _panel[_key[2:]] == LETTER_STAR[_key], _key
```

```python {.marimo}
_passive, _active, _red, _amber, _gray, _cap = (
    "#16a34a", "#2563eb", "#dc2626", "#d97706", "#6b7280", "#15803d")
_L9, _L7 = memory_modes(9), memory_modes(7)
fig3, (_a, _b, _c) = plt.subplots(1, 3, figsize=(12, 3.6))

_x = np.linspace(0, HORIZON, 300)
_cap9 = np.array([passive_cap(_g, _L9, DELTA) for _g in _x])
_a.fill_between(_x / 1e3, 0, np.minimum(_cap9, .3), color=_passive, alpha=.12)
_a.fill_between(_x / 1e3, np.minimum(_cap9, .3), .3, color=_active, alpha=.07)
_a.plot(_x / 1e3, _cap9, color=_cap)
_a.plot(_x / 1e3, [passive_cap(_g, _L7, DELTA) for _g in _x], color=_cap, ls=":")
_gaps = np.array(GAPS) / 1e3
_a.fill_between(_gaps, panel_a["d9_lo"], panel_a["d9"], color=_red, alpha=.15)
_a.plot(_gaps, panel_a["d9"], "o-", color=_red, ms=3, label="$d = 9$, $p = 1$")
_a.plot(_gaps, panel_a["d7"], "s-", color=_amber, ms=3, label="$d = 7$, $p = 1$")
_a.plot(_gaps, panel_a["d9_3e-3"], "^--", color=_red, ms=3, label="$d = 9$, $1 - p = 3 \\times 10^{-3}$")
_a.plot(_gaps, panel_a["above"], "-.", color=_gray, label="$d = 7$, $\\delta = 0.06$")
_a.axhline(EPS, color="gray", lw=.6)
_a.set(xlim=(0, 3), ylim=(-.01, .3), xlabel="gap $\\Delta$ ($10^3$ ticks)",
       ylabel="$D_{\\mathrm{sep}}(\\Delta)$ bound")
_a.set_title("(a) gap ($\\delta = 0.02$, $\\tau = 1$)", loc="left", fontsize=9)

_top = 3.3
_capb9 = np.array([passive_persistence(_L9, _d) for _d in LOSSES]) / 1e3
_b.fill_between(LOSSES, 0, np.minimum(_capb9, _top), color=_passive, alpha=.12)
_b.fill_between(LOSSES, np.minimum(_capb9, _top), _top, color=_active, alpha=.07)
_b.plot(LOSSES, _capb9, color=_cap, label="(ii) passive bound, $L(9)$")
_b.plot(LOSSES, [passive_persistence(_L7, _d) / 1e3 for _d in LOSSES], color=_cap, ls=":",
        label="(ii) passive bound, $L(7)$")
_b.fill_between(LOSSES, np.array(panel_b["d9_lo"]) / 1e3, np.array(panel_b["d9"]) / 1e3,
                color=_red, alpha=.15)
_b.plot(LOSSES, np.array(panel_b["d9"]) / 1e3, "o-", color=_red, ms=3)
_b.plot(LOSSES, np.array(panel_b["d7"]) / 1e3, "s-", color=_amber, ms=3)
_b.plot(LOSSES, np.array(panel_b["d9_3e-3"]) / 1e3, "^--", color=_red, ms=3)
_b.set(xscale="log", ylim=(-.1, _top), xlabel="loss per tick $\\delta$",
       ylabel="$\\Delta_\\star(0.05)$ ($10^3$ ticks)")
_b.set_title("(b) loss ($\\tau = 1$)", loc="left", fontsize=9)
_b.minorticks_off()
_b.set_xticks([.01, .02, .04, .08], ["0.01", "0.02", "0.04", "0.08"])

_capc9 = passive_persistence(_L9, DELTA) / 1e3
_c.axhspan(0, _capc9, color=_passive, alpha=.12)
_c.axhspan(_capc9, _top, color=_active, alpha=.07, label="(iii) active")
_c.axhline(_capc9, color=_cap)
_c.axhline(passive_persistence(_L7, DELTA) / 1e3, color=_cap, ls=":")
_c.plot(DISTINGUISHABILITY, np.array(panel_c["d9"]) / 1e3, "o-", color=_red, ms=3,
        label="$d = 9$, letter's rates")
_c.plot(DISTINGUISHABILITY, np.array(panel_c["d7"]) / 1e3, "s-", color=_amber, ms=3,
        label="$d = 7$, letter's rates")
_c.plot(DISTINGUISHABILITY, np.array(panel_c["d9_diagram"]) / 1e3, "o--", color=_red,
        ms=3, mfc="white", label="$d = 9$, diagram's rates")
_c.plot(DISTINGUISHABILITY, np.array(panel_c["d7_diagram"]) / 1e3, "s--", color=_amber,
        ms=3, mfc="white", label="$d = 7$, diagram's rates")
_c.set(xscale="log", ylim=(-.1, _top), xlabel="distinguishability $1 - p$",
       ylabel="$\\Delta_\\star(0.05)$ ($10^3$ ticks)")
_c.set_title("(c) distinguishability ($\\delta = 0.02$, $\\tau = 1$)", loc="left", fontsize=9)
for _ax in (_b, _c):
    _ax.axhline(HORIZON / 1e3, color="#9ca3af", lw=.75, ls=":")
for _ax in (_a, _b, _c):
    _ax.legend(fontsize=6.5, frameon=False)
fig3.tight_layout()
fig3
```

The numbers the letter quotes from the figure, read from the runs above:

```python {.marimo}
def last_above(curve, caps, grid):
    """The largest grid value at which the curve is still above its cap."""
    return max(x for x, v, c in zip(grid, curve, caps) if v > c)


_L9 = memory_modes(9)
_cap_loss = [passive_persistence(_L9, _d) for _d in LOSSES]
_cap_p = [passive_persistence(_L9, DELTA)] * len(DISTINGUISHABILITY)
_quotes = {
    "passive cap on Delta_star, d = 9": (passive_persistence(_L9, DELTA), 1141),
    "passive cap on D_sep(3000), d = 9": (passive_cap(HORIZON, _L9, DELTA), 3.5e-10),
    "D_sep(3000), d = 9": (panel_a["d9"][-1], .118),
    "its 95% lower bound": (panel_a["d9_lo"][-1], .082),
    "loss up to which d = 9 is active": (last_above(panel_b["d9"], _cap_loss, LOSSES), .031),
    "... its lower bound": (last_above(panel_b["d9_lo"], _cap_loss, LOSSES), .026),
    "1 - p up to which d = 9 is active": (last_above(panel_c["d9"], _cap_p, DISTINGUISHABILITY), 8.4e-4),
}
for _name, (_value, _letter) in _quotes.items():
    assert abs(_value - _letter) / _letter < .05, _name
_diagram = last_above(panel_c["d9_diagram"], _cap_p, DISTINGUISHABILITY)
mo.md("\n".join(["| quantity | here | letter |", "|---|---|---|"]
                + [f"| {_n} | {_v:.3g} | {_l:.3g} |" for _n, (_v, _l) in _quotes.items()]
                + [f"| 1 - p up to which d = 9 is active, diagram's rates | {_diagram:.3g} | |"]))
```

The letter's text rounds $D_{\mathrm{sep}}(3000) = 0.1175$ up to $0.118$. With the
diagram's rates, $d = 9$ leaves the active region at a smaller distinguishability:
the extra $ZZ$ flips cost more than the slower $XX$ flips save.

### Latency

Latency is more loss: every fusion photon waits $\tau$ more ticks, so the waits of
the edges grow by $2\tau$ and the decoding hold by $\tau$, while the passive cap grows
only through $\log L(d, \tau)$. At $\delta = 0.02$ and $p = 1$, $d = 9$ is in the
active region at $\tau = 1$ and drops below it at $\tau = 2$.

```python {.marimo}
TAUS = [1, 2, 3, 4, 5]
latency = []
for _tau in TAUS:
    _k, _ = failures(block9, DELTA, IDEAL, _tau, 300, np.random.default_rng(SEED + 300 + _tau))
    assert _k == LETTER["latency_d9"][_tau - 1]
    latency.append(persistence(p_log(_k, 300, True), DELTA, _tau))
assert latency == LETTER_STAR["latency_d9"]
_caps = [passive_persistence(memory_modes(9, _tau), DELTA) for _tau in TAUS]
assert [_v > _c for _v, _c in zip(latency, _caps)] == [True] + [False] * 4
mo.md("\n".join(["| $\\tau$ | $L(9, \\tau)$ | passive cap | $\\Delta_\\star(0.05)$ |",
                 "|---|---|---|---|"]
                + [f"| {_t} | {memory_modes(9, _t)} | {_c:.0f} | {_v} |"
                   for _t, _c, _v in zip(TAUS, _caps, latency)]))
```

## What changed since `91ea323`

The letter's first version of this memory, at `91ea323`, emitted a row of $d$ rings
per tick, so its $z$ photons waited $d$ ticks and the waits grew with the distance.
The version above keeps every wait bounded, and with it the exponential persistence
at fixed loss. Two points this notebook raised against `91ea323` are now in the
letter: $L$ counts the herald wait of all six photons of a ring, and the persistence
keeps the renewal factor of the witness.

| | `91ea323` | `0bceadb` |
|---|---|---|
| layers per tick | a row, $1/d$ of a layer | a full layer |
| waits $w$ | $2\tau$, $1 + 2\tau$, $d + 2\tau$ | $2\tau$, $1 + 2\tau$ |
| memory modes $L$, $d = 9$, $\tau = 1$ | $2d(d + 1 + 2\tau) = 216$ | $2d^2(1 + 6\tau) = 1134$ |
| loss per tick $\delta$ | $0.005$ | $0.02$ |
| boosted fusion failure | $1/8$ on every edge | $1/4$ on type A, $0$ on type B |
| distinguishability | flip $(1 - p^2)/2$ on every edge | closed forms above, $XX$ only |
| witness | no $\tau$ hold, no renewal factor in $\Delta_\star$ | both |
| passive cap, $d = 9$ | 3935 ticks | 1141 ticks |

## Summary

| protocol | architecture | what crosses the gap | $\Delta_\star(0.05)$ at $\delta = 0.02$ |
|---|---|---|---|
| circuit | (i) | nothing | $0$ |
| electronic loop alone | (iii), $L = 0$ | outcomes only: correlated, separable | $0$ |
| delay line | (ii) | one photon, decaying as $\gamma^{\Delta/2}$ | certified $\approx 85$, capped $\approx 400$ |
| any passive loop, $L = 1134$ | (ii) | decaying light | $\leq 1141$ |
| six-ring FBQC, $d = 9$, $L = 1134$ | (iii) | a corrected logical Bell pair | $\geq 3000$ (horizon) |

Only both loops together leave the passive region: the photonic loop holds the
code and the electronic loop corrects it from heralds that passive optics cannot
read.
