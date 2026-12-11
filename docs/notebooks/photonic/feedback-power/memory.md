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
`91ea323`): its Proposition 4, proved in Sec. S5 of the Supplemental Material,
the protocols it compares and its Fig. 3. The protocols are ranked by how long
the entanglement of the light they release survives a gap in time:

1. **no optical memory**, a circuit (i) or an electronic loop alone: nothing
   survives a tick;
2. **a photonic loop** (ii): whatever the chip, entanglement decays as
   $\gamma^{\Delta/2}$, so it survives $O(\delta^{-1} \log L)$ ticks;
3. **both loops** (iii): an interleaved six-ring fusion-based quantum memory
   keeps a logical Bell pair for a time exponential in its code distance.

Every protocol is a `discopy.photonic` diagram. The decoder simulation of Fig. 3
replaces `figures/persistence.py` of the letter and reproduces its
`persistence.json` exactly.

```python {.marimo}
import math
from collections import deque

import matplotlib.pyplot as plt
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from scipy.stats import unitary_group

from discopy.photonic import modes
from discopy.photonic.channel import Diagram, bit, mode, qmode
from discopy.photonic.classical import (
    Bit, BitControlledGate, ClassicalBox, ClassicalFunction)
from discopy.photonic.qubits import Ket, Z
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
$\delta = 0.005$, single photons ($\lambda = 1$) and $\epsilon = 0.05$, for the
memory sizes of Sec. 4:

```python {.marimo}
EPS, DELTA = .05, .005


def passive_cap(gap, L, delta, lam=1.):
    """Proposition 4(ii): D_sep(gap) <= pi c_lambda L gamma^(gap / 2)."""
    return min(1., math.pi * math.sqrt(lam * (lam + 1)) * L * (1 - delta) ** (gap / 2))


def passive_persistence(L, delta, eps=EPS, lam=1.):
    """Proposition 4(ii): the longest gap a passive loop of L modes can bridge."""
    return 2 / -math.log(1 - delta) * math.log(
        math.pi * math.sqrt(lam * (lam + 1)) * L / eps)


assert round(passive_persistence(140, DELTA), 1) == 3762.0
assert round(passive_persistence(216, DELTA), 1) == 3935.1
assert round(passive_cap(10 ** 4, 216, DELTA), 8) == 1e-8
mo.md("\n".join(["| $L$ | passive cap on $\\Delta_\\star(0.05)$ | cap on $D_{\\mathrm{sep}}(10^4)$ |",
                 "|---|---|---|"]
                + [f"| {_L} | {passive_persistence(_L, DELTA):.1f} | "
                   f"{passive_cap(10 ** 4, _L, DELTA):.1e} |" for _L in (140, 216)]))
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

Against the gap, at $\delta = 0.005$: the delay line's certificate vanishes once
$\gamma^{(\Delta + 1)/2} < \sqrt 2 - 1$, after about 350 ticks, and the upper bound
of Proposition 4(ii) falls below $\epsilon = 0.05$ after about 1600. A
Haar-random chip with $L = 4$ memory modes and $M = 4$ sources forgets within tens
of ticks: its block $U_{LL}$ contracts on its own, so the uniform bound
$\pi c_\lambda L \gamma^{\Delta/2}$, which holds for every chip, is far from tight
for it.

```python {.marimo}
_gaps = np.arange(0, 3001, 25)
_gamma = 1 - DELTA
_witness = np.maximum(0, (1 + _gamma ** ((_gaps + 1) / 2)) ** 2 / 4 - .5)
_delay_bound = np.minimum(1, 2 * math.sqrt(2) * np.arcsin(_gamma ** (_gaps / 2)))
_haar = Interferometer(unitary_group.rvs(8, random_state=4), loop=4, inputs=(1, ) * 4,
                       transmissivity=_gamma).block
_haar_bound = [min(1, 2 * math.sqrt(2) * np.arcsin(np.minimum(1, np.linalg.svd(
    np.linalg.matrix_power(_haar, int(_g)), compute_uv=False))).sum()) for _g in _gaps]
_uniform = [passive_cap(_g, 4, DELTA) for _g in _gaps]
assert all(_w <= _b for _w, _b in zip(_witness, _delay_bound))
assert 340 < _gaps[_witness > 0].max() < 360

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

## 4. Both loops: interleaved six-ring fusion-based memory

With both loops, the device of Sec. S5.1 keeps a logical Bell pair in a distance-$d$
surface code. At every tick $d$ resource-state modules emit a row of $d$ dual-rail
six-ring states; each fuses with its neighbour in the same row (wait $0$), in the
previous row (wait $1$) and in the previous layer (wait $d$), each photon also
waiting $\tau$ ticks for its herald. Storing the future-facing qubits of a row takes

$$L(d, \tau) = 2d\,[(1 + \tau) + (d + \tau)] = 2d(d + 1 + 2\tau)$$

memory modes, 140 for $d = 7$ and 216 for $d = 9$ at $\tau = 1$. A renewal cycle of
$T_{\mathrm{run}} = 2\Delta$ ticks releases the reference half of a logical Bell pair
at a start marker, carries the logical half through $R = 2\Delta/d$ layers of
fusions while the controller records erasures and parities, decodes them by
Union-Find, applies the Pauli frame and releases the second half with an end
marker.

```python {.marimo}
def memory_modes(d, tau=1):
    """Optical memory modes of interleaved six-ring FBQC with d modules per tick."""
    return 2 * d * (d + 1 + 2 * tau)


assert (memory_modes(7), memory_modes(9)) == (140, 216)
```

### One fusion edge

An edge of the fusion network is two dual-rail photons held in the loop, one for
$w_a$ ticks and the other for $w_b$, then a type-II fusion: along $x$, $y$ and $z$
the waits are $(\tau, \tau)$, $(1 + \tau, \tau)$ and $(d + \tau, \tau)$, so
$w = w_a + w_b \in \{2\tau, 1 + 2\tau, d + 2\tau\}$.

```python {.marimo}
def fusion_edge(waits, gamma):
    """Two dual-rail qubits held waits[0] and waits[1] ticks, then fused."""
    held = Diagram.id().tensor(*[modes.PhotonLoss(gamma ** w)
                                 for w in (waits[0], waits[0], waits[1], waits[1])])
    return held >> modes.FusionTypeII()


fusion_edge((2, 1), .995).draw(figsize=(7, 5))
```

Loss in a dual-rail memory is an erasure: it never flips the qubit, it removes the
photon, and the detectors of the fusion see one photon instead of two. The edge is
erased when a photon is lost, with probability $1 - (1 - \delta)^w$, or when the
fusion fails. `FusionTypeII` of `discopy.photonic` is the unboosted fusion, $q = 1/2$;
the letter's boosted fusion, $q = 3/4$, needs ancilla photons not built here, and
enters as $p_{\mathrm{fail}} = (1 - q)/2 = 1/8$ per primal or dual outcome:

$$p_{\mathrm{er}}(w) = 1 - (1 - p_{\mathrm{fail}})(1 - \delta)^w.$$

Partly distinguishable photons do not erase: they flip the parity of a fusion that
succeeds, unheralded. With internal states of overlap $p$ on the two qubits of a
Bell pair, the fusion of `discopy.photonic` reports the wrong parity with
probability $(1 - p^2)/2$, the rate the decoder simulation uses.

```python {.marimo}
_rows = []
for _waits, _gamma in (((1, 1), .9), ((2, 1), .9), ((8, 1), .99)):
    _pair = (Ket("+") @ Ket("+") >> modes.DualRail(2)
             >> Diagram.id().tensor(*[modes.PhotonLoss(_gamma ** w) for w in
                                      (_waits[0], _waits[0], _waits[1], _waits[1])])
             >> count(4))
    _kept = sum(v for k, v in _pair.eval().prob_dist().items() if sum(k) == 2)
    assert np.isclose(_kept, _gamma ** sum(_waits))
    _rows.append(f"| {_waits} | {_gamma} | {_kept:.6f} | {_gamma ** sum(_waits):.6f} |")
for _p in (1., .9, .7):
    _a, _b = [1, 0], [_p, math.sqrt(1 - _p ** 2)]
    _bell = (Z(0, 2) @ modes.Scalar(.5 ** .5)
             >> modes.DualRail(1, internal_states=[_a]) @ modes.DualRail(1, internal_states=[_b]))
    _law = {tuple(int(x) for x in k): v for k, v in
            (_bell >> modes.FusionTypeII()).inflate(2).eval().prob_dist().items()}
    assert np.isclose(_law.get((1, 1), 0), (1 - _p ** 2) / 2)
    _rows.append(f"| flip at $p = {_p}$ | | {_law.get((1, 1), 0):.6f} | {(1 - _p ** 2) / 2:.6f} |")
mo.md("\n".join(["| waits | $\\gamma$ | from the diagram | formula |", "|---|---|---|---|"]
                + _rows))
```

### The renewal witness

A cut falls between the start and end markers of one cycle, with both inside the
windows, with probability $q_{\mathrm{str}}(\Delta) = \Delta/(2\Delta + 1)$: the start
must lie in the last $\Delta$ ticks before the cut, out of a cycle of mean length
$2\Delta + 1$ (a geometric idle wait of mean one tick). Matching the two markers
at lag $T_{\mathrm{run}}$ gives a POVM element of separable ceiling $1/2$, and the
union bound over the primal and dual logical errors gives a released Bell fidelity
$F \geq 1 - 2 p_{\log}(R)$, so Proposition 4(iii) certifies

$$D_{\mathrm{sep}}(\Delta) \geq \frac{\Delta}{2\Delta + 1}
\max\left(0, \tfrac12 - 2 p_{\log}(R)\right).$$

### The decoder

$p_{\log}(R)$ is sampled on the primal cubic syndrome graph, $(d - 1) \times d
\times R$ bulk checks with rough boundaries along $x$. Without distinguishability
every error is erased, and the logical fails with probability one half exactly when
the erased edges join the two rough boundaries. With it, the half-edge Union-Find
decoder grows clusters around odd syndromes, peels a correction from their
spanning forests, and fails when correction and error differ across the
boundaries. Both use the random draws of `figures/persistence.py` in the same
order, so they reproduce its numbers exactly.

```python {.marimo}
SEED, Q, HORIZON, R_BLOCK = 20261210, .75, 10000, 50


def syndrome_graph(d, R):
    """The primal syndrome graph: per (z, y) the edge from the left boundary,
    the x edges and the edge to the right boundary, then the y and z edges."""
    nx, ny, nz = d - 1, d, R
    bulk = nx * ny * nz
    ids = np.arange(bulk).reshape(nz, ny, nx)
    rows_u = np.concatenate([np.full((nz, ny, 1), bulk), ids], axis=2)
    rows_v = np.concatenate([ids, np.full((nz, ny, 1), bulk + 1)], axis=2)
    u = np.concatenate([rows_u.ravel(), ids[:, :-1].ravel(), ids[:-1].ravel()])
    v = np.concatenate([rows_v.ravel(), ids[:, 1:].ravel(), ids[1:].ravel()])
    kind = np.concatenate([np.zeros(rows_u.size), np.ones(ids[:, :-1].size),
                           np.full(ids[:-1].size, 2)]).astype(np.int8)
    boundary = np.zeros(len(u), bool)
    boundary[:rows_u.size] = (rows_u == bulk).ravel()
    return dict(d=d, bulk=bulk, u=u, v=v, kind=kind, boundary=boundary)


def logical_error(graph, delta, p, tau, samples, rng, q=Q):
    """The primal logical error rate over the layers of `graph`."""
    d, bulk, u, v = graph["d"], graph["bulk"], graph["u"], graph["v"]
    waits = np.array([2 * tau, 1 + 2 * tau, d + 2 * tau])
    p_erasure = (1 - (1 - (1 - q) / 2) * (1 - delta) ** waits)[graph["kind"]]
    flip = (1 - p * p) / 2
    fails = 0.
    if flip == 0:
        for _ in range(samples):
            erased = rng.random(len(u)) < p_erasure
            cluster = coo_matrix((np.ones(erased.sum()), (u[erased], v[erased])),
                                 shape=(bulk + 2, bulk + 2))
            label = connected_components(cluster, directed=False)[1]
            fails += .5 * (label[bulk] == label[bulk + 1])
        return fails / samples
    incident = [[] for _ in range(bulk + 2)]
    for e, (a, b) in enumerate(zip(u.tolist(), v.tolist())):
        incident[a].append(e)
        incident[b].append(e)
    for _ in range(samples):
        erased = rng.random(len(u)) < p_erasure
        draw = rng.random(len(u))
        error = np.where(erased, draw < .5, draw < flip)
        fails += union_find(graph, incident, erased, error)
    return fails / samples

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


def d_sep(gap, p_log):
    """The certified lower bound on D_sep(gap) of the renewal witness."""
    return gap / (2 * gap + 1) * max(0., .5 - 2 * p_log)


def persistence(d, p_block, eps=EPS, horizon=HORIZON, R=R_BLOCK):
    """Delta_star(eps) as the letter computes it, from the logical error rate
    over R layers, extrapolated to R_star layers as
    1 - 2 p_log = (1 - 2 p_block)^(R_star / R). It solves
    1 - 2 p_log = 1/2 + 2 eps, the threshold of the witness when the renewal
    factor gap / (2 gap + 1) is replaced by its limit 1/2."""
    if p_block >= .499:
        return 0
    if p_block <= 0:
        return horizon
    R_star = R * math.log(.5 + 2 * eps) / math.log(1 - 2 * p_block)
    return min(horizon, max(0, int(round(.5 * R_star * d))))


def exact_persistence(d, p_block, eps=EPS, horizon=HORIZON, R=R_BLOCK):
    """The largest gap at which the witness itself, with its renewal factor,
    certifies D_sep >= eps under the same extrapolation of p_log."""
    if p_block >= .499:
        return 0
    gaps = np.arange(1, horizon + 1)
    fidelity_margin = (1 - 2 * p_block) ** (2 * gaps / d / R) - .5
    certified = gaps[gaps / (2 * gaps + 1) * fidelity_margin >= eps]
    return int(certified.max()) if certified.size else 0
```

The letter's `persistence` drops the renewal factor: at the gap it returns, the
witness certifies $2\epsilon\Delta/(2\Delta + 1)$, just below $\epsilon$.
`exact_persistence` solves the threshold with the factor. The figure below keeps
the letter's values; the cell after it compares the two.

### Fig. 3: gap, loss and distinguishability

Panel (a) samples $p_{\log}$ over $R = 2\Delta/d$ layers at each gap, 120 samples a
point; panels (b) and (c) sample it over blocks of 50 layers and extrapolate to the
gap at which the certificate falls to $\epsilon = 0.05$, against a horizon of $10^4$
ticks, with common random numbers along each curve. Every point equals the one in
the letter's `persistence.json` (seed 20261210).

```python {.marimo}
LETTER_A = {
    "d9_p1": [0.24548, 0.24149, 0.24575, 0.24577, 0.23329, 0.24163, 0.24164, 0.24998, 0.24582, 0.22082, 0.23332],
    "d7_p1": [0.24548, 0.23317, 0.21659, 0.20828, 0.17913, 0.17914, 0.14582, 0.13749, 0.06666, 0.0625, 0.03333],
    "d9_1mp_1e-3": [0.23031, 0.21187, 0.17709, 0.14467, 0.11489, 0.08718, 0.06174, 0.01632, 0, 0, 0],
    "above": [0.15811, 0.1374, 0.02499, 0, 0, 0, 0, 0, 0, 0, 0]}
LETTER_B = {
    "d9_p1": [10000] * 10 + [5689, 3226, 793, 255],
    "d7_p1": [10000] * 5 + [7107, 5915, 4425, 2509, 2058, 1445, 806, 369, 185],
    "d9_1mp_1e-3": [10000] * 3 + [5689, 5689, 5689, 2816, 5689, 3773, 1584, 1091, 659, 258, 129]}
LETTER_C = {
    "d9": [10000] * 8 + [3773, 1378, 515, 192, 67, 29, 0],
    "d7": [10000] * 5 + [8895, 4425, 2935, 1232, 480, 311, 109, 42, 25, 0]}

GAPS = [350, 700, 1400, 2100, 2800, 3500, 4200, 5600, 7000, 8400, 10000]
LOSSES = np.geomspace(2.5e-3, 2.5e-2, 14)
DISTINGUISHABILITY = np.geomspace(1e-4, 2e-2, 15)

_rng = np.random.default_rng(SEED)
block7, block9 = syndrome_graph(7, R_BLOCK), syndrome_graph(9, R_BLOCK)
_p9_block = logical_error(block9, DELTA, 1 - 1e-3, 1, 240, _rng)
panel_a = {key: [] for key in LETTER_A}
for _gap in GAPS:
    _R9, _R7 = max(10, round(2 * _gap / 9)), max(10, round(2 * _gap / 7))
    _g9, _g7 = syndrome_graph(9, _R9), syndrome_graph(7, _R7)
    panel_a["d9_p1"].append(d_sep(_gap, logical_error(_g9, DELTA, 1, 1, 120, _rng)))
    panel_a["d7_p1"].append(d_sep(_gap, logical_error(_g7, DELTA, 1, 1, 120, _rng)))
    panel_a["above"].append(d_sep(_gap, logical_error(_g7, .015, 1, 1, 120, _rng)))
    panel_a["d9_1mp_1e-3"].append(d_sep(_gap, .5 * (1 - max(0, 1 - 2 * _p9_block) ** (_R9 / R_BLOCK))))

panel_b = {key: [] for key in LETTER_B}
for _delta in LOSSES:
    panel_b["d9_p1"].append(persistence(9, logical_error(
        block9, _delta, 1, 1, 400, np.random.default_rng(SEED + 101))))
    panel_b["d7_p1"].append(persistence(7, logical_error(
        block7, _delta, 1, 1, 400, np.random.default_rng(SEED + 102))))
    panel_b["d9_1mp_1e-3"].append(persistence(9, logical_error(
        block9, _delta, 1 - 1e-3, 1, 200, np.random.default_rng(SEED + 103))))

panel_c = {key: [] for key in LETTER_C}
for _x in DISTINGUISHABILITY:
    panel_c["d9"].append(persistence(9, logical_error(
        block9, DELTA, 1 - _x, 1, 200, np.random.default_rng(SEED + 201))))
    panel_c["d7"].append(persistence(7, logical_error(
        block7, DELTA, 1 - _x, 1, 200, np.random.default_rng(SEED + 202))))

for _key, _values in panel_a.items():
    assert np.allclose(_values, LETTER_A[_key], atol=6e-6), _key
assert panel_b == LETTER_B and panel_c == LETTER_C
```

```python {.marimo}
_blue, _red, _amber, _gray, _green = "#2563eb", "#dc2626", "#d97706", "#6b7280", "#16a34a"
_L9, _L7 = memory_modes(9), memory_modes(7)
fig3, (_a, _b, _c) = plt.subplots(1, 3, figsize=(12, 3.6))

_x = np.linspace(0, HORIZON, 300)
_cap9 = np.array([passive_cap(_g, _L9, DELTA) for _g in _x])
_a.fill_between(_x / 1e3, 0, np.minimum(_cap9, .56), color=_blue, alpha=.11)
_a.fill_between(_x / 1e3, np.minimum(_cap9, .56), .56, color=_green, alpha=.08)
_a.plot(_x / 1e3, _cap9, color=_blue)
_a.plot(_x / 1e3, [passive_cap(_g, _L7, DELTA) for _g in _x], color=_blue, ls=":")
_gaps = np.array(GAPS) / 1e3
_a.plot(_gaps, panel_a["d9_p1"], "o-", color=_red, ms=3, label="$d = 9$, $p = 1$")
_a.plot(_gaps, panel_a["d7_p1"], "s-", color=_amber, ms=3, label="$d = 7$, $p = 1$")
_a.plot(_gaps, panel_a["d9_1mp_1e-3"], "^--", color=_red, ms=3, label="$d = 9$, $1 - p = 10^{-3}$")
_a.plot(_gaps, panel_a["above"], "-.", color=_gray, label="$d = 7$, $\\delta = 0.015$")
_a.set(xlim=(0, 10), ylim=(-.02, .56), xlabel="gap $\\Delta$ ($10^3$ ticks)",
       ylabel="$D_{\\mathrm{sep}}(\\Delta)$ bound")
_a.set_title("(a) gap ($\\delta = 0.005$, $\\tau = 1$)", loc="left", fontsize=9)

_capb9 = np.array([passive_persistence(_L9, _d) for _d in LOSSES]) / 1e3
_b.fill_between(LOSSES, 0, np.minimum(_capb9, 11.4), color=_blue, alpha=.11)
_b.fill_between(LOSSES, np.minimum(_capb9, 11.4), 11.4, color=_green, alpha=.08)
_b.plot(LOSSES, _capb9, color=_blue, label="(ii) passive bound, $L(9)$")
_b.plot(LOSSES, [passive_persistence(_L7, _d) / 1e3 for _d in LOSSES], color=_blue, ls=":",
        label="(ii) passive bound, $L(7)$")
_b.plot(LOSSES, np.array(panel_b["d9_p1"]) / 1e3, "o-", color=_red, ms=3)
_b.plot(LOSSES, np.array(panel_b["d7_p1"]) / 1e3, "s-", color=_amber, ms=3)
_b.plot(LOSSES, np.array(panel_b["d9_1mp_1e-3"]) / 1e3, "^--", color=_red, ms=3)
_b.set(xscale="log", ylim=(-.3, 11.4), xlabel="loss per tick $\\delta$",
       ylabel="$\\Delta_\\star(0.05)$ ($10^3$ ticks)")
_b.set_title("(b) loss ($\\tau = 1$)", loc="left", fontsize=9)

_capc9 = passive_persistence(_L9, DELTA) / 1e3
_c.axhspan(0, _capc9, color=_blue, alpha=.11)
_c.axhspan(_capc9, 11.4, color=_green, alpha=.08, label="(iii) advantage")
_c.axhline(_capc9, color=_blue)
_c.axhline(passive_persistence(_L7, DELTA) / 1e3, color=_blue, ls=":")
_c.plot(DISTINGUISHABILITY, np.array(panel_c["d9"]) / 1e3, "o-", color=_red, ms=3)
_c.plot(DISTINGUISHABILITY, np.array(panel_c["d7"]) / 1e3, "s-", color=_amber, ms=3)
_c.set(xscale="log", ylim=(-.3, 11.4), xlabel="distinguishability $1 - p$",
       ylabel="$\\Delta_\\star(0.05)$ ($10^3$ ticks)")
_c.set_title("(c) distinguishability ($\\delta = 0.005$, $\\tau = 1$)", loc="left", fontsize=9)
for _ax in (_b, _c):
    _ax.axhline(HORIZON / 1e3, color="#9ca3af", lw=.75, ls=":")
for _ax in (_a, _b, _c):
    _ax.legend(fontsize=7, frameon=False)
fig3.tight_layout()
fig3
```

The numbers the letter quotes from the figure, read from the runs above:

```python {.marimo}
_L9, _L7 = memory_modes(9), memory_modes(7)


def last_above(curve, caps, grid):
    """The largest grid value at which the curve is still above its cap."""
    return max(x for x, v, c in zip(grid, curve, caps) if v > c)


_cap9 = [passive_persistence(_L9, _d) for _d in LOSSES]
_cap7 = [passive_persistence(_L7, _d) for _d in LOSSES]
_quotes = {
    "D_sep(10^4), d = 9": (panel_a["d9_p1"][-1], .233),
    "D_sep(10^4), d = 7": (panel_a["d7_p1"][-1], .033),
    "loss up to which d = 9 beats its cap": (last_above(panel_b["d9_p1"], _cap9, LOSSES), 1.8e-2),
    "loss up to which d = 7 beats its cap": (last_above(panel_b["d7_p1"], _cap7, LOSSES), 1.5e-2),
    "loss up to which d = 9, 1 - p = 1e-3, beats its cap":
        (last_above(panel_b["d9_1mp_1e-3"], _cap9, LOSSES), 1.0e-2),
    "1 - p up to which d = 9 beats its cap": (last_above(
        panel_c["d9"], [passive_persistence(_L9, DELTA)] * 15, DISTINGUISHABILITY), 1.4e-3),
    "1 - p up to which d = 7 beats its cap": (last_above(
        panel_c["d7"], [passive_persistence(_L7, DELTA)] * 15, DISTINGUISHABILITY), 1.0e-3),
}
for _name, (_value, _letter) in _quotes.items():
    assert abs(_value - _letter) / _letter < .05, _name
mo.md("\n".join(["| quantity | here | letter |", "|---|---|---|"]
                + [f"| {_n} | {_v:.3g} | {_l:.3g} |" for _n, (_v, _l) in _quotes.items()]))
```

The exact threshold of the witness against the letter's limit, on every point of
panels (b) and (c) that neither puts at zero or at the horizon:

```python {.marimo}
_pairs = []
for _delta in LOSSES:
    for _d, _graph, _seed in ((9, block9, 101), (7, block7, 102)):
        _p = logical_error(_graph, _delta, 1, 1, 400, np.random.default_rng(SEED + _seed))
        _pairs.append((persistence(_d, _p), exact_persistence(_d, _p)))
for _x in DISTINGUISHABILITY:
    for _d, _graph, _seed in ((9, block9, 201), (7, block7, 202)):
        _p = logical_error(_graph, DELTA, 1 - _x, 1, 200, np.random.default_rng(SEED + _seed))
        _pairs.append((persistence(_d, _p), exact_persistence(_d, _p)))
_inside = [(a, b) for a, b in _pairs if 0 < a < HORIZON]
assert all(b <= a for a, b in _pairs)
_shift = max(a - b for a, b in _inside)
mo.md(f"On {len(_inside)} points the exact threshold is shorter by at most "
      f"{_shift} ticks, at most {max((a - b) / a for a, b in _inside):.1%}.")
```

### Latency

Latency is more loss: every fusion photon waits $\tau$ more ticks, so the waits of the
edges grow by $2\tau$, while the passive cap grows only through
$\log L(d, \tau)$. At $\delta = 0.005$ and $p = 1$, $d = 9$ stays above its cap for
$\tau \leq 5$ and drops below at $\tau = 6$; at $1 - p = 10^{-3}$ only up to
$\tau = 2$.

```python {.marimo}
TAUS = [1, 2, 3, 4, 5, 6, 8, 10]
latency = {"d9_p1": [], "d9_1mp_1e-3": []}
for _tau in TAUS:
    latency["d9_p1"].append(persistence(9, logical_error(
        block9, DELTA, 1, _tau, 400, np.random.default_rng(SEED + 301))))
    latency["d9_1mp_1e-3"].append(persistence(9, logical_error(
        block9, DELTA, 1 - 1e-3, _tau, 200, np.random.default_rng(SEED + 303))))
_caps = [passive_persistence(memory_modes(9, _tau), DELTA) for _tau in TAUS]
assert latency["d9_p1"] == [10000] * 5 + [3479, 597, 204]
assert latency["d9_1mp_1e-3"] == [5689, 10000, 3773, 2816, 1219, 986, 267, 122]
assert max(_t for _t, _v, _c in zip(TAUS, latency["d9_p1"], _caps) if _v > _c) == 5
assert max(_t for _t, _v, _c in zip(TAUS, latency["d9_1mp_1e-3"], _caps) if _v > _c) == 2
mo.md("\n".join(["| $\\tau$ | $L(9, \\tau)$ | passive cap | $p = 1$ | $1 - p = 10^{-3}$ |",
                 "|---|---|---|---|---|"]
                + [f"| {_t} | {memory_modes(9, _t)} | {_c:.0f} | {_a} | {_b} |"
                   for _t, _c, _a, _b in zip(TAUS, _caps, latency["d9_p1"], latency["d9_1mp_1e-3"])]))
```

## Findings beyond the letter

Two points of the letter's model do not survive a closer look at its own schedule
and fusions. The letter's numbers above are kept as it states them.

### Every photon of a ring waits in the memory

The erasure rates use waits $w \in \{2\tau, 1 + 2\tau, d + 2\tau\}$: every photon of
a six-ring waits $\tau$ for its herald, and the future-facing photons also wait for
their partner, $0$ ticks along $x$, $1$ along $y$ and $d$ along $z$. By Little's law,
with $d$ rings emitted per tick and two modes per dual-rail photon, the memory then
holds $2d$ times the sum of the waits of one ring's six photons,

$$L(d, \tau) = 2d\,[6\tau + 1 + d] = 2d(d + 1 + 6\tau),$$

not $2d(d + 1 + 2\tau)$, which counts the herald wait of the $y$ and $z$ photons only.
This is 288 modes instead of 216 at $d = 9$, $\tau = 1$, and it raises the passive cap
from 3935 to 4050 ticks. Every crossing quoted from Fig. 3 stays where it is on the
figure's grid.

```python {.marimo}
def memory_modes_all(d, tau=1):
    """Memory modes when every photon of a ring waits tau for its herald."""
    waits = [tau, tau, 1 + tau, tau, d + tau, tau]  # -x, +x, +y, -y, +z, -z
    return 2 * d * sum(waits)


assert all(memory_modes_all(d, t) == 2 * d * (d + 1 + 6 * t)
           for d in (5, 7, 9) for t in (1, 2, 5))
assert (memory_modes_all(9), memory_modes_all(7)) == (288, 196)
assert round(passive_persistence(288, DELTA)) == 4050


def last_above_cap(curve, grid, modes_of):
    return max(x for x, v, c in zip(grid, curve, map(modes_of, grid)) if v > c)


_crossings = {
    "loss, d = 9": (panel_b["d9_p1"], LOSSES, 9),
    "loss, d = 7": (panel_b["d7_p1"], LOSSES, 7),
    "loss, d = 9, 1 - p = 1e-3": (panel_b["d9_1mp_1e-3"], LOSSES, 9),
}
_rows = []
for _name, (_curve, _grid, _d) in _crossings.items():
    _letter = last_above_cap(_curve, _grid, lambda x: passive_persistence(memory_modes(_d), x))
    _all = last_above_cap(_curve, _grid, lambda x: passive_persistence(memory_modes_all(_d), x))
    assert _letter == _all
    _rows.append(f"| {_name} | {_letter:.3g} | {_all:.3g} |")
for _name, _curve, _d in (("1 - p, d = 9", panel_c["d9"], 9), ("1 - p, d = 7", panel_c["d7"], 7)):
    _letter = last_above_cap(_curve, DISTINGUISHABILITY, lambda x: passive_persistence(memory_modes(_d), DELTA))
    _all = last_above_cap(_curve, DISTINGUISHABILITY, lambda x: passive_persistence(memory_modes_all(_d), DELTA))
    assert _letter == _all
    _rows.append(f"| {_name} | {_letter:.3g} | {_all:.3g} |")
_tau9 = max(t for t, v in zip(TAUS, latency["d9_p1"]) if v > passive_persistence(memory_modes_all(9, t), DELTA))
assert _tau9 == 5
mo.md("\n".join([f"| crossing | with $L = 2d(d+1+2\\tau)$ | with $L = 2d(d+1+6\\tau)$ |",
                 "|---|---|---|"] + _rows + [f"| latency, d = 9 | 5 | {_tau9} |"]))
```

### Boosted fusion does not flip at $(1 - p^2)/2$

The decoder treats distinguishability as a parity flip of rate $(1 - p^2)/2$ per
fusion, the rate of the plain fusion of Sec. 4. The boosted fusion of the letter,
$q = 3/4$, is the plain Bell measurement followed by two four-port Hadamards, each
mixing two of its outputs with two modes of a dual-rail Bell-pair ancilla (Grice's
scheme). Below it is a `discopy.photonic` diagram, and its success probability is
checked by permanents.

```python {.marimo}
_H2 = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
_first, _second = np.eye(8, dtype=complex), np.eye(8, dtype=complex)
for _i, _j in ((0, 2), (1, 3)):
    _first[np.ix_([_i, _j], [_i, _j])] = _H2
for _group in ([2, 3, 6, 7], [0, 1, 4, 5]):
    _second[np.ix_(_group, _group)] = np.kron(_H2, _H2)
BOOSTED = _second @ _first  # rows: outputs, columns: inputs a0 a1 b0 b1 c0 c1 c2 c3
boosted_fusion = (qmode ** 4 @ modes.Create(1, 1, 0, 0)  # one ancilla branch
                  >> modes.Gate(BOOSTED.T, 8, 8, "boosted") >> count(8))
boosted_fusion.draw(figsize=(7, 4))
```

```python {.marimo}
from collections import defaultdict as _defaultdict
from discopy.photonic.core.path import occupation_numbers

PARITY = {"phi+": (1, 1), "phi-": (-1, 1), "psi+": (1, -1), "psi-": (-1, -1)}  # (XX, ZZ)
_RAIL = {0: (1, 0), 1: (0, 1)}
_BELL = {"phi+": [(1, 0, 0), (1, 1, 1)], "phi-": [(1, 0, 0), (-1, 1, 1)],
         "psi+": [(1, 0, 1), (1, 1, 0)], "psi-": [(1, 0, 1), (-1, 1, 0)]}
_ANCILLA = [(1, (1, 1, 0, 0)), (1, (0, 0, 1, 1))]


def fusion_inputs(name):
    return [(a * b / 2, _RAIL[x] + _RAIL[y] + o) for a, x, y in _BELL[name] for b, o in _ANCILLA]


def propagate(terms, internal):
    """Law of the pattern of photons per spatial mode after the boosted network,
    for a superposition of input occupations, each input mode carrying the
    internal state of its photon."""
    amplitudes = _defaultdict(complex)
    for amplitude, occupation in terms:
        poly = {(): amplitude}
        for m, n in enumerate(occupation):
            for _ in range(n):
                new = _defaultdict(complex)
                for key, a in poly.items():
                    for o in range(8):
                        for i, e in enumerate(internal[m]):
                            if BOOSTED[o, m] * e != 0:
                                new[tuple(sorted(key + ((o, i), )))] += a * BOOSTED[o, m] * e
                poly = new
        for key, a in poly.items():
            amplitudes[key] += a
    law = _defaultdict(float)
    for key, a in amplitudes.items():
        weight = abs(a) ** 2 * np.prod([math.factorial(key.count(k)) for k in set(key)])
        law[tuple(sum(o == m for o, _ in key) for m in range(8))] += weight
    return law


def pattern_law(name, internal):
    return propagate(fusion_inputs(name), internal)


_ideal = {k: pattern_law(k, [[1]] * 8) for k in PARITY}
DECODE = {}
for _o in set().union(*_ideal.values()):
    _has = [k for k in PARITY if _ideal[k].get(_o, 0) > 1e-12]
    DECODE[_o] = _has[0] if len(_has) == 1 else None
BOOST_SUCCESS = sum(_ideal[k][o] for k in PARITY for o in _ideal[k] if DECODE[o]) / 4
assert np.isclose(BOOST_SUCCESS, .75)

_branch = (modes.Create(1, 0, 0, 1, 1, 1, 0, 0)
           >> modes.Gate(BOOSTED.T, 8, 8, "boosted")).to_path().eval(0).array[0]
_by_permanents = {o: abs(a) ** 2 for o, a in zip(occupation_numbers(4, 8), _branch)
                  if abs(a) ** 2 > 1e-12}
_by_propagation = propagate([(1, (1, 0, 0, 1, 1, 1, 0, 0))], [[1]] * 8)
assert all(np.isclose(_by_permanents.get(o, 0), w) for o, w in _by_propagation.items())


def boosted_flips(internal):
    """Rates of a wrong XX, a wrong ZZ and a pattern ideal fusion never gives."""
    xx = zz = new = 0.
    for name, (sx, sz) in PARITY.items():
        for o, w in pattern_law(name, internal).items():
            if o not in DECODE:
                new += w / 4
            elif DECODE[o]:
                xx += w / 4 * (PARITY[DECODE[o]][0] != sx)
                zz += w / 4 * (PARITY[DECODE[o]][1] != sz)
    return xx, zz, new


def partly(x, i, n=5):
    """An internal state of overlap x with the shared one, its own otherwise."""
    v = np.zeros(n)
    v[0], v[i] = np.sqrt(x), np.sqrt(1 - x)
    return list(v)


_p = 1 - 1e-3
_e0, _ep = [1, 0], [_p, math.sqrt(1 - _p ** 2)]
_qubits_only = boosted_flips([_e0, _e0, _ep, _ep] + [_e0] * 4)
_a, _b, _c, _d = (partly(_p, i) for i in range(1, 5))
_every = boosted_flips([_a, _a, _b, _b, _c, _d, _c, _d])
assert np.isclose(_qubits_only[0], 0, atol=1e-15)
assert np.isclose(_qubits_only[1], 5 / 8 * (1 - _p ** 2) / 2)
mo.md("\n".join([
    "| model at $1 - p = 10^{-3}$ | wrong XX | wrong ZZ | new patterns |", "|---|---|---|---|",
    f"| plain fusion, $(1 - p^2)/2$ | {(1 - _p ** 2) / 2:.3e} | {(1 - _p ** 2) / 2:.3e} | 0 |",
    "| boosted, qubit photons of overlap $p$, ancilla like the first | "
    + " | ".join(f"{v:.3e}" for v in _qubits_only) + " |",
    "| boosted, every photon of overlap $p$ with a shared state | "
    + " | ".join(f"{v:.3e}" for v in _every) + " |"]))
```

So the boosted fusion does not flip at the decoder's rate $(1 - p^2)/2$: when only
the two fused photons differ it flips one parity at $5/8$ of that rate and never
the other, and when the ancilla photons differ too the two parities flip at
different rates. In this circuit and these two models no pattern appears that the
ideal fusion never gives. The rates depend on the boosting circuit and on how its
ancilla photons differ, which the letter does not fix, so panel (c) above keeps its
rate.

## Summary

| protocol | architecture | what crosses the gap | $\Delta_\star(0.05)$ at $\delta = 0.005$ |
|---|---|---|---|
| circuit | (i) | nothing | $0$ |
| electronic loop alone | (iii), $L = 0$ | outcomes only: correlated, separable | $0$ |
| delay line | (ii) | one photon, decaying as $\gamma^{\Delta/2}$ | certified $\approx 350$, capped $\approx 1600$ |
| any passive loop, $L = 216$ | (ii) | decaying light | $\leq 3935$ |
| six-ring FBQC, $d = 9$, $L = 216$ | (iii) | a corrected logical Bell pair | $\geq 10^4$ (horizon) |

Only both loops together leave the passive region: the photonic loop holds the
code and the electronic loop corrects it from heralds that passive optics cannot
read.
