---
title: The two-loop lattice percolation model
marimo-version: 0.24.0
---

```python {.marimo}
import marimo as mo
```

# The two-loop lattice percolation model

The letter *Quantifying the power of feedback in photonic quantum computing*
([rel-int/PhotonicFeedback](https://github.com/rel-int/PhotonicFeedback/tree/91ea323),
`main` at `91ea323`) ships `lattice_percolation/model.py`: a chip with a
photonic loop and classical feedforward (architecture (iii)) that lays out a
2D cluster state on a helical cylinder, one heralded star per tick, fused to
its neighbours by type-II fusions. This notebook builds that protocol in
`discopy.photonic`, as a tick closed by `feedback`, checks the rules the model
samples by exact evaluation of the optics, and samples the heralded graph.

**No claim of the letter rests on the model.** Neither `main.tex`, `SM.tex`
nor any script at `91ea323` or at `0bceadb`, the version the sibling notebooks
follow, uses it: `figures/persistence.py` imported it
until `d767f5e`, and `f99a4d0` replaced it with interleaved six-ring fusion,
which the sibling [memory notebook](memory.html) builds. What is left to check
is the model itself: its fusion and loss rules, which its docstring says are
"checked exactly in `fock.py`", a file the repository does not contain, and
its count of memory modes. Both hold. The fusion error model the letter takes
from the same family, a flip with probability $(1-p^2)/2$ per fusion, holds
exactly for plain type-II fusion but not for boosted fusion (Section 1).

```python {.marimo}
import itertools
from functools import reduce
from math import sqrt

import matplotlib.pyplot as plt
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

from discopy.photonic import Channel, mode, qmode, qubit
from discopy.photonic.channel import Diagram
from discopy.photonic.core.path import occupation_numbers
from discopy.photonic.modes import (
    Create, DualRail, HadamardBS, NumberResolvingMeasurement, Select)
from discopy.photonic.qubits import H, Bra, Scalar, Z
```

## 1. Type-II fusion and its error model

A type-II fusion measures $XX$ and $ZZ$ on two dual-rail qubits by beam
splitters and photon counting. Two beam splitters between the rails of the
two qubits succeed with probability $1/2$; on failure only $ZZ$ is known.
Boosting with a Bell pair $|\Phi^+\rangle$ on four more modes raises success to
$q = 3/4$. We found the boosting network by searching small layouts of
balanced beam splitters: a four-mode Hadamard on the ancilla, then a beam
splitter between each output of the first stage and one ancilla mode.

```python {.marimo}
def beam_splitters(m, pairs):
    """Balanced beam splitters on the given pairs of m modes."""
    order = [i for pair in pairs for i in pair]
    order += [i for i in range(m) if i not in order]
    return (Diagram.permutation(order, qmode ** m)
            >> HadamardBS() ** len(pairs) @ qmode ** (m - 2 * len(pairs))
            >> Diagram.permutation([order.index(i) for i in range(m)], qmode ** m))


unboosted = beam_splitters(4, [(0, 2), (1, 3)])
boosted = (beam_splitters(8, [(0, 2), (1, 3)])
           >> beam_splitters(8, [(4, 5), (6, 7)])
           >> beam_splitters(8, [(4, 6), (5, 7)])
           >> beam_splitters(8, [(k, 4 + k) for k in range(4)]))
bell_pair = Z(0, 2) @ Scalar(sqrt(.5)) >> DualRail(2)
fusion_optics = Channel(
    "boosted fusion", (qmode ** 4 @ bell_pair >> boosted).get_kraus())
fusion = fusion_optics >> NumberResolvingMeasurement(8)
fusion.draw(figsize=(4, 4))
```

The ancilla drawn as a ZX diagram is $|\Phi^+\rangle = (|1010\rangle + |0101\rangle)/\sqrt2$
in the Fock basis, which is the input the permanents below use.

```python {.marimo}
_ancilla = {occ: complex(np.asarray((bell_pair >> Select(*occ)).get_kraus()
                                    .to_tensor().eval().array).ravel()[0])
            for occ in [(1, 0, 1, 0), (0, 1, 0, 1), (1, 0, 0, 1), (2, 0, 0, 0)]}
assert np.allclose(list(_ancilla.values()), [sqrt(.5), sqrt(.5), 0, 0])

BELL = {name: [(bits, c / sqrt(2)) for bits, c in terms] for name, terms in {
    "Phi+": [((0, 0), 1), ((1, 1), 1)], "Phi-": [((0, 0), 1), ((1, 1), -1)],
    "Psi+": [((0, 1), 1), ((1, 0), 1)], "Psi-": [((0, 1), 1), ((1, 0), -1)]}.items()}
PARITY = {"Phi+": (1, 1), "Phi-": (-1, 1), "Psi+": (1, -1), "Psi-": (-1, -1)}  # XX, ZZ
NO_ANCILLA, PHI_PLUS = [((), 1)], BELL["Phi+"]


def fusion_statistics(network, ancilla, p=1.0):
    """
    Fuse each Bell state with each photon indistinguishable with probability
    p, otherwise in its own internal state, and read the parities each
    detection pattern determines at p = 1. Returns the success probability, the
    probability that only ZZ is known, the rate of flipped XX (ZZ) outcomes
    among those it reports, and the probability of a pattern impossible at p = 1.
    """
    m = len(network.dom)
    n = 2 + len(ancilla[0][0])
    weights = (n + 1) ** np.arange(m)
    cache = {}

    def amplitudes(occ):
        if occ not in cache:
            cache[occ] = (Create(*occ) >> network).to_path().eval().array.ravel()
        return cache[occ]

    def law(state, together):
        """The law of the patterns, keyed by occupation, given who interferes."""
        colours = [together] * bool(together) + [
            (i,) for i in range(n) if i not in together]
        joint = 0
        for bits, c in BELL[state]:
            for ancilla_bits, ca in ancilla:
                photons = bits + ancilla_bits
                factors = []
                for colour in colours:
                    occ = [0] * m
                    for i in colour:
                        occ[2 * i + photons[i]] += 1
                    factors.append(amplitudes(tuple(occ)))
                joint = joint + c * ca * reduce(np.multiply.outer, factors)
        keys = reduce(np.add.outer, [
            np.array(occupation_numbers(len(c), m)) @ weights for c in colours])
        return np.bincount(keys.ravel(), weights=abs(joint.ravel()) ** 2,
                           minlength=(n + 1) ** m)

    ideal = {s: law(s, tuple(range(n))) for s in BELL}
    stats = dict(success=0.0, zz_only=0.0, xx=0.0, xx_flip=0.0, zz=0.0,
                 zz_flip=0.0, detected=0.0)
    for k in range(n + 1):
        for together in itertools.combinations(range(n), k):
            w = p ** k * (1 - p) ** (n - k)
            if w == 0:
                continue
            for s in BELL:
                pattern_law = law(s, together)
                for key in np.flatnonzero(pattern_law > 1e-15):
                    here = [r for r in BELL if ideal[r][key] > 1e-12]
                    pr = w * pattern_law[key] / 4
                    if not here:
                        stats["detected"] += pr
                        continue
                    xx, zz = ({PARITY[r][i] for r in here} for i in (0, 1))
                    if p == 1:
                        stats["success"] += pr * (len(here) == 1)
                        stats["zz_only"] += pr * (len(zz) == 1 < len(xx))
                    if len(xx) == 1:
                        stats["xx"] += pr
                        stats["xx_flip"] += pr * (xx != {PARITY[s][0]})
                    if len(zz) == 1:
                        stats["zz"] += pr
                        stats["zz_flip"] += pr * (zz != {PARITY[s][1]})
    stats["xx_flip"] /= stats["xx"]
    stats["zz_flip"] /= stats["zz"]
    return stats


fusion_ideal = {name: fusion_statistics(net, anc) for name, net, anc in [
    ("unboosted", unboosted, NO_ANCILLA), ("boosted", boosted, PHI_PLUS)]}
assert np.isclose(fusion_ideal["unboosted"]["success"], 1 / 2)
assert np.isclose(fusion_ideal["boosted"]["success"], 3 / 4)
assert np.isclose(fusion_ideal["boosted"]["zz_only"], 1 / 4)
mo.md("| fusion | both parities | only $ZZ$ |\n|---|---|---|\n" + "\n".join(
    f"| {name} | {s['success']:.6f} | {s['zz_only']:.6f} |"
    for name, s in fusion_ideal.items()))
```

The lattice model fuses with $q = 1/2$ and one retry, or $q = 3/4$ and none.
The letter's error model for partly distinguishable photons, each
indistinguishable from the others with probability $p$, flips the parity a
fusion reports with probability $\varepsilon_{\rm fus} = (1-p^2)/2$. The exact
law of the detection patterns, with every photon that is not
indistinguishable in its own internal state, agrees for plain fusion. Boosted
fusion interferes the two ancilla photons too: it flips the $XX$ outcome about
$5/3$ as often, never flips $ZZ$, and adds patterns that no ideal fusion
produces, which the controller can treat as erasures.

```python {.marimo}
fusion_noisy = {(name, eps): fusion_statistics(net, anc, 1 - eps)
                for name, net, anc in [("unboosted", unboosted, NO_ANCILLA),
                                       ("boosted", boosted, PHI_PLUS)]
                for eps in (1e-2, 1e-3)}
for (_name, _eps), _s in fusion_noisy.items():
    assert _s["zz_flip"] < 1e-12
    if _name == "unboosted":
        assert np.isclose(_s["xx_flip"], (1 - (1 - _eps) ** 2) / 2)
mo.md("| fusion | $1-p$ | $XX$ flipped | $ZZ$ flipped | impossible pattern "
      "| $(1-p^2)/2$ |\n|---|---|---|---|---|---|\n" + "\n".join(
          f"| {name} | {eps:g} | {s['xx_flip']:.3e} | {s['zz_flip']:.1e} "
          f"| {s['detected']:.3e} | {(1 - (1 - eps) ** 2) / 2:.3e} |"
          for (name, eps), s in fusion_noisy.items()))
```

## 2. Stars, and the rules of the model

Site $t$ of the lattice is a star: a centre joined to arms, $k+1$ for each of
its bonds, as a graph state. As a ZX diagram it is one Z spider with a
Hadamard on each arm. The model turns the optics into four rules on the
heralded graph:

1. a photon lost in storage, or not detected, dephases its star's centre, which
   deletes the site;
2. in a fusion that loses one photon, the surviving partner measures its own
   arm, and its star loses only that arm;
3. a failed fusion measures both arms, and both stars keep the rest;
4. a successful fusion joins the two centres.

We check them on the smallest case: a star of three qubits (centre $c$, the
fused arm $a$, a spare arm $e$) and a star of two (centre $c'$, the fused arm
$b$), with the photons of $a$ and $b$ sent into the type-II fusion of Section 1.
For each detection pattern we read the state left on $c, e, c'$ and the purity
of each one-qubit marginal: $1/2$ on all three is an entangled state of the
GHZ class, where $c$ and $c'$ are joined, and a pure marginal is a qubit left
out.

```python {.marimo}
def star(arms):
    """A star graph state: a centre and its arms, unnormalised."""
    return Z(0, arms + 1) >> qubit @ H() ** arms


def amplitude(diagram):
    return complex(np.asarray(diagram.get_kraus().to_tensor().eval().array).ravel()[0])


FUSED_FIRST = [2, 3, 8, 9, 0, 1, 4, 5, 6, 7]  # rails of a, b, then c, e, c'


def after_fusion(prepared, photons):
    """The state left on c, e, c' by each pattern of the fusion of a and b."""
    states = {}
    for pattern in occupation_numbers(photons, 4):
        v = np.array([amplitude(prepared >> unboosted @ qmode ** 6 >> Select(
            *pattern, *[r for q in bits for r in (1 - q, q)]))
            for bits in itertools.product((0, 1), repeat=3)])
        if np.linalg.norm(v) > 1e-9:
            states[tuple(pattern)] = v
    return states


def marginal(v, k):
    t = np.moveaxis(v.reshape(2, 2, 2), k, 0).reshape(2, 4)
    return t @ t.conj().T / np.vdot(v, v).real


def purities(v):
    return [np.trace(marginal(v, k) @ marginal(v, k)).real for k in range(3)]


stars = (star(2) @ star(1) >> DualRail(3) @ DualRail(2)
         >> Diagram.permutation(FUSED_FIRST, qmode ** 10))
fused = after_fusion(stars, 2)
success = {p: v for p, v in fused.items() if np.allclose(purities(v), 1 / 2)}
failure = {p: v for p, v in fused.items() if np.allclose(purities(v), [1 / 2, 1 / 2, 1])}
assert len(success) + len(failure) == len(fused)
assert np.isclose(sum(np.vdot(v, v).real for v in success.values()) / 4, 1 / 2)
stars.draw(figsize=(7, 4), wire_labels=False)
```

```python {.marimo}
lost_b = {z: after_fusion(
    star(2) @ (star(1) >> qubit @ Bra(z)) >> DualRail(3) @ DualRail(1) @ Create(0, 0)
    >> Diagram.permutation(FUSED_FIRST, qmode ** 10), 1) for z in (0, 1)}
# rule 2: given the pattern, the partner star (c, e) stays pure and entangled
assert all(np.allclose(purities(v)[:2], 1 / 2)
           for states in lost_b.values() for v in states.values())
# rule 1: averaged over the value b carried, its centre c' is maximally mixed
_centre = sum(marginal(lost_b[z][pattern], 2) for z in (0, 1)
              for pattern in lost_b[z]) / 8
assert np.allclose(_centre, np.eye(2) / 2)
# rule 1 in storage: tracing an arm out of a star dephases its centre
_v = np.asarray(star(2).get_kraus().to_tensor().eval().array).reshape(2, 2, 2)
_rho = np.einsum("cae,dah->cedh", _v, _v.conj()).reshape(4, 4) / 4
assert np.allclose(_rho[:2, 2:], 0)
mo.md(f"""
| case | patterns | probability | purity of $c$, $e$, $c'$ |
|---|---|---|---|
| fusion succeeds | {len(success)} | {sum(np.vdot(v, v).real for v in success.values()) / 4:.3f} | {', '.join(f'{x:.2f}' for x in purities(next(iter(success.values()))))} |
| fusion fails | {len(failure)} | {sum(np.vdot(v, v).real for v in failure.values()) / 4:.3f} | {', '.join(f'{x:.2f}' for x in purities(next(iter(failure.values()))))} |
| photon of $b$ lost | {len(lost_b[0])} | 1 | {', '.join(f'{x:.2f}' for x in purities(next(iter(lost_b[0].values()))))} given $b$; $c'$ mixed on average |
""")
```

The rules hold. A success joins $c$ and $c'$; a failure leaves $c'$ out and
the star of $c$ with its spare arm; a lost photon leaves the partner's star
whole and mixes the lost photon's centre. In this basis the failure and the
lone partner measure the arm in $Z$ where the model says $Y$: both remove a
leaf of a graph state up to a local Clifford, so the heralded graph is the
same. The model's alternative `partner_rule="X"` deletes the partner site
too, which this check shows is more conservative than needed.

## 3. The device as a feedback diagram

One site per tick, at row $t \div N$ and column $t \bmod N$ of a helical
cylinder of circumference $N$: on the square lattice site $t$ is fused to
sites $t-1$ and $t-N$. We draw the protocol without retries ($k = 0$): a star
of five photons per tick, a centre and one arm per bond. The chip holds each
fresh star for the herald latency $\tau$, then fuses its backward arms with the
forward arms stored one and $N$ ticks earlier, stores its own forward arms,
and keeps its centre until the herald of its last fusion, $N+\tau$ ticks
later, when it releases it. With retries, each attempt waits for the previous
herald, which is where the controller acts; the diagram leaves them out.

```python {.marimo}
def wires(outputs):
    return tuple(outputs) if isinstance(outputs, (tuple, list)) else (outputs,)


star_box = Channel("star", (star(4) >> DualRail(5)).get_kraus())
fusion_box = (Channel("type-II fusion", unboosted.get_kraus())
              >> NumberResolvingMeasurement(4))


def lattice_device(N, tau=1):
    """The square-lattice protocol without retries, one star per tick."""
    held = 5 * tau + 1 + N + (N + tau)
    memory = qmode ** (2 * held)

    @Diagram.from_callable(dom=memory, cod=qmode ** 2 @ mode ** 8 @ memory)
    def tick(*m):
        photons = [m[2 * i:2 * i + 2] for i in range(held)]
        buffer, line_1 = photons[:5 * tau], photons[5 * tau:5 * tau + 1]
        line_N, centres = photons[5 * tau + 1:5 * tau + 1 + N], photons[5 * tau + 1 + N:]
        fresh = wires(star_box())
        fresh = [fresh[2 * i:2 * i + 2] for i in range(5)]
        centre, forward_1, back_1, forward_N, back_N = buffer[-5:]
        records = (*wires(fusion_box(*line_1[0], *back_1)),
                   *wires(fusion_box(*line_N[-1], *back_N)))
        buffer = fresh + buffer[:-5]
        line_N = [forward_N] + line_N[:-1]
        released, centres = centres[-1], [centre] + centres[:-1]
        stored = buffer + [forward_1] + line_N + centres
        return (*released, *records, *[w for ph in stored for w in ph])

    return tick.feedback(mem=memory, state=Create(*[0] * (2 * held)))


def memory_modes(N, k=1, tau=1, G=1):
    """The memory modes of `lattice_percolation.model.memory_modes`, square lattice."""
    n = 1 + 4 * (k + 1)
    after = sum((k + 1) * (ell + (k + 1) * tau - tau) + (k + 1) * ((k + 1) * tau - tau)
                for ell in (1, N)) + N + (k + 2) * tau - tau
    return 2 * (G * n * tau + after)


memory_rows = []
for _N, _tau in [(3, 1), (4, 2), (12, 1), (24, 1), (24, 3)]:
    _device = lattice_device(_N, _tau)
    assert _device.cod == qmode ** 2 @ mode ** 8
    assert len(_device.mem) == memory_modes(_N, k=0, tau=_tau)
    memory_rows.append(f"| {_N} | {_tau} | {len(_device.mem)} | {memory_modes(_N, 0, _tau)} |")
lattice_device(3).draw(figsize=(14, 14), wire_labels=False, fontsize=8)
```

```python {.marimo}
mo.md("The memory of the diagram is the count of `memory_modes` for $k = 0$:"
      "\n\n| $N$ | $\\tau$ | modes in the diagram | `memory_modes` |\n|---|---|---|---|\n"
      + "\n".join(memory_rows))
```

## 4. The heralded graph

`sample` draws the heralded graph exactly in the model, a correlated
site-bond percolation: a site is filled with the herald probability of its
star, and is alive if no photon of it is lost; a bond succeeds at the first of
its $k+1$ attempts that heralds success. Every wait is counted from the
creation of the site and includes the herald latency $\tau$. We restate it
unchanged from `lattice_percolation/model.py`, for the square lattice.

```python {.marimo}
def sample(N, T, q=0.5, k=1, delta=0.0, tau=1, fill=1.0, eta_d=1.0, rng=None,
           margin_rows=2):
    """One heralded graph on T rows: (alive, edges), as in model.py."""
    rng = np.random.default_rng(rng)
    gamma = 1.0 - delta
    n = N * (T + 2 * margin_rows)
    filled = rng.random(n) < fill
    dead = ~filled
    centre_hold = np.where(filled, tau, 0).astype(float)
    us, vs = [], []
    for ell in (1, N):
        v = np.arange(ell, n)
        u = v - ell
        m = np.zeros(v.size, dtype=np.int64)
        active = filled[u] & filled[v]
        success = np.zeros(v.size, dtype=bool)
        lost_u = np.zeros(v.size, dtype=bool)
        lost_v = np.zeros(v.size, dtype=bool)
        for j in range(k + 1):
            su = rng.random(v.size) < gamma ** (ell + tau + j * tau) * eta_d
            sv = rng.random(v.size) < gamma ** (tau + j * tau) * eta_d
            lost_u |= active & ~su
            lost_v |= active & ~sv
            m[active] = j + 1
            ok = active & su & sv & (rng.random(v.size) < q)
            success |= ok
            active = active & su & sv & ~ok
        spares = k + 1 - m
        lost_u |= filled[u] & (rng.random(v.size) >= (gamma ** (ell + tau + m * tau) * eta_d) ** spares)
        lost_v |= filled[v] & (rng.random(v.size) >= (gamma ** (tau + m * tau) * eta_d) ** spares)
        dead[u[lost_u]] = True
        dead[v[lost_v]] = True
        np.maximum.at(centre_hold, u, np.where(filled[u], ell + tau + m * tau, 0))
        np.maximum.at(centre_hold, v, np.where(filled[v], tau + m * tau, 0))
        us.append(u[success])
        vs.append(v[success])
    dead |= filled & ~(rng.random(n) < gamma ** centre_hold * eta_d)
    alive = ~dead
    u, v = np.concatenate(us), np.concatenate(vs)
    lo, hi = margin_rows * N, (margin_rows + T) * N
    keep = alive[u] & alive[v] & (u >= lo) & (v < hi)
    return alive[lo:hi], np.stack([u[keep] - lo, v[keep] - lo], axis=1)


def site_bond(N, T, p_site, p_bond, rng):
    """Uncorrelated site-bond percolation on the same lattice."""
    alive = rng.random(N * T) < p_site
    edges = [np.stack([v - ell, v], 1)[alive[v - ell] & alive[v]
                                       & (rng.random(v.size) < p_bond)]
             for ell in (1, N) for v in [np.arange(ell, N * T)]]
    return alive, np.concatenate(edges)


def spans(alive, edges, N, T):
    """Whether alive sites joined by edges connect the first row to the last."""
    n = N * T
    top = [(n, i) for i in range(N) if alive[i]]
    bottom = [(n + 1, i) for i in range(n - N, n) if alive[i]]
    pairs = np.concatenate([edges.reshape(-1, 2), np.array(top + bottom, int).reshape(-1, 2)])
    graph = coo_matrix((np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(n + 2, n + 2))
    labels = connected_components(graph, directed=False)[1]
    return labels[n] == labels[n + 1]
```

At $\delta = 0$ and full fill every site is alive and a bond succeeds with
probability $1-(1-q)^{k+1} = 3/4$ for both protocols, above the bond
percolation threshold $1/2$ of the square lattice. Loss deletes sites, and
the cluster stops spanning the cylinder near $\delta N \approx 0.08$ for plain
fusion and $0.12$ for boosted fusion, at $N = 24$ and $\tau = 1$. Each heralded graph is compared with uncorrelated site-bond
percolation with the same site and bond densities: the correlations of the
model, sites deleted by the losses of their bonds, change the threshold
little.

```python {.marimo}
N_CYLINDER, T_ROWS, SAMPLES = 24, 48, 40
protocols = {"plain fusion, $q=1/2$, $k=1$": dict(q=0.5, k=1),
             "boosted fusion, $q=3/4$, $k=0$": dict(q=0.75, k=0)}
deltas = np.geomspace(5e-4, 2e-2, 12)
percolation = {}
_rng = np.random.default_rng(20261210)
for _name, _params in protocols.items():
    _table = []
    for _delta in deltas:
        _model = _uncorrelated = 0
        _alive_mean = _bond_mean = 0.0
        for _ in range(SAMPLES):
            _alive, _edges = sample(N_CYLINDER, T_ROWS, delta=_delta, rng=_rng, **_params)
            _possible = sum(np.sum(_alive[ell:] & _alive[:-ell]) for ell in (1, N_CYLINDER))
            _p_site, _p_bond = _alive.mean(), len(_edges) / max(_possible, 1)
            _model += spans(_alive, _edges, N_CYLINDER, T_ROWS)
            _uncorrelated += spans(*site_bond(N_CYLINDER, T_ROWS, _p_site, _p_bond, _rng),
                                   N_CYLINDER, T_ROWS)
            _alive_mean += _p_site / SAMPLES
            _bond_mean += _p_bond / SAMPLES
        _table.append((_delta, _alive_mean, _bond_mean, _model / SAMPLES, _uncorrelated / SAMPLES))
    percolation[_name] = np.array(_table)

_figure, _ax = plt.subplots(figsize=(5.5, 3.2), constrained_layout=True)
for (_name, _rows), _colour in zip(percolation.items(), ["#dc2626", "#2563eb"]):
    _ax.plot(_rows[:, 0] * N_CYLINDER, _rows[:, 3], color=_colour, marker="o", ms=3,
             label=f"{_name}, model")
    _ax.plot(_rows[:, 0] * N_CYLINDER, _rows[:, 4], color=_colour, ls="--",
             label=f"{_name}, uncorrelated")
_ax.set(xscale="log", xlabel=r"loss per tick times circumference, $\delta N$",
        ylabel="spanning probability",
        title=f"square cylinder, $N={N_CYLINDER}$, {T_ROWS} rows, $\\tau=1$")
_ax.legend(fontsize=7, frameon=False)
_figure
```

```python {.marimo}
mo.md("\n\n".join(
    f"**{name}**\n\n| $\\delta$ | alive sites | bonds between alive sites "
    "| spanning, model | spanning, uncorrelated |\n|---|---|---|---|---|\n"
    + "\n".join(f"| {d:.2e} | {a:.3f} | {b:.3f} | {m:.2f} | {u:.2f} |"
                for d, a, b, m, u in rows)
    for name, rows in percolation.items()))
```

## 5. What this leaves for the letter

The model is internally consistent: its rules are those of the optics, and
its memory count is that of the device. Three caveats carry over to any
version that uses it again.

- The model takes a filled site to be an exact star. The version that used it
  (`d767f5e`) built each star from three-photon GHZ pieces. A six-photon
  circuit that heralds a GHZ piece with probability $1/32$ fires with
  probability $7/128$ and leaves the GHZ state on only $4/7$ of its heralds,
  so `fill` must count only clean heralds, or the stars need a generator whose
  heralds leave the state.
- Its distinguishability model, $(1-p^2)/2$ per fusion, is exact for plain
  fusion and underestimates the $XX$ flips of boosted fusion by a factor of
  about $5/3$ (Section 1).
- The retries need the controller to wait for each herald; the diagram above
  covers $k = 0$, and `memory_modes` charges the retries
  as the model's docstring describes.
