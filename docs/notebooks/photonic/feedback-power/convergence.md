---
title: Convergence
marimo-version: 0.24.0
---

```python {.marimo}
import marimo as mo
```

# The power of feedback: convergence and complexity

This page reproduces the convergence and complexity results of the letter
*Quantifying the power of feedback in photonic quantum computing* (A. Le
Douarec and G. de Felice, 2026) and of Sections S1 to S3 of its Supplemental
Material, with every device built as a `discopy.photonic` diagram. A chip is
a unitary on $L$ memory modes and $M$ external modes. Sources inject $N$
photons per tick, and detectors count the external outputs. The letter
compares three architectures, and the Supplemental Material keeps a fourth
case:

- (i) a circuit, $L=0$ and a fixed chip: boson sampling;
- (ii) a photonic loop: $L$ memory outputs return to the chip at the next
  tick, each with transmission $\gamma = 1-\delta$;
- (iii) classical feedforward on top of the loop: a controller, a finite
  automaton, sets the chip from earlier outcomes after a latency $\tau$;
- and, in the Supplemental Material only, a controller without memory,
  $L = 0$, written (c) there.

The Supplemental Material writes the four cases (a), (b), (d) and (c), and
this page uses its letters: (a) is (i), (b) is (ii), (d) is (iii).

In a diagram the photonic loop is a `qmode` fed back by `feedback`, and the
controller is a classical wire fed back the same way: a `bit` or `mode`
holding its state. The first section checks Proposition 1 (convergence),
with the constants of the End Matter and the counterexamples of Sec. S2.7,
and redraws its figure. The second checks Proposition 2 (complexity): the
burn-in, the unrolling, the Haar bound of Eq. (3), and the device of item
(iii) that runs an adaptive circuit in its stationary output, with the noise
bound and the erasure lemma behind interleaving. Propositions 3 and 4
(classical simulation, entanglement persistence) are on the sibling pages.

```python {.marimo}
import warnings

import matplotlib.pyplot as plt
import numpy as np

from discopy import tensor
from discopy.symmetric import Equation
from discopy.photonic import modes
from discopy.photonic.channel import Diagram, Discard, bit, mode, qmode
from discopy.photonic.classical import (
    BitControlledGate, ClassicalFunction, CopyBit, CopyN, Digit)
from discopy.photonic.core import diagram

warnings.filterwarnings("ignore", message="Trial error")  # cotengra probes for optional tree-builders
```

## Conventions

The letter writes a chip $U$ with outputs as rows, inputs as columns and the
memory modes first. `modes.Gate` takes its matrix from inputs to outputs, and
a loop feeds back its *last* wires, so `chip` transposes $U$ and moves the
memory modes last. `haar` draws the letter's Haar-random chips, from the same
generator and seed.

```python {.marimo}
def haar(n, rng):
    z = (rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / np.abs(np.diag(r)))


def chip(U, name="U", L=1):
    """The chip U of the letter as a gate, its memory modes moved last."""
    U = np.asarray(U, dtype=complex)
    order = list(range(L, len(U))) + list(range(L))
    return modes.Gate(U[np.ix_(order, order)].T, len(U), len(U), name)


def gate(matrix, name):
    """A gate from its matrix, outputs as rows and inputs as columns."""
    matrix = np.asarray(matrix, dtype=complex)
    return modes.Gate(matrix.T, len(matrix), len(matrix), name)
```

Proposition 1 bounds $D_t$, the distance between the outputs read after $t$
ticks from two initial states. The figure of the letter plots the largest
trace distance between the joint states of controller and memory reached from
a few initial Fock states, which bounds $D_t$ for those starts. `transfer`
reads that joint state's one-tick map off the diagram: `one_step` opens the
loop, discarding the outputs leaves the map on the memory, and `to_tensor`
evaluates it with every optical memory wire cut at `cutoff` dimensions. The
cut keeps up to `cutoff - 1` photons in the memory, as in the letter.

```python {.marimo}
def transfer(loop, cutoff):
    """The one-tick map of the memory of `loop`, as a matrix on its density
    matrices, and the dimensions of their wires."""
    step = loop.one_step()
    memory = step.cod[len(loop.cod):]
    channel = (step >> Discard(loop.cod) @ Diagram.id(memory)).double()
    dims = [cutoff if ob.inside[0].name == "mode" else 2 for ob in memory.double()]
    truncated = channel.to_tensor(dims)
    projected = truncated >> tensor.Diagram.tensor(*(
        diagram.EmbeddingTensor(wire.inside[0], dim)
        for wire, dim in zip(truncated.cod, dims)))
    size = int(np.prod(dims))
    return projected.eval().array.reshape(size, size).T, dims


def readout(loop, cutoff):
    """The law of the outputs of one tick, as a matrix on the density
    matrices of the memory of `loop`."""
    step = loop.one_step()
    memory = step.cod[len(loop.cod):]
    dims = [cutoff if ob.inside[0].name == "mode" else 2 for ob in memory.double()]
    array = (step >> Diagram.id(loop.cod) @ Discard(memory)).double().to_tensor(dims).eval().array
    return array.reshape(int(np.prod(dims)), -1).T


def start(dims, photons=(), register=None):
    """A Fock memory, one photon number per memory mode, with a definite
    register, as a vector."""
    photons = (photons, ) if isinstance(photons, int) else photons
    state = np.zeros(dims)
    state[tuple(n for k in photons for n in (k, k))
          + ((register, ) if register is not None else ())] = 1
    return state.reshape(-1)


def output_distance(R, P, starts, ticks):
    """The largest total variation between the outputs of the tick after
    `ticks`, read from `starts`."""
    states = [np.linalg.matrix_power(P, ticks) @ s for s in starts]
    return max(.5 * np.abs(R @ (a - b)).sum() for a in states for b in states)


def distance(P, dims, starts, ticks):
    """The largest half trace distance between the states reached from
    `starts`, at each tick: one block per register value."""
    quantum = dims[:2] if len(dims) > 1 else [1, 1]

    def blocks(vector):
        array = vector.reshape(*quantum, -1)
        return [(array[..., x] + array[..., x].conj().T) / 2 for x in range(array.shape[2])]

    def norm(vector):
        return sum(np.abs(np.linalg.eigvalsh(b)).sum() for b in blocks(vector))

    states, out = list(starts), []
    for t in range(ticks + 1):
        out.append(max(.5 * norm(a - b) for a in states for b in states))
        if t < ticks:
            states = [P @ state for state in states]
    leak = max(1 - sum(np.trace(b).real for b in blocks(s)) for s in states)
    return np.array(out), leak


TICKS = 24
```

The curves of the letter, at a few ticks, as recorded in its
`figures/figures.json`:

```python {.marimo}
LETTER_TICKS = (1, 2, 4, 8, 16, 24)
LETTER = {
    "(b) Haar chip": [0.35561, 0.0793664, 0.00345228, 6.30655e-06, 2.10123e-11, 9.3947e-17],
    "(b) bound": [1.0, 1.0, 0.418735, 0.0178846, 3.26453e-05, 5.95886e-08],
    "(c) eta = 0.9": [0.9, 0.81, 0.6561, 0.430467, 0.185302, 0.0797664],
    "(c) eta = 1": [1.0, 1.0, 1.0, 1.0, 1.0, 1.0],
    "(d) Haar chip": [0.709535, 0.357859, 0.0663075, 0.00201114, 1.78755e-06, 1.59192e-09],
    "(d) hold on null": [1.0, 1.0, 1.0, 1.0, 1.0, 1.0],
}
```

## 1. Convergence

### (a), architecture (i): a fixed chip without memory

Every tick starts from fresh sources and an empty memory, so the first tick
is already stationary and $D_t = 0$. Here is the chip of the letter's
figure with one photon on its two external inputs and no memory: one tick
of boson sampling.

```python {.marimo}
U = haar(3, np.random.default_rng(7))
boson = modes.Create(1, 0, 0) >> chip(U, L=0) >> modes.NumberResolvingMeasurement(3)
boson.draw(figsize=(4, 2.5))
```

### (b), architecture (ii): a photonic loop

One memory mode and two external modes, one photon per tick, loss
$\delta = 0.1$ in the loop. The two outputs are counted, the third returns
to the chip.

```python {.marimo}
def photonic_loop(U, delta):
    step = (modes.Create(1, 0) @ qmode >> chip(U)
            >> modes.NumberResolvingMeasurement(2) @ modes.PhotonLoss(1 - delta))
    return step.feedback(mem=qmode, state=modes.Create(0))


loop_b = photonic_loop(U, .1)
loop_b.draw(figsize=(5, 3))
```

Item (ii), Eq. (1), bounds the distance by
$D_t \le 4c_\lambda\sum_r\arcsin\sigma_r(A^t)$, with
$c_\lambda=\sqrt{\lambda(\lambda+1)}$ and $A=\sqrt\gamma\,U_{LL}$ the block
of the chip from memory to memory. Starts with at most two photons have
$\lambda = 2$. The block is read off the diagram: `dilate` is the isometry of
one tick with the loss as an environment mode, and its path matrix holds $A$.

```python {.marimo}
isometry = np.asarray(loop_b.arg.dilate().to_path().array, dtype=complex)
A = isometry[:1, 2:3]
print(f"sigma(A) = {abs(A[0, 0]):.6f}, sqrt(gamma) |U_LL| = {np.sqrt(.9) * abs(U[0, 0]):.6f}")

P_b, dims_b = transfer(loop_b, 7)
curve_b, _ = distance(P_b, dims_b, [start(dims_b, k) for k in range(3)], TICKS)
_t = np.arange(TICKS + 1)
bound_b = np.minimum(1., 4 * np.sqrt(6) * np.arcsin(
    np.linalg.svd(A, compute_uv=False)[0] ** _t))
print(f"bound holds at every tick: {bool(np.all(curve_b <= bound_b + 1e-12))}")
```

Eq. (2) is quadratic in the angles: Fock starts commute with the photon
number, the photons are indistinguishable, and a Fock state of at most
$\bar q$ photons per mode has two-photon bound $\nu = 2\bar q^2$ (the lemma on bounds in the device, Sec. S1),
so starts of at most two photons have $\nu = 8$. Then
$D_t \le 2\kappa\sum_r\arcsin^2\sigma_r(A^t)$ with $\kappa$ of Eq. (7) of the End Matter. The
constant is larger, so the quadratic bound wins only once $\sigma(A^t)$ is
small, from the third tick here.

```python {.marimo}
_lam, _nu = 2, 8
kappa = (2 * _lam * (_lam + 1) + _nu + _lam + np.sqrt(_nu + _lam)
         + np.sqrt(_nu * (_nu + 4 * _lam + 2)))
quadratic_b = np.minimum(1., 2 * kappa * np.arcsin(abs(A[0, 0]) ** np.arange(TICKS + 1)) ** 2)
print(f"kappa = {kappa:.2f}; quadratic bound holds at every tick:"
      f" {bool(np.all(curve_b <= quadratic_b + 1e-12))};"
      f" first tick where it beats Eq. (1): {int(np.argmax(quadratic_b < bound_b))}")
```

The memory forgets if and only if $R(A) < 1$, and the outputs converge even
when it does not (the leakage proposition of Sec. S2.4 and its corollary). In this chip of two
memory modes without loss, the first memory mode is never touched, so
$R(A) = 1$. That is also the third counterexample of Sec. S2.7: the memory
has many stationary states, the vacuum and one photon in the untouched mode
among them, yet the counts read from four Fock starts converge.

```python {.marimo}
_W = np.eye(4, dtype=complex)
_W[1:, 1:] = haar(3, np.random.default_rng(2))
isolated = (modes.Create(1, 0) @ qmode ** 2 >> chip(_W, "U", L=2)
            >> modes.NumberResolvingMeasurement(2) @ qmode ** 2
            ).feedback(mem=qmode ** 2, state=modes.Create(0, 0))
_block = np.asarray(isolated.arg.dilate().to_path().array, dtype=complex)[:2, 2:4]
_P, _dims = transfer(isolated, 6)
_R = readout(isolated, 6)
_starts = [start(_dims, occupation) for occupation in ((0, 0), (1, 0), (0, 1), (1, 1))]
print(f"moduli of the eigenvalues of A: {np.round(np.sort(abs(np.linalg.eigvals(_block)))[::-1], 4)}")
print(f"fixed space of the memory: dimension {int(np.sum(np.isclose(np.linalg.eigvals(_P), 1, atol=1e-9)))}")
print("output distance after t ticks: " + ", ".join(
    f"t={_t}: {output_distance(_R, _P, _starts, _t):.1e}" for _t in (0, 2, 5, 10, 20)))
```

### (c): a controller without memory

The rule $q_t = 1 - d_{t-1}$ injects a photon when none was detected at the
previous tick. The register is one `bit`: a `BitControlledGate` sends the
photon to the detector or to an unread mode, a `PhotonLoss` of $\eta$ stands
for the detector efficiency, and the click is copied to the output and back
into the register.

```python {.marimo}
SWAP = gate(np.eye(2)[[1, 0]], "swap")
ONE = gate(np.eye(2), "1")


def click(counts):
    return [int(n > 0) for n in counts]


def electronic_loop(eta):
    @Diagram.from_callable(dom=bit, cod=bit @ bit)
    def step(last):
        photon, unread = modes.Create(1, 0)()
        photon, unread = BitControlledGate(SWAP, ONE)(last, photon, unread)
        Discard(qmode)(unread)
        count = (modes.PhotonLoss(eta) >> modes.NumberResolvingMeasurement(1))(photon)
        return tuple(CopyBit()(ClassicalFunction(click, mode, bit)(count)))
    return step.feedback(mem=bit)


electronic_loop(.9).draw(figsize=(6, 4))
```

The theorem of Sec. S2.5: if $n_0$ empty outcomes reset the controller to one state and
$\eta < 1$, then $D_t \le [1-(1-\eta)^{Ns}]^{\lfloor t/s\rfloor}$ with
$s = n_0 + \tau - 1$. Here $N = n_0 = \tau = 1$, so $s = 1$ and the bound is
$\eta^t$, which the rule attains. At $\eta = 1$ the rule alternates forever,
with period $2\tau = 2$: this is the first counterexample of Sec. S2.7, which
keeps every hypothesis but $\eta < 1$.

```python {.marimo}
curve_c = {}
for _eta in (.9, 1.):
    _P, _dims = transfer(electronic_loop(_eta), 2)
    curve_c[_eta], _ = distance(_P, _dims, [start(_dims, register=x) for x in (0, 1)], TICKS)
    _peripheral = np.linalg.eigvals(_P)
    print(f"eta = {_eta}: largest gap to eta^t {np.abs(curve_c[_eta] - _eta ** np.arange(TICKS + 1)).max():.1e},"
          f" eigenvalues of modulus one {np.round(np.sort(_peripheral[np.isclose(abs(_peripheral), 1)].real), 6)}")
```

The second counterexample keeps every hypothesis but the reset: a clock
that routes the photon to the detector at even ticks and to an unread mode at
odd ticks, whatever was detected. It keeps the eigenvalue $-1$ at any
efficiency, and two starts of opposite phase stay at output distance
$\eta$.

```python {.marimo}
@Diagram.from_callable(dom=bit, cod=bit @ bit)
def clock_step(phase):
    phase, setting = CopyBit()(phase)
    photon, unread = modes.Create(1, 0)()
    photon, unread = BitControlledGate(SWAP, ONE)(setting, photon, unread)
    Discard(qmode)(unread)
    count = (modes.PhotonLoss(.9) >> modes.NumberResolvingMeasurement(1))(photon)
    return ClassicalFunction(click, mode, bit)(count), ClassicalFunction(
        lambda x: [1 - x[0]], bit, bit)(phase)


_clock = clock_step.feedback(mem=bit)
_P, _dims = transfer(_clock, 2)
_R = readout(_clock, 2)
print(f"clock: eigenvalues {np.round(np.sort(np.linalg.eigvals(_P).real), 6)}, output distance"
      f" after {TICKS} ticks {output_distance(_R, _P, [start(_dims, register=x) for x in (0, 1)], TICKS):.4f}")
```

### (d), architecture (iii): both loops

The letter's chip for (d) has two Haar-random settings $U_0, U_1$ and a
controller that applies $U_x$, with $x$ whether the last tick clicked. The
memory of the loop is now `qmode @ bit`: one optical mode and the register.

```python {.marimo}
def both_loops(U0, U1, delta, eta, read=(0, 1)):
    @Diagram.from_callable(dom=qmode @ bit, cod=bit @ qmode @ bit)
    def step(memory, last):
        first, second = modes.Create(1, 0)()
        first, second, memory = BitControlledGate(chip(U1, "U1"), chip(U0, "U0"))(
            last, first, second, memory)
        counts = []
        for i, wire in enumerate((first, second)):
            if i in read:
                counts.append((modes.PhotonLoss(eta) >> modes.NumberResolvingMeasurement(1))(wire))
            else:
                Discard(qmode)(wire)
        symbol = ClassicalFunction(lambda n: [int(sum(n) > 0)], mode ** len(counts), bit)(*counts)
        symbol, last = CopyBit()(symbol)
        return symbol, modes.PhotonLoss(1 - delta)(memory), last
    return step.feedback(mem=qmode @ bit)


_rng = np.random.default_rng(7)
U0, U1 = haar(3, _rng), haar(3, _rng)
loop_d = both_loops(U0, U1, .1, .9)
loop_d.draw(figsize=(8, 5))
```

Item (d) needs a lossy loop: the rule that holds a stored photon after every
empty outcome never forgets it without loss. Its two settings are the
permutations $H$, which holds the memory and sends the fresh photon to an
unread mode, and $R$, which releases the memory to the read detector and
stores the fresh photon.

```python {.marimo}
HOLD = np.eye(3)[[0, 2, 1]]
RELEASE = np.eye(3)[[1, 0, 2]]
hold_on_null = {_delta: both_loops(HOLD, RELEASE, _delta, .9, read=(0, ))
                for _delta in (0., .1)}

P_d, dims_d = transfer(loop_d, 6)
curve_d, leak_d = distance(
    P_d, dims_d, [start(dims_d, k, x) for x in (0, 1) for k in range(3)], TICKS)
moduli_d = np.sort(abs(np.linalg.eigvals(P_d)))[::-1]
print(f"(d) Haar chip: |lambda_1| = {moduli_d[0]:.6f}, rho = |lambda_2| = {moduli_d[1]:.4f},"
      f" trace lost to the cutoff {leak_d:.1e}")

curve_h = {}
for _delta, _loop in hold_on_null.items():
    _P, _dims = transfer(_loop, 4)
    curve_h[_delta], _ = distance(
        _P, _dims, [start(_dims, k, x) for x in (0, 1) for k in range(2)], TICKS)
    _fixed = int(np.sum(np.isclose(np.linalg.eigvals(_P), 1, atol=1e-9)))
    print(f"hold on null, delta = {_delta}: fixed space of dimension {_fixed},"
          f" distance after {TICKS} ticks {curve_h[_delta][-1]:.2e}")
```

The theorem of Sec. S2.6 gives a unique stationary state and the rate
$D_t\le C\varrho^{\lfloor t/(s+1)\rfloor}$, with $\varrho$ of Eq. (8) of
the End Matter. For the Haar device, $N = 1$, $\delta = 0.1$, $\eta_s = 1$,
$\eta_d = 0.9$, and one empty outcome resets the controller at latency one,
so $s = 1$. The constant $\beta$ waits for about $n_\ast$ stored photons to
leave in one tick, so it is astronomically small: the guarantee holds but is
far from the actual rate, as the letter says.

```python {.marimo}
_N, _n0, _tau, _delta, _eta_s, _eta_d = 1, 1, 1, .1, 1., .9
_s = _n0 + _tau - 1
_gamma, _zeta = 1 - _delta, min(_delta, 1 - _eta_d)
n_star = 4 * _gamma * _N / (_delta * (1 - _gamma ** (_s + 1)))
log10_beta = (n_star + _N) * np.log10(_delta) + _N * _s * np.log10(1 - _eta_s * (1 - _zeta))
# 1 - rho = beta (1 - gamma^m) / (4 (1 - gamma^m + beta)), about beta / 4 for a tiny beta
print(f"n* = {n_star:.1f}, log10 beta = {log10_beta:.1f}, log10(1 - rho) = {log10_beta - np.log10(4):.1f};"
      f" actual rate per tick {moduli_d[1]:.4f}")
```

### The figure

```python {.marimo}
_t = np.arange(TICKS + 1)
_fig, _ax = plt.subplots(figsize=(5, 3.6), constrained_layout=True)
_ax.semilogy(_t, curve_b, color="#2563eb", label=r"(b) Haar chip, $\delta=0.1$")
_ax.semilogy(_t, bound_b, color="#2563eb", ls=(0, (1, 1.2)), lw=.9, label="(b) bound, Eq. (1)")
_ax.semilogy(_t, curve_c[.9], color="#d97706", label=r"(c) $q_t=1-d_{t-1}$, $\eta=0.9$")
_ax.semilogy(_t, curve_c[1.], color="#d97706", ls=(0, (4, 4)), label=r"(c) same rule, $\eta=1$")
_ax.semilogy(_t, curve_d, color="#dc2626", label=r"(d) Haar chip, $\delta=0.1$, $\eta=0.9$")
_ax.semilogy(_t, curve_h[0.], color="#dc2626", ls=(4, (4, 4)), label=r"(d) hold on null, $\delta=0$")
_ax.set_xlim(0, TICKS)
_ax.set_ylim(1e-5, 2.5)
_ax.set_xlabel("ticks $t$")
_ax.set_ylabel("distance between initial states")
_fig.legend(loc="outside lower center", ncol=2, frameon=False, fontsize=8)
_fig
```

Every curve agrees with the letter's: the gaps are the rounding of the
recorded values and the trace that the photon cutoff loses, about $10^{-11}$.

```python {.marimo}
_ours = {"(b) Haar chip": curve_b, "(b) bound": bound_b,
         "(c) eta = 0.9": curve_c[.9], "(c) eta = 1": curve_c[1.],
         "(d) Haar chip": curve_d, "(d) hold on null": curve_h[0.]}
_rows = []
for _name, _values in LETTER.items():
    _gap = max(abs(_ours[_name][t] - v) for t, v in zip(LETTER_TICKS, _values))
    _rows.append(f"| {_name} | " + " | ".join(f"{_ours[_name][t]:.3g}" for t in LETTER_TICKS)
                 + f" | {_gap:.0e} |")
mo.md("| curve | " + " | ".join(f"$t={t}$" for t in LETTER_TICKS)
      + " | largest gap to the letter |\n|---|" + "---|" * (len(LETTER_TICKS) + 1)
      + "\n" + "\n".join(_rows))
```

## 2. Complexity

### (a), and the burn-in

Every tick of (a) is an independent instance of $\mathsf{BS}_{\eta,p}$. For a
photonic loop, the lemma on the burn-in (Sec. S3.1) bounds the distance of
the outputs read after $k$ ticks from the vacuum to the stationary output by
$2\pi c_{\bar q}L\,\|A^k\|$. With loss it needs at most
$k_\varepsilon\le\lceil\frac2\delta\log\frac{2\pi c_{\bar q}L}{\varepsilon}\rceil$
ticks. Without loss but with $R(A)\le r<1$, it needs at most
$\max\{L,\,2a+2b\log(4b/e)\}$, with $\xi = 1/[2(1-r)]$,
$a = L-1+2\xi\log(2\pi c_{\bar q}L^2/\varepsilon)$ and $b = 2\xi(L-1)$.
Here the chip of (b) runs with and without its loss, and its stationary
output is the eigenvector of the transfer map at eigenvalue one.

```python {.marimo}
def stationary(P, cutoff):
    values, vectors = np.linalg.eig(P)
    vector = vectors[:, np.argmin(abs(values - 1))]
    return vector / vector.reshape(cutoff, cutoff).trace()


_c1 = np.sqrt(2)
_rows = []
for _delta in (.1, 0.):
    _loop = photonic_loop(U, _delta)
    _P, _dims = transfer(_loop, 7)
    _R = readout(_loop, 7)
    _limit = _R @ stationary(_P, 7)
    _state, _tv = start(_dims, 0), []
    for _k in range(60):
        _tv.append(.5 * np.abs(_R @ _state - _limit).sum())
        _state = _P @ _state
    _norm = np.sqrt(1 - _delta) * abs(U[0, 0])
    _lemma = 2 * np.pi * _c1 * _norm ** np.arange(60)
    for _eps in (1e-2, 1e-3, 1e-6):
        _true = next(k for k in range(60) if max(_tv[k:]) <= _eps)
        if _delta:
            _bound = int(np.ceil(2 / _delta * np.log(2 * np.pi * _c1 / _eps)))
        else:
            _a = 2 / (2 * (1 - _norm)) * np.log(2 * np.pi * _c1 / _eps)
            _bound = int(np.ceil(max(1, 2 * _a)))
        _rows.append(f"| {_delta} | {_eps:g} | {bool(np.all(np.array(_tv) <= _lemma + 1e-12))} "
                     f"| {_true} | {_bound} |")
mo.md("| $\\delta$ | $\\varepsilon$ | distance below the lemma at every $k$ | exact $k_\\varepsilon$ "
      "| bound of the lemma |\n|---|---|---|---|---|\n" + "\n".join(_rows))
```

The bounds hold and are loose: they are uniform in the chip, and this chip
forgets in a few ticks.

### (b) Unrolling, and the converse

Unrolled from the vacuum, $k + w$ ticks of a photonic loop are one passive
network on the external modes of every tick and one vacuum mode per loss
(the unrolling theorem of Sec. S3.2). `unroll` builds that network:

```python {.marimo}
Equation(loop_b, loop_b.unroll(2), symbol=r"$\mapsto$").draw(figsize=(11, 4))
```

Sampling it and keeping the outputs of the last tick gives exactly the
outputs read after $k$ ticks. `at_time(k)` is that unrolled network, with
the outputs of the earlier ticks discarded; it agrees with the transfer map
of the loop:

```python {.marimo}
_R = readout(loop_b, 7)
_side = round(np.sqrt(_R.shape[0]))
for _k in (1, 3):
    _law = _R @ np.linalg.matrix_power(P_b, _k) @ start(dims_b, 0)
    _unrolled = loop_b.at_time(_k).eval().prob_dist()
    _gap = max(abs(float(np.real(v)) - _law[int(o[0]) * _side + int(o[1])]) for o, v in _unrolled.items())
    print(f"k = {_k}: largest gap between the unrolled network and the loop {_gap:.1e}")
```

Conversely, boson sampling on $M$ modes is the stationary output of a chip
$U = V_L\oplus V$ whose loop is not used: the loop and the external modes
exchange no light, and every tick is a sample of $V$. Here $V$ is the chip
of (a) above, and `at_time(n)` is the output of tick $n + 1$.

```python {.marimo}
unused = (modes.Create(1, 0, 0) @ qmode >> chip(U, L=0) @ qmode
          >> modes.NumberResolvingMeasurement(3) @ qmode
          ).feedback(mem=qmode, state=modes.Create(0))
_once = boson.eval().prob_dist()
for _n in (0, 3):
    _later = unused.at_time(_n).eval().prob_dist()
    print(f"tick {_n + 1}: largest gap to one tick of (a) "
          f"{max(abs(_later.get(k, 0) - v) for k, v in _once.items()):.1e}")
```

Without loss the burn-in depends on $R(A)$, and Eq. (3) of the letter says a
Haar-random chip leaks with high probability:
$\Pr[R(U_{LL})^2>x]\le L\,e^{-(L+M)D(L/(L+M)\|x)}$ for $L/(L+M)<x<1$. The
table draws 20,000 Haar chips with $L = 4$ and $M = 12$.

```python {.marimo}
_L, _M = 4, 12
_rng = np.random.default_rng(0)
_radius = np.array([max(abs(np.linalg.eigvals(haar(_L + _M, _rng)[:_L, :_L]))) ** 2
                    for _ in range(20000)])
_ratio = _L / (_L + _M)
_rows = []
for _x in (.4, .5, .6, .7, .8):
    _D = _ratio * np.log(_ratio / _x) + (1 - _ratio) * np.log((1 - _ratio) / (1 - _x))
    _rows.append(f"| {_x} | {(_radius > _x).mean():.5f} | {_L * np.exp(-(_L + _M) * _D):.5f} |")
mo.md("| $x$ | fraction with $R(U_{LL})^2>x$ | Eq. (3) |\n|---|---|---|\n" + "\n".join(_rows))
```

With loss the burn-in is uniform in the chip,
$k_\varepsilon = O(\delta^{-1}\log(\bar qL/\varepsilon))$.
`unroll_certificate` computes a burn-in from the memory block of the
diagram, by the bound of A. Le Douarec that the forgetting theorem extends.
The worst chip for that bound keeps its memory, $|U_{LL}| = 1$, so only the
loss empties the loop: then $4K(\bar q)\arcsin^2\gamma^{k/2}\leq\varepsilon$
gives $\delta\,k_\varepsilon\to\ln[4K(\bar q)/\varepsilon]$, with
$K(1)\approx8.93$, independent of $\delta$. Every other chip needs fewer ticks,
like the Haar chip of (b):

```python {.marimo}
_bound = np.log(4 * 2 * (np.sqrt(12) + 1) / 1e-3)
_rows = []
for _delta in (.1, .03, .01, .003):
    _worst = (modes.Create(1) @ qmode >> gate(np.eye(2), "1") >> modes.NumberResolvingMeasurement(1)
              @ modes.PhotonLoss(1 - _delta)).feedback(mem=qmode, state=modes.Create(0))
    _depth = _worst.unroll_certificate(1e-3)
    _haar = photonic_loop(U, _delta).unroll_certificate(1e-3)
    _rows.append(f"| {_delta} | {_depth} | {_delta * _depth:.2f} | {_haar} |")
mo.md(f"$\\ln[4K(1)/\\varepsilon] = {_bound:.2f}$\n\n"
      "| $\\delta$ | depth, $U_{LL}=1$ | $\\delta\\times$ depth | depth, Haar chip of (b) |\n"
      "|---|---|---|---|\n" + "\n".join(_rows))
```

### (c) Only bits cross a tick

In case (c) the memory of the loop is the register alone. Given the
record of outcomes each tick is a fixed chip on fresh photons, an instance of
(a), and the released light is separable across ticks.

```python {.marimo}
print(f"(c) carries {electronic_loop(.9).mem} across a tick, (d) carries {loop_d.mem}")
```

### (d), architecture (iii): both loops run an adaptive circuit

Item (iii) says that both loops run any adaptive linear-optical circuit on
$W = L$ modes with $T$ layers in $1+(T-1)\tau$ ticks, at any latency $\tau$,
and repeat it in the stationary output of a controller that empty outcomes
reset. With ideal components this is exact (the scheduling lemma of
Sec. S3.4), and otherwise it is within total variation
$\delta\tau mT+n_{\rm ph}[(1-\eta_s)+(1-p)+(1-\eta_d)]$ (the noise
lemma). The circuit here has $W = 2$ modes and $T = 2$ layers. Layer 1 fills
both modes with a photon, applies the three-port Fourier chip $F_3$ with an
ancilla and counts the ancilla, outcome $o$. Layer 2 applies a beam splitter
of angle $\theta_o$ and counts both modes.

```python {.marimo}
F3 = gate(np.exp(2j * np.pi * np.outer(range(3), range(3)) / 3) / np.sqrt(3), "F3")


def splitter(theta, name):
    return gate([[np.cos(theta), -np.sin(theta)], [np.sin(theta), np.cos(theta)]], name)


SECOND = BitControlledGate(splitter(np.pi / 8, "B1"), splitter(np.pi / 3, "B0"))


def adaptive(eta_s=1., eta_d=1., delta=0., tau=1):
    """The circuit, its sources and detectors of efficiency `eta_s` and
    `eta_d`, its two modes held `tau` ticks of loss `delta` between layers."""
    @Diagram.from_callable(dom=Diagram.id().dom, cod=bit ** 3)
    def circuit():
        first, second, ancilla = modes.Create(1, 1, 0)()
        first, second = modes.PhotonLoss(eta_s)(first), modes.PhotonLoss(eta_s)(second)
        first, second, ancilla = F3(first, second, ancilla)
        outcome, control = CopyBit()(ClassicalFunction(click, mode, bit)(
            (modes.PhotonLoss(eta_d) >> modes.NumberResolvingMeasurement(1))(ancilla)))
        for _ in range(tau):
            first, second = modes.PhotonLoss(1 - delta)(first), modes.PhotonLoss(1 - delta)(second)
        first, second = SECOND(control, first, second)
        counts = [(modes.PhotonLoss(eta_d) >> modes.NumberResolvingMeasurement(1))(w)
                  for w in (first, second)]
        return (outcome, *ClassicalFunction(click, mode ** 2, bit ** 2)(*counts))
    return circuit


def law(diagram_):
    return {tuple(int(b) for b in k): float(np.real(v))
            for k, v in diagram_.eval().prob_dist().items() if abs(v) > 1e-12}


IDEAL = law(adaptive())
adaptive().draw(figsize=(8, 5))
```

The noise lemma, on this circuit with $m = n_{\rm ph} = 2$ photons and
$T = 2$ layers: each row puts the noise into the circuit itself and compares
the exact law of its outcomes with the ideal one.

```python {.marimo}
def total_variation_between(p, q):
    return .5 * sum(abs(p.get(k, 0) - q.get(k, 0)) for k in set(p) | set(q))


_rows = []
for _eta_s, _eta_d, _delta, _tau in ((1, 1, .01, 1), (1, 1, .01, 3), (.99, 1, 0, 1),
                                     (1, .98, 0, 1), (.99, .98, .005, 2)):
    _noisy = law(adaptive(_eta_s, _eta_d, _delta, _tau))
    _bound = _delta * _tau * 2 * 2 + 2 * ((1 - _eta_s) + (1 - _eta_d))
    _rows.append(f"| {_eta_s} | {_eta_d} | {_delta} | {_tau} "
                 f"| {total_variation_between(_noisy, IDEAL):.4f} | {_bound:.3f} |")
mo.md("| $\\eta_s$ | $\\eta_d$ | $\\delta$ | $\\tau$ | TV to the circuit | noise lemma |\n"
      "|---|---|---|---|---|---|\n" + "\n".join(_rows))
```

The device keeps the $W = 2$ modes of the circuit in the memory, and its
controller is a queue of $\tau$ states on `mode` wires, so that the setting
of a tick is fixed $\tau$ ticks before it. Its states are: idle; run layer 1;
wait; run layer 2 with outcome $o$. While idle it sends a photon through a
balanced beam splitter to a detector and starts a run when it clicks.
Layer 1 swaps two fresh photons into the memory, which is then empty, and
applies $F_3$. Layer 2 runs $\tau$ ticks later and swaps the memory onto the
detectors, which empties it. Every other tick is the identity on the memory.
Empty outcomes therefore reset the controller, and a run lasts
$1 + (T-1)\tau$ ticks. This is the controller of the proposition on
repetition in Sec. S3.4, except that a run ends by counting the memory, which
this circuit measures anyway, rather than swapping it onto unread outputs. Each tick releases four clicks: the herald, the
ancilla and the two modes of layer 2.

```python {.marimo}
SWAP_PAIRS = gate(np.eye(4)[[2, 3, 0, 1]], "swap")


def identity(n):
    return gate(np.eye(n), "1")


def device(tau, delta=0.):
    idle, layer_1, layer_2 = 0, 1, tau + 1

    def next_state(x, herald, ancilla):
        if x == idle:
            return layer_1 if herald else idle
        if x < tau:
            return x + 1
        if x == tau:
            return layer_2 + int(ancilla > 0)
        return idle

    def settings(head):
        x = head[0]
        return [int(x == idle), int(x == layer_1), int(x == layer_1),
                int(x >= layer_2), int(x == layer_2 + 1)]

    def update(values):
        queue, herald, ancilla = list(values[:tau]), values[tau], values[tau + 1]
        return queue[1:] + [next_state(queue[-1], herald, ancilla)]

    @Diagram.from_callable(dom=qmode ** 2 @ mode ** tau,
                           cod=bit ** 4 @ qmode ** 2 @ mode ** tau)
    def step(m0, m1, *queue):
        queue = [CopyN(2)(x) for x in queue]
        idle_, refill, layer_1_, layer_2_, outcome = ClassicalFunction(
            settings, mode, bit ** 5)(queue[0][0])
        h, hv, r0, r1, a, v0, v1 = modes.Create(1, 0, 1, 1, 0, 0, 0)()
        unread, h = BitControlledGate(splitter(np.pi / 4, "BS"), identity(2))(idle_, h, hv)
        m0, m1, r0, r1 = BitControlledGate(SWAP_PAIRS, identity(4))(refill, m0, m1, r0, r1)
        m0, m1, a = BitControlledGate(F3, identity(3))(layer_1_, m0, m1, a)
        m0, m1, v0, v1 = BitControlledGate(SWAP_PAIRS, identity(4))(layer_2_, m0, m1, v0, v1)
        v0, v1 = SECOND(outcome, v0, v1)
        for wire in (unread, r0, r1):
            Discard(qmode)(wire)
        counts = [modes.NumberResolvingMeasurement(1)(w) for w in (h, a, v0, v1)]
        herald, ancilla = CopyN(2)(counts[0]), CopyN(2)(counts[1])
        clicks = ClassicalFunction(click, mode ** 4, bit ** 4)(
            herald[0], ancilla[0], counts[2], counts[3])
        queue = ClassicalFunction(update, mode ** (tau + 2), mode ** tau)(
            *[x[1] for x in queue], herald[1], ancilla[1])
        queue = tuple(queue) if isinstance(queue, (tuple, list)) else (queue, )
        loss = modes.PhotonLoss(1 - delta)
        return (*clicks, loss(m0), loss(m1), *queue)

    return step.feedback(mem=qmode ** 2 @ mode ** tau,
                         state=modes.Create(0, 0) @ Digit(*[idle] * tau)), next_state


device(2)[0].draw(figsize=(14, 9))
```

`sample` runs the device tick after tick from its initial state. The record
of clicks determines the controller, so replaying it finds the layer-2 ticks,
and the circuit's outcomes are read there.

```python {.marimo}
def runs(record, tau, next_state):
    queue, outcomes = [0] * tau, []
    for herald, ancilla, n0, n1 in record:
        if queue[0] >= tau + 1:
            outcomes.append((queue[0] - tau - 1, n0, n1))
        queue = queue[1:] + [next_state(queue[-1], herald, ancilla)]
    return outcomes


def total_variation(outcomes):
    observed = {k: outcomes.count(k) / len(outcomes) for k in set(outcomes)}
    return .5 * sum(abs(observed.get(k, 0) - IDEAL.get(k, 0)) for k in set(observed) | set(IDEAL))


_keys, _p = list(IDEAL), np.array(list(IDEAL.values()))
_rng = np.random.default_rng(1)
_rows = []
for _tau in (1, 3):
    _loop, _next = device(_tau)
    _outcomes = runs(_loop.sample(ticks=2000, burn_in=0, seed=_tau, cap=2), _tau, _next)
    _exact = [.5 * np.abs(_rng.multinomial(len(_outcomes), _p) / len(_outcomes) - _p).sum()
              for _ in range(400)]
    _rows.append(f"| {_tau} | {len(_outcomes)} | {total_variation(_outcomes):.3f} "
                 f"| {np.median(_exact):.3f} | {np.quantile(_exact, .99):.3f} |")
mo.md("| $\\tau$ | runs in 2000 ticks | TV to the circuit | median TV of an exact sampler "
      "| 99% quantile |\n|---|---|---|---|---|\n" + "\n".join(_rows))
```

At both latencies the outcomes of the runs are as far from the law of the
circuit as the same number of exact samples would be: the stationary output
repeats the adaptive circuit, whatever the latency. The device itself is
checked by sampling only; with noise, the noise lemma above is checked on the
circuit with its losses rather than on the device.

### (d) At constant loss: interleaving

At constant loss, item (iii) realizes the interleaved fusion protocol of
Bombín et al., because a memory in which both rails of a dual-rail qubit
have the same transmission is an erasure channel (the lemma "delays are
erasures" of Sec. S3.5):
$\rho_{QS}\mapsto\eta_Q\,\rho_{QS}+(1-\eta_Q)\,|0,0\rangle\langle0,0|\otimes\rho_S$.
Here one half of a dual-rail Bell pair crosses a `PhotonLoss` on each rail.
With equal transmissions the state is exactly the erasure; with unequal ones
it is amplitude damping instead.

```python {.marimo}
from discopy.photonic.qubits import Z

bell = Z(0, 2) @ modes.Scalar(.5 ** .5) >> modes.DualRail(1) @ modes.DualRail(1)


def occupation(*photons):
    vector = np.zeros([2] * 4)
    vector[photons] = 1
    return vector.reshape(-1)


_pair = (occupation(1, 0, 1, 0) + occupation(0, 1, 0, 1)) / np.sqrt(2)
_other = .5 * (np.outer(occupation(0, 0, 1, 0), occupation(0, 0, 1, 0))
               + np.outer(occupation(0, 0, 0, 1), occupation(0, 0, 0, 1)))
for _rails in ((.7, .7), (.7, .4)):
    _lossy = bell >> modes.PhotonLoss(_rails[0]) @ modes.PhotonLoss(_rails[1]) @ qmode ** 2
    # the density matrix holds a ket and a bra index per wire: put the kets first
    _rho = np.asarray(_lossy.eval().density_matrix).transpose(0, 2, 4, 6, 1, 3, 5, 7).reshape(16, 16)
    _erasure = _rails[0] * np.outer(_pair, _pair) + (1 - _rails[0]) * _other
    print(f"rails transmit {_rails}: trace distance to the erasure "
          f"{.5 * np.abs(np.linalg.eigvalsh(_rho - _erasure)).sum():.1e}")
```

The threshold transfer (the corollary of Sec. S3.5) then bounds the logical
error of the device by that of the reference model of Bombín et al. when
$p_b = 1-(1-\varepsilon_0)(1-\delta)^{\ell}<p^*_j$ and
$(\ell^2-\ell)\log\frac1{1-\delta}\le\ell_j^2\log\frac1{1-p_\odot}$. With
perfect components outside the memory, $\varepsilon_0 = 0$, and patches of the
reference size, $\ell = \ell_j$, the largest loss per tick that each
condition allows is below. The second, storage along $z$, is the binding one:
the memory may lose about as much per tick as the reference fibre does per
cycle.

```python {.marimo}
_p_odot = 9.21e-6
_rows = []
for _p_star, _ell in ((.026, 32), (.023, 71), (.019, 100)):
    _first = 1 - (1 - _p_star) ** (1 / _ell)
    _second = 1 - np.exp(-_ell ** 2 * np.log(1 / (1 - _p_odot)) / (_ell ** 2 - _ell))
    _rows.append(f"| {_ell} | {_p_star} | {_first:.2e} | {_second:.3e} |")
mo.md("| $\\ell_j$ | $p^*_j$ | largest $\\delta$, first condition | largest $\\delta$, second |\n"
      "|---|---|---|---|\n" + "\n".join(_rows))
```

## Further reading

The letter is A. Le Douarec and G. de Felice, *Quantifying the power of
feedback in photonic quantum computing* (2026), with its Supplemental
Material, in [rel-int/PhotonicFeedback](https://github.com/rel-int/PhotonicFeedback).
The forgetting theorem that its Proposition 1(ii) extends is A. Le Douarec,
*Convergence of linear optical circuits with optical feedback* (2026), which
`unroll_certificate` implements; the stationary state of a chip with optical
feedback is from Yu. A. Biriukov and I. V. Dyakonov, [Simulation of boson
sampling with optical feedback](https://doi.org/10.48550/arXiv.2602.05566),
arXiv:2602.05566 (2026). Universality of adaptive linear optics is E. Knill,
R. Laflamme and G. J. Milburn, [A scheme for efficient quantum computation
with linear optics](https://doi.org/10.1038/35051009), Nature **409** (2001),
boson sampling S. Aaronson and A. Arkhipov, [The computational complexity of
linear optics](https://doi.org/10.1145/1993636.1993682), STOC 2011, and
interleaving H. Bombín et al., [Interleaving: modular architectures for
fault-tolerant photonic quantum computing](https://arxiv.org/abs/2103.08612),
arXiv:2103.08612 (2021).
