# The power of feedback in photonics

These notebooks build the letter *Quantifying the power of feedback in photonic
quantum computing* (A. Le Douarec and G. de Felice,
[rel-int/PhotonicFeedback](https://github.com/rel-int/PhotonicFeedback) at
`0bceadb`) in `discopy.photonic`. The letter compares three architectures by
how long the entanglement of the light they release survives a gap in time:

- [convergence.md](convergence.md): every architecture forgets its initial
  state, and what it costs to sample it (Propositions 1 to 3);
- [memory.md](memory.md): entanglement persistence (Proposition 4) and the
  letter's Fig. 3, with a constant-wait fusion-based memory;
- [lattice-percolation.md](lattice-percolation.md): the two-loop lattice
  percolation model of the letter's repository and the rules it samples;
- [fbqc-protocol.md](fbqc-protocol.md): the fusion-based memory of (iii) as one
  diagram, from the three architectures down to each fusion's error channels.

![One tick of (i), (ii) and (iii), closed with feedback](../../../_static/photonic/feedback-power/architectures.png)

![One module of the fusion-based memory: a chip and a controller on bits](../../../_static/photonic/feedback-power/fbqc-tick.png)

Below, each architecture is one tick closed with `feedback`, sampled with
`Diagram.sample` and unrolled into a stream whose entanglement across ticks
is computed exactly. Each tick sends a photon through a balanced beam
splitter: one half is released at once, on the port `now`, and the other on
the port `late`, either at once or after a stay in the memory. The released
halves of two ticks are entangled when they share one photon: their state is
then close to the Bell state $(|10\rangle + |01\rangle)/\sqrt 2$.

```python
import numpy as np
from discopy.photonic import modes
from discopy.photonic.channel import Diagram, bit, mode, qmode
from discopy.photonic.classical import Bit, BitControlledGate, ClassicalFunction

count = modes.NumberResolvingMeasurement


def bell_fidelity(stream, gap):
    """The Bell fidelity of `now` at the first tick and `late` at tick
    gap + 1 of an unrolled stream with two ports per tick."""
    rho = stream.unroll(gap + 1).eval().density_matrix
    n = rho.ndim // 2  # eval alternates ket and bra axes, wire by wire
    rho = rho.transpose(*range(0, 2 * n, 2), *range(1, 2 * n, 2))
    for i in sorted(set(range(n)) - {0, 2 * gap + 3}, reverse=True):
        rho = np.trace(rho, axis1=i, axis2=i + rho.ndim // 2)
    bell = np.array([0, 1, 1, 0]) / np.sqrt(2)
    return float(bell @ rho.reshape(4, 4).real @ bell)
```

By Proposition 4(iii), a Bell fidelity $F$ certifies that the gap-$\Delta$
entanglement $D_{\mathrm{sep}}(\Delta)$ is at least $F - 1/2$, since no separable
state has $F > 1/2$.

## (i) The circuit

Without memory, every tick is independent: the two halves of a photon leave in
the same tick, and nothing crosses to the next.

```python
@Diagram.from_callable(dom=qmode, cod=qmode ** 3)
def circuit_tick(memory):
    now, late = modes.HadamardBS()(*modes.Create(1, 0)())
    return now, late, memory


circuit = circuit_tick.feedback(mem=qmode, state=modes.Create(0))
assert len(circuit.sample(ticks=3, seed=0, burn_in=0)) == 3  # no memory to forget
assert np.isclose(bell_fidelity(circuit, 0), .25)  # product of two ticks
```

## (ii) The photonic loop

A memory mode holds the `late` half for one tick, with transmission
$\gamma = 0.9$. The two halves of a photon straddle one cut, and by
construction this loop carries nothing across a gap of one tick or more. For
every passive loop, Proposition 4(ii) bounds $D_{\mathrm{sep}}(\Delta)$ from
above by $\pi c_\lambda L \gamma^{\Delta/2}$, see [memory.md](memory.md) Sec. 3.

```python
@Diagram.from_callable(dom=qmode, cod=qmode ** 3)
def loop_tick(memory):
    now, stored = modes.HadamardBS()(*modes.Create(1, 0)())
    return now, memory, modes.PhotonLoss(.9)(stored)


loop = loop_tick.feedback(mem=qmode, state=modes.Create(0))
assert len(loop.sample(ticks=3, seed=0)) == 3
assert np.isclose(bell_fidelity(loop, 0), (1 + .9 ** .5) ** 2 / 4)
assert np.isclose(bell_fidelity(loop, 1), .25)
```

## (iii) Classical feedforward

A controller with a one-bit memory decides at each tick whether to release the
stored half and store the fresh one, or keep the stored half and release the
fresh one at once. Here it flips a coin, a photon on a beam splitter that it
counts, so a stored half reaches every gap, with a probability that halves at
every tick. A diagram with classical boxes is sampled by its unravelling, from
an explicit burn-in.

```python
SWAP = modes.Gate(np.array([[0, 1], [1, 0]]), 2, 2, "swap")
click = ClassicalFunction(lambda x: [min(x[0], 1)], mode ** 2, bit)


@Diagram.from_callable(dom=qmode @ bit, cod=qmode ** 3 @ bit)
def feedforward_tick(memory, release):
    now, stored = modes.HadamardBS()(*modes.Create(1, 0)())
    late, held = BitControlledGate(SWAP)(release, stored, memory)
    coin = count(2)(*modes.HadamardBS()(*modes.Create(1, 0)()))
    return now, late, modes.PhotonLoss(.9)(held), click(*coin)


feedforward = feedforward_tick.feedback(
    mem=qmode @ bit, state=modes.Create(0) @ Bit(1))
assert len(feedforward.sample(ticks=3, seed=0, burn_in=4)) == 3
assert np.isclose(bell_fidelity(feedforward, 0), (.9493416 + .25) / 2)
assert bell_fidelity(feedforward, 1) > .4  # the loop alone gives .25
```

A controller that only holds and releases does not beat the passive bound of
Proposition 4(ii): the stored photon still decays. It does once it corrects
errors from what it measures, as the constant-wait six-ring fusion-based memory
of [memory.md](memory.md) Sec. 4 does, keeping a logical Bell pair for a time
exponential in its code distance.
