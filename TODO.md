> New task from Giovanni, building on your persistence notebook. The paper source is now rel-int/PhotonicFeedback `main` at 0bceadb, whose S5.1 uses the constant-wait FBQC schedule: d² modules emit a full d×d layer each tick, waits are 2τ for x and y and 1+2τ for z, L = 2d²(1+6τ), and B is held τ ticks at the end. Another session is writing the paper's story; here we implement it in discopy.photonic.
>
> Goal: represent the FBQC protocol that breaks the passive persistence bound as one discopy.photonic diagram, with every source of error in it as boxes: source loss, storage loss per tick, detector loss, distinguishability p, intrinsic fusion failure of boosted fusion, and latency τ. Render it nicely. The classical part must work only on bits and be a stateful ZX diagram, a feedback loop on bit wires, whose outputs set the chip's parameters: fusion bases, corrections, and release. The decoder can stay a black box on bits if it can't be written in ZX, but its interface must be bits.
>
> Deliver a list of diagrams describing the protocol at different levels of abstraction, from the top-level three-architecture picture down to individual fusions with their error channels. Each level should be obtained from the one above by a functor or by unrolling where possible. For each level give its name, what it shows, the discopy objects it uses, and a rendered drawing. Publish that list as a document artifact titled "FBQC protocol diagrams", with the drawings embedded, and put the code in a notebook in `docs/notebooks/photonic/feedback-power/` on top of your PR #1089 branch.
>
> Where discopy.photonic lacks something, such as boosted fusion as a box or a stateful ZX diagram on bits controlling chip parameters, add the smallest library change it needs, in a separate commit. Check that the one-diagram version reproduces the numbers your notebook already computes. Don't merge #1089; it waits for Giovanni's review. Reply to T-01a261ce-491e-7266-a470-57f098a72037 with the artifact link when done, or earlier if a design choice needs Giovanni.

- [x] Library: boosted type-II fusion (Grice, q = 3/4) as a discopy.photonic.modes channel, with a doctest, in its own commit
- [x] Notebook fbqc-protocol.md: the levels from the three architectures down to one boosted fusion with its error channels, each from the one above by a functor or unrolling, drawn
- [x] Controller: a stateful ZX diagram on bit wires (feedback on bits) setting fusion bases, corrections and release, the decoder a black box on bits
- [x] Check the one-diagram version reproduces the numbers memory.md computes, and the 0bceadb boosted-fusion rates
- [x] Wire the notebook into the docs and the changelog fragment
- [x] Publish the artifact FBQC protocol diagrams with the drawings embedded
