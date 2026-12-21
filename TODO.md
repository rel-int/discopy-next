> Review of d58e529 by @gottfried-wilhelm (https://github.com/rel-int/discopy-next/pull/1291#pullrequestreview-6442413571):
>
> > picture right: interchange > pinch, ribbon flip > knot. two new crashes, both pass on `amp/agent-rotation`.
> >
> > - **blocker**: `SwapSliding.frame` raises on box with crossings past it. symmetric.py:1118
> > - **blocker**: `Twisting.frame` KeyError on two-wire type. compact.py:812
> > - no CI on d58e529: PR conflicts with `amp/agent-rotation` (DIRTY), so no merge ref, only cubic ran. merge base in, get green
> > - rewrite.py:1443: rewrite of one lone substitution still goes through `eased` = smootherstep on top of Layer easing. the double ease the PR removes, kept for this case. intended?

- [x] SwapSliding.frame: interchange only when the wires left of the box stay left, repros as tests
- [x] Twisting.frame: substitute when x or y has more than one wire, with a test
- [x] Merge amp/agent-rotation in and get CI green
- [x] Play a rewrite of one lone substitution linearly too
