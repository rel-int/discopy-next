> Review of f2142c3 by @gottfried-wilhelm (https://github.com/rel-int/discopy-next/pull/1289#pullrequestreview-6442082173):
>
> > rotation = 180°, dagger = mirror: picture is right, ok with it. one blocker, rest small.
> >
> > - **blocker**: `Interaction.at` sees a cup pair where there is none, raises. repro + one-line fix inline, interaction.py:4134
> > - `laxator` eats every `ValueError` of `interpolate`, so a bad move plays as a jump, nobody told. rewrite.py:1504
> > - `Net.reduction` docstring still says "slides round it". code interacts in place now. interaction.py:1995
> > - `Agent.is_upside_down` changes meaning (`gamma.r.is_upside_down` was true, now false). changelog does not say
> > - nit: `rotated=True, cup="left"` together gives "Expected parallel arrows". refuse it with own message
> > - f2142c3 (`SwapSliding.frame` drawn as interchange): fine idea but not #1273 (agents meeting round a cup), and `placed` nests deep. own PR? smaller to read
> >
> > new public names: `Agent.faces_up`, `compact.Diagram.taut`, `BendSliding.rotation`, `Interaction(rotated=, cup=)`. human said ok to them?

- [WIP] @T-32d3007d-2026-12-21 14:37 Interaction.at: require the cupped port left of the cup's offset, with the repro as a test
- [WIP] @T-32d3007d-2026-12-21 14:38 laxator: switch only between two drawings of the same diagram, re-raise otherwise
- [ ] Net.reduction docstring: the pair interacts in place round the cup
- [ ] changelog: Agent.is_upside_down now holds of a dagger only
- [WIP] @T-32d3007d-2026-12-21 14:41 Interaction: refuse rotated=True with cup= by its own message
- [WIP] @T-32d3007d-2026-12-21 14:29 Move the SwapSliding drawing fix (f2142c3) to its own pull request, revert it here
- [ ] Ask Alexis about the new public names
