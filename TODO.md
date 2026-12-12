> toumix, 2026-12-11, live through Puck (the brief rel-int/discopy-next#1135):
>
> > how do we feel with temporal logic? did peirce write anything about it? LTL/CTL would be natural to express in diagrams with next, eventually and forever as new kinds of cuts, this probably extends from alpha/propositional logic to beta and gamma?
>
> > we can't get rid of U right? annoying the two arguments make it less amenable to topological moves
>
> toumix, 2026-12-12, live through Puck, on how a loop binds its variable (a named binder by default, or a real feedback wire):
>
> > sure let's go with default and we can revisit later
>
> Relayed by Puck (T-01a261f1-6a5b-7263-99e2-07234fe499b0):
>
> > Slice 2 uses option 1, the named binder: `Least(..., variable="Z")` and `Greatest(...)` as bubbles. Post his words on the slice 2 PR. Add the rolling law, μZ.φ(ψ(Z)) = φ(μZ.ψ(φ(Z))) (sliding a box around the loop), next to unfolding, and property-test both, so the trace moves are tested laws even without a feedback wire. Say in the PR that the feedback-wire option stays open for a later revisit.
>
> This branch is slice 2 of 5: **Coloured loops.** μ and ν loops guarded by `Next`, evaluated on lasso models by fixed-point iteration. Laws: unfolding (`μZ.φ == φ[μZ.φ/Z]`, the same for ν), μ ≤ ν, and a committed witness where they differ.

- [WIP] @T-aa2e1bc2-2026-12-12 12:51 `Least` and `Greatest`, bubbles binding a named `variable`, checked guarded (under a `Next`) and positive (under an even number of cuts), evaluated on lasso models by fixed-point iteration from all-false and all-true
- [WIP] @T-aa2e1bc2-2026-12-12 12:51 Laws on `Model`: unfolding and rolling for μ and ν, μ ≤ ν, property-tested; a committed witness where μ and ν differ
- [WIP] @T-aa2e1bc2-2026-12-12 12:51 Tests in `test/peirce/temporal.py` against a hand-computed until, `test/cat.py` examples, a changelog fragment
