> toumix, 2026-12-11, live through Puck (the brief rel-int/discopy-next#1135):
>
> > how do we feel with temporal logic? did peirce write anything about it? LTL/CTL would be natural to express in diagrams with next, eventually and forever as new kinds of cuts, this probably extends from alpha/propositional logic to beta and gamma?
>
> > we can't get rid of U right? annoying the two arguments make it less amenable to topological moves
>
> > Yes, file that as the temporal brief
>
> Relayed by Puck (T-01a261f1-6a5b-7263-99e2-07234fe499b0):
>
> > Implement the temporal brief rel-int/discopy-next#1135, starting now rather than waiting for its dependencies to merge. Read the brief in full: its slices, laws and done criteria are toumix's plan.
>
> This branch is slice 1 of 5: **Next and the time wire.** `Next`, lasso models, `to_beta`. Law: `Next` commutes with negation and distributes over `&` and `|`.

- [WIP] @T-aa2e1bc2-2026-12-11 22:58 `discopy/peirce/temporal.py`: `Diagram` whose `to_beta` threads the time wire `T`, and `Next`, a bubble of no agent read through the successor box `Next: T -> T`
- [WIP] @T-aa2e1bc2-2026-12-11 22:58 `Model`: lasso models, a prefix and a cycle of time points, the successor and the reachability order computed from them, each atom a relation at each time point, with a strategy
- [WIP] @T-aa2e1bc2-2026-12-11 22:58 Laws on `Model`: `Next` commutes with negation, distributes over `&` and over `|`, property-tested
- [ ] Tests in `test/peirce/temporal.py` against the semantics of an ultimately periodic word, the API page, a changelog fragment
