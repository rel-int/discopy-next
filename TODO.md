> toumix, live through Puck, 2026-12-13, revisiting the slice 2 binder ("we can revisit later"):
>
> > it seems a bit weird to have this box Z being bound but not named in the binding loop, ideally we can get rid of that identifiers altogether and make it a wire?
>
> Then "yes send it" to this design, relayed by Puck (T-01a261f1-6a5b-7263-99e2-07234fe499b0):
>
> > Replace the named `variable` with a wire that lives only inside the loop. A line starts at the loop's border and ends at each occurrence, branching like a line of identity when the variable occurs more than once. The border closes it the way a trace closes feedback, so from outside a loop still has no wire, and alpha graphs and models need no `Prop` wire. The wire carries a predicate on time. The bubble is a coloured trace, a least or greatest fixed point, which Bloom and Ésik call an iteration (Conway) operator. Unfolding is their fixed-point identity, and rolling is their composition identity.
> >
> > - Positivity becomes: the line crosses an even number of cuts. Guardedness becomes: the line passes through a `Next`. Check both on the wire, not on a name.
> > - Keep the laws (unfolding, rolling, μ ≤ ν, the dualities, until and weak until) and add Bloom–Ésik's diagonal identity: two nested loops over one line equal one loop.
> > - The derived operators no longer need fresh names like `Z1` and `Z2`; capture can't happen.
> > - Drawing: the line runs from each occurrence back to the loop's border in the loop's colour, keeping red μ and blue ν. Redo the GIF so the line is visible as `p U q` unfolds.
> > - Do this as part of slice 5, or as its own PR first if that's cleaner. If the named API is on `main`, decide whether to deprecate it or remove it, and say which in the PR. toumix prefers no aliases.

- [WIP] @T-aa2e1bc2-2026-12-13 10:12 Line, Occurrence and Variable; loops built from a function of their variable, the line threaded by bind
- [WIP] @T-aa2e1bc2-2026-12-13 10:12 Guarded and positive checked on the line; substitute, unfold, dual and the fixed point along it
- [WIP] @T-aa2e1bc2-2026-12-13 10:12 Laws kept, diagonal identity added for least and greatest; derived operators pick no names
- [WIP] @T-aa2e1bc2-2026-12-13 10:12 Line drawn in its loop's colour, the gif redone; images to Puck
- [ ] Tests, changelog, checks, PR
