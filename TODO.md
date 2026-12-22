> toumix's ruling on the new names of the animation PRs, relayed by T-01a29d4c:
>
> > no private names allowed, ask an Astra thread to go through these new names and make sure they are really needed and are in the right place, e.g. rigid.Track, glide, etc. feels like it should go in a new module drawing.rigid rather than clutter the module for the free rigid category
> > ruling: the syntax modules should keep only the purely abstract stuff e.g. the rewrite step, everything needed to animate them goes to corresponding submodules of the drawing package
> > drawing constants e.g. GLIDE go to the config module
> > animation flags can go in the abstract steps, the corresponding animation code goes to the drawing package, same as for the regular diagram code
>
> and the audit's table for #1272 (T-6cb22c98).

- [WIP] @T-32d3007d-2026-12-22 11:19 Move the frames of Snaking and Interchanging to drawing.rigid.snaking and drawing.monoidal.interchanging, each frame a one-line delegate
- [WIP] @T-32d3007d-2026-12-22 11:19 Inline Diagram.passing_blocks in gather, keeping its adjacency check
- [WIP] @T-32d3007d-2026-12-22 11:19 Drop messages.NOT_ONE_BOX_RANGE for NOT_ONE_BOX_EACH
- [WIP] @T-32d3007d-2026-12-22 11:19 State the ruling in STYLE.md
