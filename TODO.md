> The user wants two changes to how discopy-next renders rewrites as GIFs. This supports the launch README and the DisCoPy tool paper.
>
> 1. GIFs with transparent backgrounds. The user says the autonomisation rewrite GIF in the README "doesn't look very good for now". Make transparency work: GIF has only one-bit alpha, so watch for halos around antialiased edges and for frame-to-frame flicker. Check the result on both light and dark GitHub themes, then regenerate the README GIF.
> 2. Add `loop=True` to the GIF export. It composes the rewrite with its dagger (forward, then back) before looping, so the animation returns smoothly to its start. The user chose the name `loop`, so it needs no naming confirmation.
>
> Find the existing GIF code yourself; earlier work includes #1046 (smooth GIFs). Add a doctest and tests. Do the work yourself without starting another thread. Reply to thread T-01a27fb1-9122-776f-a122-35230d3b3d69 with the PR, before and after images of the README GIF, and any gaps.

- [WIP] @T-f4ecf4a5-2026-12-18 14:03 to_gif(transparent=True): key out the background with one-bit alpha, no halo, no flicker, readable on light and dark pages
- [WIP] @T-f4ecf4a5-2026-12-18 14:03 Rewrite.to_gif(loop=True): play the rewrite then its dagger, ending on its first frame
- [ ] Doctest and tests for both
- [ ] Regenerate the README autonomisation GIF, and the baselines the loop changes
- [ ] Changelog fragment, checks
