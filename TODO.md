> Alexis (toumix) wants the work-in-progress layout in rel-int/discopy-next (`discopy.drawing.optimiser`, merged from #688/#689: a monoidal QP layout, plus a pivotal layout where boxes have centres and rotations and every step keeps the drawing isotopic) brought to manim and applied one dimension higher. Instead of laying out one diagram, it should compute a rewrite's animation by physical simulation.
>
> The first target is naturality of the braid: a pivotal box gets pulled through a crossing wire, and that wire stays fixed for the whole animation. The box and its wires should move like a physical system, for example forces or springs pulling the box along with isotopy enforced as constraints, and every frame should be a valid drawing. It should play through `Rewrite.to_manim` (see `braided.Crossing`/the slide rewrites, and #1084 for related work on continuous moves).
>
> Do not stop until the animation is perfectly smooth. Render it, step through frames yourself, and fix any jump, jitter, snap, stall or overlap, repeating until there is none. Then reply to thread T-01a26643-8f2d-7224-b7e1-6558e06c121d with the GIF, the mp4 and what you built. Another thread is changing `to_manim` to return a Scene in parallel, so adapt to that if it lands first. Do the work yourself, without creating other threads.

- [x] `optimiser.Pulled`: a planar map in a fixed frame, its boundary pinned, its box pulled to a handle by a spring and turned upright by a torsion spring
- [x] `optimiser.simulate`: the quasi-static equilibria of a box pulled through a fixed wire, each relaxed from the last, every state a valid planar map
- [x] `braided.Pull`: a slide whose frames are the simulation, the fixed wire drawn under or over by the braid
- [x] Play it through `Rewrite.to_manim`, adapted to its Scene (#1124), with no seam where the wait begins
- [x] Render, step through frames, fix every jump, stall and hook: none left
- [ ] Changelog fragment
