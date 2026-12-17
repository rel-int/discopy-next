> Alexis (toumix) also wants the traced subpackage to have its own rewrite steps, starting with `Yanking`: the trace of the swap is the identity. Add each step as a rewrite step like those in `discopy/rewrite.py` and the existing slide and interchange steps, and give it a manim animation through `Rewrite.to_manim`: the looped wire gets pulled straight. Use the physical simulation in `drawing.optimiser.simulate` from #1129 (thread T-3928fdbf-2c47-411d-92a8-d1495e8bd1cc) if it fits, and keep the motion perfectly smooth. Render it, step through the frames yourself, and fix any jump. Other threads are also changing `to_manim` (#1124, #1129, and thread T-02c89daf-8a18-45e5-8714-4dd3c464d438), so keep your changes easy to merge with theirs.

- [x] `traced.symmetric.Yanking` and `traced.balanced.Yanking`, the trace of the swap pulled straight and of the braid into its twist
- [x] `balanced.Twisting`, `braided.Braiding`, `symmetric.Swapping` and `ribbon.Curling`
- [x] `balanced.BoxTwisting`, the box turning a full circle with its width squeezed by the cosine of its turn
- [x] `traced.Tightening`, naturality of the trace
- [x] every animation rendered and stepped through frame by frame, with no jump
- [ ] `traced.Looping`, dinaturality, as two rigid `Sliding` steps round the cap then the cup, once `Sliding` lands from #1129's thread
- [ ] the steps follow #1015's shape once it lands: `rewrite.Equation` subclasses built on the law instances, under gerund names
- [x] Twisting and BoxTwisting drawn with ribbons, see balanced.DualRailStep
- [x] balanced Yanking into the twist drawn with ribbons
- [x] Curling drawn with ribbons
- [x] the ribbons simulated as a strip in space, drawing.strip: Twisting, BoxTwisting, Yanking into the twist and Curling, each relaxed frame to frame, front and back shaded
- [x] Yanking drawn as the ribbon pulled from both ends at once, getting shorter until its loop collapses into the twist; every ribbon a tenth of its width thick, its edge showing as it turns edge on, and moving at an even speed
- [x] the ribbon timed by how much its picture changes, so Yanking's collapse plays slowly and Curling keeps its pace, on #1152's longer braids
- [x] Turn the R1 bend over in space with fixed material lengths along both rails and across every rung, and check the Manim loops
- [x] Keep ordinary layer moves intact alongside the material poses, including the four wire moves on #1235
- [x] Flatten the final R1 bend into concentric semicircles with one half-twist on each leg, preserving both edge lengths and width
- [WIP] @T-610ad7a7-2026-12-17 08:38 Draw ribbon diagrams and entire rewrites with implicit dual rails, retaining plain wires and explicit encodings
