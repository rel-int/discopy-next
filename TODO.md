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
- [WIP] @T-610ad7a7-2026-12-16 21:34 Turn the R1 bend over in space with fixed material lengths along both rails and across every rung, and check the Manim loops
- [x] Extend the existing wire unknot demo in parallel with the separate 3D ribbon work. Include all four R1 moves in the same well-typed unknotting sequence: CupCrossing, CapCrossing, LeftYanking and RightYanking. Implement missing yanking directions if needed. Reuse the wire Curling motion (think LegCrossing on a 2→0 spider) and its cap analogue. The pre-rename Curling code is on #1133 at 64384a1cd; coordinate shared definitions with the ribbon worker T-610ad7a7-dab0-43e3-bc62-fe3ab9bab863 if needed. Preserve R2, R3 and Snaking, smooth timing, single component, exact final circle and the synchronized executable DisCoPy code panel. Check that all four moves actually animate via their rewrite implementations and preserve the typed boundaries, including any twists. Reply here with the updated GIF, MP4, script and checks. Naming update from Alexis: use CupBraiding and CapBraiding instead of CupCrossing and CapCrossing in the implementation and demo. They aren’t special cases of Crossing. LeftYanking and RightYanking are unchanged.
