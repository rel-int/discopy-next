> Alexis watched the merged #1084 render and has three points:
>
> 1. "the snake equation is still not smooth, the dom and cod are not aligned when the snake disappears so the diagram makes a jump". When a snake is yanked, the wire's top and bottom ends must already be lined up at the moment the snake vanishes. Move them into line continuously during the yank, so the last frame of the move and the first frame after it match.
> 2. "watching the boxes interchange one at a time is amusing but looks very clunky and distracting: we need something more clever where we interchange whole subdiagrams at a time. the method that takes a match to rewrite should be able to compute that". Have the gather step compute the blocks of boxes that move together and interchange each whole subdiagram in one move, instead of one box at a time.
> 3. "I haven't seen any CupSliding or CapSliding animations yet". Build the dinaturality step for a box sliding through a cup or cap (the rename of `Slide` to `Crossing` I passed on earlier, if not already done), with exact motion, and use it in reductions where it applies.
>
> Open a new pull request on discopy-next for this, since #1084 is merged. When you have a render, reply to thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f with the pull request, a video of both Barbara premises, a standalone render of a cup slide and a cap slide, and two consecutive frames at a snake removal. Also say what happened to the swap-then-cup simplification in `Hypergraph.to_diagram`.

- [x] Snake yanks line the wire's dom and cod up continuously (Drawing.resized, strand_end, placed cups and caps in Snaking.frame)
- [x] gather computes blocks of boxes and interchanges each whole block in one move (Interchanging.at with blocks)
- [x] CupSliding and CapSliding render with exact motion and play in reductions where a box slides through a cup or cap, filed as #1273
- [x] Tests, doctests and a changelog fragment
- [x] Render both Barbara premises, a cup slide, a cap slide and two frames at a snake removal
- [WIP] @T-32d3007d-2026-12-21 11:48 Reply to T-01a26175 with the renders and the fate of the swap-then-cup simplification in Hypergraph.to_diagram
