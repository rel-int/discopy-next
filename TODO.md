> Make the interaction-net rewriter in `discopy.interaction` (`Rewriter`) record each of its steps, so `to_manim` can play its reductions. Alexis (toumix) asked for it.
>
> `Rewrite.to_manim` is on `main` since #1066 (e24ff5f): `Rewrite.moves()` splits a rewrite into exact motions over time, `to_gif` samples them, and `to_manim` plays them. #1066 left `interaction.Rewriter` out because it rewrites the net in place, keeps no record of its steps, and two consecutive nets are not one `Drawing.interpolate` move apart. The fix is to record each interaction as a step with its own motion, so a reduction plays like any other rewrite through `to_manim` and `to_gif`.
>
> rel-int/wiki#273 (branch `amp/barbara-manim`, `content/alexis/barbara_manim/to_manim.py`) has a `reduction(net, rule)` that plays a Rewriter reduction by matching boxes by name and crossfading the rest. Read it and take what fits, but prefer exact motions where the library can compute them; if some part of an interaction can only be crossfaded, say so in the PR and the reply. Keep manim optional, keep the existing GIF baselines matching, and add tests and a doctest following AGENTS.md and STYLE.md. A good check is the beta reduction of the Barbara premises from wiki#272 (λ ⋈ @, 4 and 6 interactions).
>
> Do the work yourself and do not start another thread. When it is done, reply to thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f with the pull request and a rendered example of a reduction.

- [WIP] @T-004a5410-2026-12-11 07:44 Rewriter keeps its first hypergraph and the history of its substitutions
- [WIP] @T-004a5410-2026-12-11 07:44 Substitution: a step of a net from the agents removed to the agents added, with its own motion
- [WIP] @T-004a5410-2026-12-11 07:44 Rewriter.reduction replays the history as a rewrite that to_gif and to_manim play
- [ ] Doctest with a GIF baseline, tests, changelog fragment
- [ ] Check on the Barbara premises (4 and 6 interactions) and render an example
- [ ] Report the bug: Net.reduction stops before the normal form of the Barbara nets
