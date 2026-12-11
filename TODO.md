> Alexis (toumix) watched the interaction-net reduction played by `to_manim` in rel-int/discopy-next#1079 and says it doesn't look right, because the rewrites are not continuous. In his words: "we need an algorithm that takes a match (start with interaction then general DPO) of a rule on a diagram and return a continuous deformation that makes the match into a small convex region of the diagram".
>
> Build that algorithm in the library. Given a diagram and a match of a rule's left-hand side in it, return a continuous deformation, made only of the library's exact moves (interchange, naturality of swaps, yanking cups and caps, the moves `Rewrite.moves()` already plays), that brings the matched part into one small convex region: a contiguous block, so the diagram reads `A >> (x @ L @ y) >> B`. The rewrite then happens inside that block only (L shrinks and R grows in place), and the rest of the diagram moves continuously before and after. Every frame of the result should be a diagram the library can draw, so `to_manim` and `to_gif` play the whole reduction with no jumps, including the cups, caps and swaps that #1079 currently switches over at half way.
>
> Start with interaction nets: the active pair of an interaction rule in `discopy.interaction`, matched by `interaction.Rewriter`. Then generalise to DPO matches of `Hypergraph.rewrite`. The convex rewriting of Bonchi, Gadducci, Kissinger, Sobociński and Zanasi ("String diagram rewrite theory" I to III) is the theory to follow for what convexity means and when a match can be made convex. Say in the pull request which matches the algorithm handles and which it refuses.
>
> #1079 (thread T-004a5410-2cde-4f48-bca1-1902f7051492, `Rewriter.to_rewrite()`, `interaction.Substitution`) is open and this builds on it, so base your branch on it or on `main` once it merges. Thread T-5b2af763-be50-4f9b-b181-76d17241718f is fixing #898 (`Net.reduction` missing pairs on cups and caps) in the same module, so merge `main` when it lands. Check the result on the two Barbara premises from rel-int/wiki#272 (λ ⋈ @, 4 and 6 interactions), add tests and doctests following AGENTS.md and STYLE.md.

- [x] symmetric.Slide: boxes without outputs (cups) and Slide.at up as well as down
- [x] Diagram.gather: interchanges that bring a convex set of boxes into one block (BGKSZ convexity), refusing the others
- [x] Net.gather: an active pair, its principal wire pulled taut by interchanges, slides and unsnakes, with no relayout
- [x] Substitution: one block rewritten in place, L shrinking to a point and R growing from it
- [x] Rewriter.to_rewrite and Net.reduction play every interaction continuously, replacing the relayout of Interaction.around (#1081)
- [ ] DPO: a match of Hypergraph.rewrite on a symmetric diagram rewritten in place
- [ ] Barbara premises (4 and 6 interactions) reduce with no jump; tests and doctests; a rendered video
- [ ] changelog fragment, PR description saying which matches are handled and which refused
- [WIP] @T-32d3007d-2026-12-11 13:06 Rename braided.Slide and symmetric.Slide to Crossing (Alexis), and #1015's Sliding to match
