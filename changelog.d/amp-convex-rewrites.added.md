`monoidal.Diagram.gather` brings a convex set of boxes into one block by
exact moves (interchangers, `symmetric.SwapSliding` through permutations, and
a double swap where two boxes are stuck), and `rewrite.Substitution` rewrites
that block in place, its left side shrinking to a point and its right side
growing out of it. `interaction.Net.reduction` plays every interaction this
way with no relayout: an active pair is pulled together snake by snake
(`Interaction.unsnake`, `compact.Untwist`), and a pair whose second agent
feeds the first is made convex by a snake (`Interaction.bend`). Both premises
of Barbara reduce with no jump
([next#1084](https://github.com/rel-int/discopy-next/pull/1084)).
