An agent's transpose is the agent rotated by 180 degrees and its dagger the
agent upside down (`Agent.transpose`, `Agent.faces_up`), and `Net.reduction`
reduces two upright agents whose principal ports meet round one cup, in place
(`Interaction(rotated=True)`, `Interaction(cup="left" | "right")`), played as a
substitution. `Agent.is_upside_down` now holds of a dagger only, so the
transpose of an upright agent, e.g. `gamma.r`, is no longer upside down.
`rewrite.laxator` switches between two drawings of the same boxes that no move
joins, and raises between any others. `compact.Diagram.taut` pulls the wires of a diagram taut by exact
moves, `unsnake` no longer substitutes a permutation by itself, and `to_manim`
centres each frame
([next#1289](https://github.com/rel-int/discopy-next/pull/1289)).
