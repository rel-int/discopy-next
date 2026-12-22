An agent's transpose is the agent rotated by 180 degrees and its dagger the
agent upside down (`Agent.transpose`, `Agent.faces_up`), and `Net.reduction`
reduces two upright agents whose principal ports meet round one cup: the one on
the left leg slides round it as its rotation (`rigid.CupSliding`), and the two
interact as a vertical pair (`Interaction(rotated=True)`), played as a
substitution, its slide drawn by `drawing.rigid.bend_sliding`.
`drawing.rewrite.laxator` switches between two drawings of the same boxes that
no move joins, and raises between any others.
`compact.Diagram.simplification` pulls the wires of a diagram taut by exact
moves, `unsnake` no longer substitutes a permutation by itself, and `to_manim`
centres each frame with `manim.Canvas.centred`
([next#1289](https://github.com/rel-int/discopy-next/pull/1289)).
