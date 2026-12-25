`Rewrite.to_manim` plays a reduction with no jump where it used to pinch or
cut: `symmetric.SwapSliding` draws a box that passes no crossing, i.e. a
permutation crossing wires on one side of it only, as an interchange with those
crossings; a substitution plays at its own pace, the domain shrinking to rest as
a point before the codomain grows; and `compact.Twisting` untwists a curl by
turning its cup or cap over, rather than shrinking it into a knot. A
substitution and an untwist, a step that sets `rewrite.Step.rests`, play on
their own, eased from rest to rest, for twice `run_time`. The frames are drawn
by `drawing.symmetric.swap_sliding` and `drawing.compact.twisting`, and the
substitution's pace and the runs and times of the moves by
`drawing.rewrite.substitution_easing` and `drawing.rewrite.timing`
([next#1291](https://github.com/rel-int/discopy-next/pull/1291)).
