> toumix's ruling, relayed from the names audit (T-01a29d4c): syntax modules keep only the abstract steps, the code that draws them goes to the matching `drawing` submodule, `frame` is a one-line method that imports its drawing function, named after the step, no private names. `Step.rests` and `Twisting.rests` stay as flags; the playback code that reads them moves to `drawing.rewrite`. The audit table for #1291: move `Twisting.frame` to `drawing.compact.twisting`, `SwapSliding.frame` to `drawing.symmetric.swap_sliding`, and the substitution easing of `Layer.to_manim` and the grouping, rests and durations of `Rewrite.to_manim` to `drawing.rewrite`.

- [WIP] @T-32d3007d-2026-12-22 11:52 Draw the untwist in `drawing.compact.twisting`
- [WIP] @T-32d3007d-2026-12-22 11:52 Draw the swap slide in `drawing.symmetric.swap_sliding`
- [WIP] @T-32d3007d-2026-12-22 11:52 Ease the substitution in `drawing.rewrite.substitution_easing` and time the moves in `drawing.rewrite.timing`
