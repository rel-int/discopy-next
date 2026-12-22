> toumix's ruling, relayed from the names audit (T-01a29d4c): syntax modules keep only the abstract steps, the code that draws them goes to the matching `drawing` submodule, `frame` is a one-line method that imports its drawing function, named after the step, no private names. The audit table for #1289: remove the `Interaction(cup=)` docs and `BendSliding.schedule`, move the slide's motion and timing to `drawing.rigid`, the `laxator` fallback to `drawing.rewrite` and the centring of `Layer.to_manim` to `manim.Canvas`; keep `faces_up`, `transpose`, `rotated`, `simplification`, `snake_removal`, `normalize` and `forward`.

- [WIP] @T-32d3007d-2026-12-22 11:36 Draw the slide in `drawing.rigid.bend_sliding`, its timing in `bend_sliding_times`, and drop `BendSliding.schedule`
- [WIP] @T-32d3007d-2026-12-22 11:36 Move `laxator` to `drawing.rewrite` and the frame centring to `manim.Canvas.centred`
- [WIP] @T-32d3007d-2026-12-22 11:36 Remove the stale `Interaction(cup=)` docs
