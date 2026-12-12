> discopy/rewrite.py:1398
> P2: `Inequation` permits an unset name, but `Step.caption` crashes when captioning such a step. Handle `None` in the caption property while preserving the inequation's optional name.
> 
> 
> discopy/drawing/backend.py:138
> P2: Mixed caption lists rescale diagrams between GIF frames: `to_gif` reserves caption space for the whole animation, but this branch adds the corresponding y-limit only to captioned frames. Keep the caption band and y-limits consistent across every frame, including frames with no caption.
> 
> 
> docs/notebooks/21-05-05-tallcat.md:319
> P3: The definition now names this transformation `Discarding`, but the following lemma still refers to undefined `deleting`. Rename the lemma's terminology to `discarding` so the notebook uses the new term consistently.
> 
> 

- [x] rewrite.py:1398 a step with no name has an empty caption
- [x] backend.py:138 every frame of a captioned gif keeps the caption band
- [WIP] @T-38162d3d-2026-12-12 10:15 tallcat.md:319 the lemma says discarding
