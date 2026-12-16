>
> P1: `split` rejects multi-box layers, but rewrite compilation receives parallel contexts such as `Layer(a.hole @ b.hole)`. `step_term` therefore raises `Unsupported` for the parallel rewrite exercised by `test/lean.py`; handle the boxes and offsets in a multi-box layer instead of requiring exactly one box.
>
>
>
> P2: `to_lean()` cannot compile rewrites whose step hole is nested inside a box argument, such as a bubbled rewrite, even though these remain rewrites between diagrams. Encode nested argument holes (or explicitly support this case) instead of rejecting every box containing one.
>
>
>
> P2: This forwards inapplicable axioms to `law_statement`, which renders their `NotImplemented` body as an empty proposition. For example, `PivotalCategory.yanking.to_lean(...)` emits `C.yanking ↔` and cannot elaborate; reject unsupported laws before delegation.
>
>
>
> P2: `Label.tensor` lets the empty placeholder replace a real unit label, breaking monoidal identity laws for `Text`. Preserve a non-placeholder unit when all factors are units.
>
>
>
> P2: `layer_list(side.inside, scope)` drops the boundary of any identity diagram with no layers. Preserve the boundary in the Lean representation, or reject rewrites over non-unit empty diagrams instead of compiling them as identities on `[]`.
>
>
>
> P3: This change expands the audit scope, but the README still documents the old scope. Update the Audit entry so contributors know `DisCoLean.Monoidal.Rewrite` theorem axioms are checked.

- [WIP] @T-67b54f0f-2026-12-16 18:24 Check representable rewrite contexts and law applicability, preserve printed units and document audit scope
