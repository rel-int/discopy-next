>
>
>
> P2: `Top` and `Bottom` render as `True` and `False`, but `lean_name` also returns an atom named `True` or `False` unchanged. The two become indistinguishable in the Lean output. Guillemet-quote atoms whose names collide with these constants, or reject such names.
>
>
>
>
>
> P2: `Formula.to_lean()` collides with Lean declarations for legal atom names such as `And`, `Eq`, and `True`. Reserve or mangle names that the generated Lean context already uses, otherwise atoms can become non-Propositions or silently change meaning.
>
>
>
>
>
> P3: This docstring says the diagram sits beside the mirror image of another, but the statement uses `e` directly with no `.op`. Drop 'the mirror image of' so the comment describes the composition.
>
>
>
>
>
> P3: `lean_name` tests only Python's `isidentifier`, which is broader than Lean's identifier grammar. Names such as `café` or `_` pass through unquoted and will not parse in Lean. Quote every name that is not ASCII alphanumeric or `_` with a non-leading digit.
>
>
>
>
>
> P3: The module docstring calls `k` and `l` 'two maps', but `pair_comp_cups_eqv_dom` holds for arbitrary diagrams here and only the middle wire `w` in `conj_pair_cups_le_comp` needs `IsMap`. Say 'two diagrams' to match the code and the `IsMap` terminology.

- [WIP] @T-8ee4caad-2026-12-16 11:14 Distinguish atoms from Lean constants and correct both diagram statements
