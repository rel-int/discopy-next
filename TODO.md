> **discopy/double/monoidal.py:686** gottfried-wilhelm: blocks: `Diagram.unit(Ty(Wire('X')))` returns `Diagram.id(X)`, sides `(X, Ty(), X, Ty())`. rule says `unit(L)` has `L` on west and east. raise `AxiomError` unless every wire is horizontal (an empty type with a colour is ok). same hole is in `id` for horizontal wires (`Diagram.id(L).dom == Ty()`, not `L`), but that one comes from #1296, so a follow-up issue is enough.
>
> **discopy/testable.py:1425** gottfried-wilhelm: nit: `len(params) > 2` means "is double category" in generic code. next category with 3 params gets this wrong silently. `position` already knows where `C0` sits, so check `ob is params[position(Category C0, self.category)]` (or ask the sort, like `Side.canonical`).
>
> **discopy/testable.py:1176** gottfried-wilhelm: nit: fallback still uses `typeparams()[0]`, which for a double category is `Colour`, not the `C0` of the category. `test_rules` moved to `position(C0, ...)` in this PR, so do the same here.
>
> **discopy/double/monoidal.py:592** gottfried-wilhelm: nit: `f_<32 hex>` names make a shrunk counterexample hard to read, and a uuid does not shrink. a counter, or `testable.GENERATORS` plus an index, stays fresh and readable.
>
> **discolean/DisCoLean/ABC.lean:11** gottfried-wilhelm: nit: "X is not an object" means nothing to a reader. say why: "a bound mentions earlier variables (`X: Hom[C01, A, B]`)".

- [WIP] @T-ddd849ac-f2d4-4204-a918-c68fdc558b4c-2026-12-23 16:42 `Diagram.unit` refuses vertical wires
- [WIP] @T-ddd849ac-f2d4-4204-a918-c68fdc558b4c-2026-12-23 16:42 `canonical` and `sequents` find the `C0` of a category with `position`
- [WIP] @T-ddd849ac-f2d4-4204-a918-c68fdc558b4c-2026-12-23 16:42 say why `discopy.lean` leaves `DoubleCategory` out
- [WIP] @T-ddd849ac-f2d4-4204-a918-c68fdc558b4c-2026-12-23 16:42 answer the nit on uuid names
