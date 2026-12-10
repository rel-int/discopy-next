> In rel-int/discopy-next, add a strict Grothendieck construction, building on next `main` (which now has #1050, merged as 957cb5bd3).
>
> - `Grothendieck(F)` for a strict indexing `F : C -> Cat`, in the style of `Para` in `discopy/para.py`: it returns a category class. Objects are pairs (c, x) with x an object of F(c). An arrow (c, x) -> (d, y) is a pair (f, φ) with f : c -> d and φ : F(f)(x) -> y in F(d); composition is (f >> g, F(g)(φ) >> ψ). It should be testable with the library's `testable` axioms.
> - Both variances, e.g. `Grothendieck(F, op=True)` for an indexing defined on the free C and read contravariantly, so users don't have to build a functor out of `op.Category[C]`. In the contravariant case the fibre component goes x -> F(f)(y).
> - Tests that recover known constructions: lenses as `Grothendieck(I >> op.Op, op=True)` for the simple fibration (reindexing by precomposition with f × id), compared against `discopy.lens`, and Myers' charts from the same indexing without the opposite. If an instance doesn't line up, say exactly where.
> - Pseudofunctors are out of scope: strict only. If something needs a compositor, stop and report it.
> - Pick names and API that fit the library's conventions (see `docs/adr`) and say what you chose.

- [WIP] @T-f10388ce-2026-12-10 18:26 cat.Functor maps non-free domains and callable diagram indexings; op.Category.Equation compares up to quotient
- [ ] discopy.grothendieck: Ob, Category, Contravariant, Grothendieck, Simple and simple with testable enrollment
- [ ] tests for covariant/contravariant Grothendieck, lenses vs discopy.lens, Myers' charts and strictness checks
- [ ] docs, doctests, proptest, next-checks and changelog fragment
