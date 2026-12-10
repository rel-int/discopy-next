> In rel-int/discopy-next, add the action of the opposite on functors and transformations to `discopy/op.py`.
>
> Today `op.py` only has the classes `Category`, `Monoidal`, `Symmetric`, `Markov` and `Comarkov`, which wrap an arrow of the underlying category as `.inside` and reverse `then`. There is no `op.Functor` or `op.Transformation`, whereas `Para` in `discopy/para.py` already acts on a `cat.Functor` by returning `para.Functor(F)`. Follow that pattern.
>
> What toumix wants, as the first step towards a Grothendieck construction (lenses as the Grothendieck construction of the fibrewise opposite of an indexed category):
>
> - `op.Functor(F)`: for `F : C -> D`, a functor `op.Category[C] -> op.Category[D]` with the same objects, sending an op arrow `f` to the op arrow wrapping `F(f.inside)`. Check it actually evaluates on op arrows (they are wrappers, not `cat.Box`/`cat.Arrow`, so `cat.Functor.__call__` may not handle them as is).
> - `op.Transformation(α)`: for `α : F => G`, a transformation `Op(G) => Op(F)` with the same components, wrapped. The opposite is covariant on 1-cells and contravariant on 2-cells.
> - One entry point that acts on classes, functors and transformations, like `Para`, so that opposite is a 2-functor Cat -> Cat. Pick the name and API that fit the library's conventions (see `docs/adr`, especially the functor ADRs) and say what you chose.
> - Doctests for functoriality, `Op(F >> G) == Op(F) >> Op(G)` and identities, and involutivity of `Op(Op(F))` against `F`, plus a check that a `cat.Functor` with `dom=cat.Functor, cod=cat.Functor` can send a class to its opposite and a functor to `op.Functor`, i.e. the fibrewise opposite `F >> Op` of an indexed category works. If it doesn't, report what's missing rather than building the Grothendieck construction.
>
> Scope is only this; the Grothendieck construction comes later.

- [WIP] @T-b7777cd4-2026-12-10 17:47 op.Functor: the action of the opposite on a functor, evaluated on op arrows
- [WIP] @T-b7777cd4-2026-12-10 17:47 op.Transformation: the action on a transformation, contravariant
- [WIP] @T-b7777cd4-2026-12-10 17:47 Op: one entry point on classes, functors and transformations, involutive
- [WIP] @T-b7777cd4-2026-12-10 17:47 a cat.Functor on Cat sends a class and a functor by its maps, so that F >> Op works
- [WIP] @T-b7777cd4-2026-12-10 17:47 doctests, tests and a changelog fragment
