# TODO

> wait sorry if that wasn't clear: we should get rid of DaggerCategory from the abc, i.e. every Category is already equipped with a wide dagger subcategory by default

> This means we also need to add missing axioms, e.g. dagger is a monoidal functor, braid and twist are unitary, pivotal cups and caps are dagger of each other (not rigid!) and same for spiders

> the subcategory is designated by a boolean attribute has_dagger

(toumix, Amp thread T-01a27a37-e23e-754a-8e48-c8178cc132cf, 2026-12-18; split off #1256 by toumix's choice there, the design of #1211)

Stacked on #1256 until it merges.

- [x] `abc.Category`: the designated wide dagger subcategory, marked by the arrow attribute `has_dagger`, the identities by default, with `dagger()` and `is_unitary`; the classmethod `has_dagger()` gives way to it and its callers check the image arrow instead
- [x] `testable`: the sorts `Dagger[C1, A, B]` (arrows with `has_dagger`) and `Unitary[C1, A, B]`, drawn by the category, compiled by `discopy.lean` to the hypotheses `cat.has_dagger f` and `cat.is_unitary f`
- [x] fold `dagger_involution`, `dagger_contravariance` into `Category` and `dagger_monoidality` into `MonoidalCategory`, with `dagger_unit`; remove `DaggerCategory` and `DaggerMonoidalCategory`; `Groupoid`: every arrow unitary
- [x] `Category.Functor` preserves the designated dagger: `map_dagger` on arrows with `has_dagger`, in Python and `ABC.lean`
- [x] `CMonCategory` extends `Category`, `CMonMonoidalCategory` extends it and `MonoidalCategory`
- [x] new laws `braid_unitarity`, `twist_unitarity`, `cup_dagger`, `spider_dagger`, each with matrix cells; a law that fails is reported with its counterexample, not weakened
- [x] Lean statements where the compiler reaches (category, monoidal, braided); report the levels it does not (balanced, pivotal, hypergraph)
- [ ] regenerate `ABC.lean`, ADR, changelog, full CI with proptest and lean, list every removed or renamed public name for toumix
- [x] (toumix) equality of braided, balanced and ribbon diagrams up to the braid group in each run of braids, Garside normal form, never drawn
- [x] report crossing counts and cost of the normal form, and the remaining counterexamples
- [x] the matrix over `Dagger`: a box with args (bubble, feedback, head, tail) has a dagger when its args do, a one-sided hypergraph when it is monogamous; the `failing(...HAS_NO_DAGGER)` declarations go, their laws hold over the premise
- [x] (toumix) keep `dagger_subcategory`
- [ ] (toumix) move `braid_normal_form` and `read_braids` to a `Braid` class as `normal_form` and `from_diagram`: blocked, `braided.Braid` is already the box of one crossing, inherited by `symmetric.Swap` and the braids of balanced, ribbon, traced and feedback, and `BraidWord.normal_form` already exists; awaiting toumix's choice of name
