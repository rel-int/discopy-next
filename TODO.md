# TODO

> wait sorry if that wasn't clear: we should get rid of DaggerCategory from the abc, i.e. every Category is already equipped with a wide dagger subcategory by default

(toumix, Amp thread T-01a27a37-e23e-754a-8e48-c8178cc132cf, 2026-12-18 12:23 UTC)

Relayed with it from the same thread, as toumix's additions: the dagger axioms of each level, in `abc` and `ABC.lean`: monoidal (the dagger is a strict monoidal functor), braided and balanced (braids and twists are unitary), pivotal (cups and caps are each other's dagger, not rigid ones), hypergraph (`Spider(m, n)† = Spider(n, m)`); a law that fails is reported with a counterexample, not weakened.

## Blockers

- [ ] #1211 records that putting the designated dagger on `abc.Category` waits for Joseph's go-ahead: toumix to confirm this request overrides it
- [ ] split: land #1256 as approved and reviewed (`CMonCategory` under `DaggerCategory`), do this rework as #1211's own pull request, or fold it in here (default: split, as it touches some 54 files, `testable` and the Lean compiler, past the thousand-line line of CONTRIBUTING.md)

## Plan

- [ ] `abc.Category`: a designated wide dagger subcategory, the identities by default: `dagger()` returns an identity and raises on any other arrow, `is_daggerable` and `is_unitary` on arrows, `has_dagger()` moves up
- [ ] `testable`: a sort `Dag[C1, A, B]` of daggerable arrows, drawn by the category, compiled by `discopy.lean` to a hypothesis `cat.daggerable f`, and `Unitary[C1, A, B]` likewise, so that a law quantifies over the designated subcategory instead of each category declaring it failing
- [ ] fold `dagger_involution` and `dagger_contravariance` into `Category` and `dagger_monoidality` into `MonoidalCategory`, with a new `dagger_unit`, remove `DaggerCategory` and `DaggerMonoidalCategory` (54 files import them), `Groupoid`: every arrow unitary
- [ ] `Category.Functor` preserves the designated dagger: `map_dagger` on daggerable arrows, in Python and in `ABC.lean`
- [ ] `CMonCategory` extends `Category`; `CMonMonoidalCategory` stays, as the join `structure_of` needs with `MonoidalCategory`
- [ ] new laws: `braid_unitarity`, `twist_unitarity`, `cup_dagger`, `spider_dagger`, replacing `atomic_inverse_braid` and `atomic_inverse_twist` per #1211
- [ ] Lean: braided compiles today, balanced, pivotal and hypergraph do not (`ob is not declared`, the length and slices of a symbol), so their laws get Lean statements only once the compiler handles those
- [ ] regenerate `ABC.lean`, update the ADR, full CI with proptest and lean, list every removed or renamed public name for toumix

## What the laws do today

Probed on the free categories of this branch:

- monoidal: `(f @ g)† == f† @ g†` is false under `==`, as `monoidal.Diagram` already declares `dagger_monoidality` failing (no planar normal form); `id(Ty())† == id(Ty())` holds
- braided, balanced, ribbon: `braid >> braid† == id` and `twist >> twist† == id` are false under their `Equation`, which has no normal form; they hold in symmetric and compact
- pivotal, ribbon, compact: `Cup(A, A.r)† == Cap(A, A.r)` and back hold; rigid raises, as it should
- frobenius: `Spider(m, n)† == Spider(n, m)` holds for every pair tried
