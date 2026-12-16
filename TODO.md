> daydream6728, 2026-12-16:
>
> complete the code in this answer to https://ampcode.com/threads/T-01a1f9e8-19e0-7228-b518-f72bd9780e3c?at=m:M-035Fbm6eG05WExXEb8p0Hw:
>
> bifunctoriality only follows from whiskering with interchanging. In python there is a mechanism to mark an axiom as admissible, e.g. `bifunctoriality.admissible(reason="follows from whiskering and interchange")`. if instead of a string, you provide a method constructing the proof that it indeed is admissible:
> ```
> class MonoidalCategory[C0: ColouredMonoid, C1: "MonoidalCategory"](PremonoicalCategory[C0, C1]):
>     @PremonoidalCategory.bifunctoriality.admissible
>     Def bifunctoriality(self, ….) -> :
> ```
>
> do it the way it's done in lean
>
> Q3: yes [an admissible law's derivation and a derived step's `.proof` are one notion, the 3-cell from an instance to a rewrite of other laws]
> Q4: base yourself on amp/functor-rules (or one of toumix's branch?) with whom you will coordinate, then, send instructions to https://ampcode.com/threads/T-1bbc7c83-6b1e-4c31-b292-ffd36ddba52e to update the lean PR with the changes from this session (set PR target)
> Q6: all preserves cell, like #1099 does

- [WIP] @T-32431f77-59dc-4683-bb0d-b7293c14a387-2026-12-16 16:34 testable: Axiom.admissible(proof) and Axiom.derivation(*args), the 3-cell from an instance of the law to the rewrite its proof builds, proof a field of Declaration
- [ ] abc: MonoidalCategory proves left_whiskering, right_whiskering and tensor_whiskering from interchanging and unitality, as ExtrinsicMonoidalCategory does in Lean
- [ ] proptest: one derivation cell per admissible law, checked on every category
- [ ] Changelog fragment
