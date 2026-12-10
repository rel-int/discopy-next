> let's go lean first then discopy

Context: the Int of a feedback category composed by feedback, Hom((X⁺,X⁻),(Y⁺,Y⁻)) = C(X⁺ ⊗ ∂Y⁻, X⁻ ⊗ Y⁺), which toumix's compact semicategories were meant to axiomatise (next#982). Stacked on next#983 for its `Semicategory`.

- [x] Lean: symmetric feedback categories, a symmetry the delay preserves, and the feedback over a memory in the middle with its laws (tightening, strength on both sides, two feedbacks commute)
- [x] Lean: the Int of a symmetric feedback category, composed by feedback, is a semicategory
- [x] Lean: the feedback category is its full subcategory on positive objects, with its identities; a negative morphism is a delayed one
- [ ] Lean: tensor, cup, cap, the feedback as a loop, and the delayed closure Hom(A ⊗ ∂⁺B, C) ≅ Hom(A, C ⊗ B*)
- [ ] Statements, README, changelog fragment, checks
- [ ] Python: the same construction in discopy, after the Lean
- [x] Lean: the cup, the cap, and the feedback of the feedback category as a composition of the Int with the cup
- [x] Lean: compact semicategories with no assumption on their objects (positive whiskerings, two bends, the loop); the Int is one, every one contains it fully and faithfully, and it is the free one
- [ ] Lean: a tensor on the morphisms of the Int, and the laws of the positive whiskerings (functorial, associative, unital), which AbstractCompact does not ask
- [x] Lean: drop the feedback of P from AbstractCompact, derive it from the bends and prove its laws; say which do not follow and whether the bends are dinatural (toumix: "derive feedback from bends! are these still dinatural transformations?")
- [WIP] @T-7ee1c600-b1f1-421f-81b6-4dd90f98bb27-2026-12-10 12:55 Lean: with negatives (toumix: "can we get dinaturality of cups and caps back if we assume not only a feedback category of positives but also a feedforward category of negatives?"): joining from the cup and the cap of a tensor in a CompactSemicategory, and the two definitions compared in the README
