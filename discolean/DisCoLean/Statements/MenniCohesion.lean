import DisCoLean.MenniCohesion

/-! # Presheaf toposes over sets: Menni, Sections 4 and 7

Corollary 4.6 and Theorem 7.4 are proved modulo the direction of Proposition 4.5(1) that Menni
cites from [15]: that a representable with two distinct points makes the topos sufficiently
cohesive. It is the hypothesis `sufficient`. Proposition 7.3 and the exclusive half of 4.6 need no
hypothesis. -/

open CategoryTheory DisCoLean.Cohesion DisCoLean.MenniCohesion

namespace DisCoLean.Statements.MenniCohesion

variable {C : Type} [SmallCategory C]

/-- Menni's Corollary 4.6, the exclusive half: a presheaf topos over sets is not both a quality type
and sufficiently cohesive. -/
theorem menni_4_6_exclusive (p : AdjointString (Cᵒᵖ ⥤ Type) Type) :
    ¬(p.IsQualityType ∧ p.SufficientlyCohesive) := not_quality_and_sufficient p

/-- Menni's Corollary 4.6, modulo the direction of Proposition 4.5(1) cited from [15]: a
pre-cohesive presheaf topos over sets is either a quality type or sufficiently cohesive. -/
theorem menni_4_6 (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : Nonempty (p.disc ≅ Functor.const Cᵒᵖ)) (hp : p.IsPreCohesive)
    (sufficient : ∀ c : C, (∃ a b : p.points.obj (yoneda.obj c), a ≠ b) → p.SufficientlyCohesive) :
    p.IsQualityType ↔ ¬p.SufficientlyCohesive := quality_or_sufficient p hdisc hp sufficient

/-- Menni's Proposition 7.3: a sufficiently cohesive presheaf topos over sets does not satisfy
Continuity. -/
theorem menni_7_3 (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : Nonempty (p.disc ≅ Functor.const Cᵒᵖ)) :
    ¬(p.SufficientlyCohesive ∧ p.Continuity) := not_sufficient_and_continuity p hdisc.some

/-- Menni's Theorem 7.4, modulo the direction of Proposition 4.5(1) cited from [15]: a pre-cohesive
presheaf topos over sets satisfies Continuity iff it is a quality type. -/
theorem menni_7_4 (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : Nonempty (p.disc ≅ Functor.const Cᵒᵖ)) (hp : p.IsPreCohesive)
    (sufficient : ∀ c : C, (∃ a b : p.points.obj (yoneda.obj c), a ≠ b) → p.SufficientlyCohesive) :
    p.Continuity ↔ p.IsQualityType := continuity_iff_quality p hdisc hp sufficient

/-- The easy half of Theorem 7.4, for any adjoint string: a quality type satisfies Continuity. -/
theorem menni_7_4_quality {E S : Type 1} [Category.{0} E] [Category.{0} S]
    [CartesianMonoidalCategory E] [CartesianMonoidalCategory S] [MonoidalClosed E]
    [MonoidalClosed S] (p : AdjointString E S) [Limits.PreservesFiniteProducts p.pieces]
    (hq : p.IsQualityType) (X : E) (W : S) : IsIso (p.continuityMap X W) :=
  continuity_of_quality p hq X W

end DisCoLean.Statements.MenniCohesion
