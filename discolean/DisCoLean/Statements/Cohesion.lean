import DisCoLean.Cohesion

/-! # Axiomatic cohesion

The numbered statements of Lawvere, *Axiomatic cohesion* (2007) that the definitions of
`DisCoLean.Cohesion` reach, and `flat_eq` of the nLab dictionary of Hegel's *Logic*
(rel-int/wiki#293) as their corollary. Theorems 1 and 2, Propositions 4 to 6 and Definition 6 are
not stated: they need the Hurewicz category, a topos's injectives and its subtoposes. -/

open CategoryTheory DisCoLean.Cohesion

namespace DisCoLean.Statements.Cohesion

/-- Proposition 1: a quality type has a central idempotent whose fixed objects are the subcategory
and which the adjunction maps split. -/
theorem quality_idempotent {S F : Type*} [Category S] [Category F] {q : S ⥤ F} [q.Full]
    [q.Faithful] (Q : QualityType q) : ∃ θ : 𝟭 F ⟶ 𝟭 F, IsCentralIdempotent θ ∧
      (∀ Y, θ.app Y = 𝟙 Y ↔ q.essImage Y) ∧
      ∀ Y, ∃ (r : Y ⟶ q.obj (Q.L.obj Y)) (s : q.obj (Q.L.obj Y) ⟶ Y), r ≫ s = θ.app Y ∧
        s ≫ r = 𝟙 _ :=
  Q.exists_centralIdempotent

/-- Proposition 2: with a separating family of objects without idempotents, a quality type is an
equivalence. -/
theorem quality_equivalence {S F : Type*} [Category S] [Category F] {q : S ⥤ F} [q.Full]
    [q.Faithful] (Q : QualityType q) (P : F → Prop)
    (separating : ∀ {X Y : F} (f g : X ⟶ Y), (∀ A, P A → ∀ x : A ⟶ X, x ≫ f = x ≫ g) → f = g)
    (rigid : ∀ A, P A → ∀ e : A ⟶ A, e ≫ e = e → e = 𝟙 A) : q.IsEquivalence :=
  Q.isEquivalence P separating rigid

/-- Proposition 3: sufficiently cohesive and a quality type makes every object of `S` subterminal. -/
theorem inconsistent {E S : Type*} [Category E] [Category S] [CartesianMonoidalCategory E]
    [MonoidalClosed E] [CartesianMonoidalCategory S] [MonoidalClosed S] (p : AdjointString E S)
    (hs : p.SufficientlyCohesive) (hq : p.IsQualityType) {Z B : S} (f g : Z ⟶ B) : f = g :=
  p.subterminal_of_sufficientlyCohesive hs hq f g

/-- Proposition 3 as printed, over an extensive base: `S` is inconsistent, `1` is initial. -/
theorem inconsistent_extensive {E S : Type*} [Category E] [Category S] [CartesianMonoidalCategory E]
    [MonoidalClosed E] [CartesianMonoidalCategory S] [MonoidalClosed S] [FinitaryExtensive S]
    (p : AdjointString E S) (hs : p.SufficientlyCohesive) (hq : p.IsQualityType) :
    Nonempty (Limits.IsInitial (Limits.terminal S)) :=
  p.inconsistent_of_sufficientlyCohesive hs hq

/-- After Definition 2: the Nullstellensatz holds iff `p^* ⟶ p^!` is mono. -/
theorem nullstellensatz {E S : Type*} [Category E] [Category S] (p : AdjointString E S) :
    p.Nullstellensatz ↔ ∀ X, Mono (p.string.rightTriple.leftToRight.app X) :=
  p.nullstellensatz_iff_mono

/-- `flat_eq` of rel-int/wiki#293, a corollary of `Modality.flat_eq_of_booleanAlgebra`. -/
theorem flat_eq {B : Type*} [BooleanAlgebra B] {l g r : B → B} (lg : GaloisConnection l g)
    (gr : GaloisConnection g r) (counit : ∀ p, g p ≤ p) (p : B) : g p = p :=
  DisCoLean.Cohesion.flat_eq lg gr counit p

/-- `infinitesimal_eq` of rel-int/wiki#293. -/
theorem infinitesimal_eq {B : Type*} [BooleanAlgebra B] {l g r : B → B}
    (lg : GaloisConnection l g) (gr : GaloisConnection g r) (unit : ∀ p, p ≤ g p) (p : B) :
    g p = p :=
  DisCoLean.Cohesion.infinitesimal_eq lg gr unit p

end DisCoLean.Statements.Cohesion
