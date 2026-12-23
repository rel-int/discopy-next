import DisCoLean.Lawvere

/-! # Lawvere's fixed point theorem, and the theorems of Cantor, Tarski and Gödel it gives

The numbered theorems of *Diagonal arguments and cartesian closed categories* (1969) but for
Remark 2.1 and Proposition 2.3. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DisCoLean.Lawvere

universe v u

namespace DisCoLean.Statements.Lawvere

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {A Y Ω : C}

/-- Theorem 1.1: if `A` maps weakly point-surjectively onto `Y ^ A`, then every endomorphism of
`Y` has a fixed point. -/
theorem fixed_point [Closed A] (g : A ⟶ (ihom A).obj Y) (hg : WeaklyPointSurjective g) :
    FixedPointProperty Y :=
  ((weaklyPointSurjective_iff g).1 hg).fixedPointProperty

/-- Corollary 1.2, Cantor's theorem: if an endomorphism of `Y` fixes no point, then no `A` maps
point-surjectively onto `Y ^ A`, or even weakly so. The second implies the first; the paper states
both. -/
theorem cantor (t : Y ⟶ Y) (ht : ∀ y : 𝟙_ C ⟶ Y, y ≫ t ≠ y) (A : C) [Closed A]
    (g : A ⟶ (ihom A).obj Y) : ¬PointSurjective g ∧ ¬WeaklyPointSurjective g :=
  have weak : ¬WeaklyPointSurjective g := fun hg =>
    let ⟨y, hy⟩ := fixed_point g hg t; ht y hy
  ⟨fun hg => weak hg.weakly, weak⟩

/-- Theorem 2.2: the same with finite products only. -/
theorem diagonal (A Y : C) :
    ¬((∃ g : A ⊗ A ⟶ Y, Represents g) ∧ ∃ t : Y ⟶ Y, ∀ y : 𝟙_ C ⟶ Y, y ≫ t ≠ y) :=
  fun ⟨⟨_, hg⟩, t, ht⟩ => let ⟨y, hy⟩ := hg.fixedPointProperty t; ht y hy

/-- Corollary 3.1: a theory in which satisfaction is definable is not consistent. -/
theorem satisfaction (h : SatisfactionDefinable A Ω) : ¬Consistent Ω :=
  let ⟨_, hsat⟩ := h
  fun consistent => consistent.not_fixedPointProperty hsat.fixedPointProperty

/-- Theorem 3.2, Tarski: in a consistent theory where substitution is definable, truth is not. -/
theorem tarski (Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop) (consistent : Consistent Ω)
    (hs : SubstitutionDefinable Γ) : ¬TruthDefinable Γ :=
  fun ht => satisfaction (hs.satisfaction ht) consistent

/-- Theorem 3.3, Gödel: a consistent theory where substitution is definable and provability
representable is not complete. -/
theorem godel (Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop) (true false : 𝟙_ C ⟶ Ω)
    (hs : SubstitutionDefinable Γ) (hp : ProvabilityRepresentable Γ true)
    (consistent : Consistent Ω) : ¬Complete true false :=
  fun complete => tarski Γ consistent hs (hp.truth complete)

/-- A joint witness for the abstract hypotheses of Theorem 3.3, in topological spaces. It is not the
category of a theory. -/
theorem godel_model : ∃ (A Ω : TopCat.{0}) (Γ : (𝟙_ _ ⟶ A) → (𝟙_ _ ⟶ Ω) → Prop)
    (true : 𝟙_ _ ⟶ Ω),
    SubstitutionDefinable Γ ∧ ProvabilityRepresentable Γ true ∧ Consistent Ω :=
  ⟨_, _, Model.Γ, _, Model.substitution, Model.provability, Model.consistent⟩

end DisCoLean.Statements.Lawvere
