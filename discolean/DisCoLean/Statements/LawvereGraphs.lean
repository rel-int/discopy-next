import DisCoLean.LawvereGraphs

/-! # Categories of spaces may not be generalised spaces

Propositions 2 and 3 of Lawvere (1986). Proposition 1, for sheaves on a space, is in
`DisCoLean.Statements.LawvereLocalic`. -/

open CategoryTheory Limits DisCoLean.LawvereGraphs

namespace DisCoLean.Statements.LawvereGraphs

/-- Proposition 2. -/
theorem graphs :
    (Axiom0 (lim : ReflexiveGraph ⥤ Type) ∧
      Axioms12 (Functor.const (SingleObj Δ₁)ᵒᵖ : Type ⥤ ReflexiveGraph)
        (Presheaf.classifier (SingleObj Δ₁)).Ω) ∧
    (¬Axiom0 (lim : IrreflexiveGraph ⥤ Type) ∧
      ¬Axiom1 (Functor.const WalkingParallelPairᵒᵖ : Type ⥤ IrreflexiveGraph)) :=
  ⟨reflexive_axioms, irreflexive_not_axioms⟩

/-- Proposition 2, the irreflexive half: neither Axiom 0 nor Axiom 1. -/
theorem irreflexive :
    ¬Axiom0 (lim : IrreflexiveGraph ⥤ Type) ∧
      ¬Axiom1 (Functor.const WalkingParallelPairᵒᵖ : Type ⥤ IrreflexiveGraph) :=
  irreflexive_not_axioms

/-- Proposition 2, stronger than printed: `lim` of irreflexive graphs has no right adjoint. -/
theorem irreflexive_no_codiscrete : ¬(lim : IrreflexiveGraph ⥤ Type).IsLeftAdjoint :=
  irreflexive_lim_not_isLeftAdjoint

/-- Proposition 3. -/
theorem partite :
    Nonempty ((DiscreteFibres (constLimAdj (J := (SingleObj Δ₁)ᵒᵖ) (C := Type)) L).FullSubcategory
      ≌ IrreflexiveGraph) := irreflexive_equiv_partite

end DisCoLean.Statements.LawvereGraphs
