import DisCoLean.FunctorialSemantics.Theories

/-! # Algebraic theories

The numbered statements of Chapter II, section 1 of Lawvere's *Functorial semantics of algebraic
theories* (1963), but for the first half of Theorem 1.1 and Lemma 1.1, completeness and the
coproducts it needs. -/

open CategoryTheory Limits DisCoLean.FunctorialSemantics

universe u

namespace DisCoLean.Statements.FunctorialSemantics

/-- Proposition 1.1, first half: `({S₀}, C₁)` is complete and cocomplete, and the codomain
functor to `C₁` is left continuous. -/
theorem under_complete :
    HasLimits (Under S0.{u}) ∧ HasColimits (Under S0.{u}) ∧
      PreservesLimits (Under.forget S0.{u}) :=
  Theory.under_complete

/-- Proposition 1.1, second half: a binary coproduct of categories under `S₀` is their comeet over `S₀`. -/
theorem coproduct_comeet (A B : Under S0.{u}) :
    IsPushout A.hom B.hom (coprod.inl : A ⟶ A ⨿ B).right (coprod.inr : B ⟶ A ⨿ B).right :=
  Theory.under_coprod_isPushout A B

/-- Proposition 1.2: `0_A → 1_A` is a monomorphism, and a retract when there is a map
`1_A → 0_A`. -/
theorem zero_one (A : Theory.{u}) :
    Mono (A.incl.map (fromZero 1)) ∧
      (Nonempty (A.ob 1 ⟶ A.ob 0) → IsSplitMono (A.incl.map (fromZero 1))) :=
  ⟨A.mono_fromZero, fun ⟨x⟩ => A.isSplitMono_fromZero x⟩

/-- Page 63: the theory of equality, `S₀` itself, is initial. -/
theorem equality_initial : Nonempty (IsInitial Theory.equality.{u}) :=
  ⟨Theory.isInitialEquality⟩

/-- Proposition 1.3: a theory that identifies two distinct maps of `S₀` is inconsistent. -/
theorem inconsistent (A : Theory.{u}) {m n : ℕ} (σ τ : fin m ⟶ fin n) (hστ : σ ≠ τ)
    (h : A.incl.map σ = A.incl.map τ) : A.Inconsistent :=
  A.inconsistent_of_map_eq σ τ hστ h

/-- Proposition 1.4: a definable constant `θ` stays one after any unary `φ`, and `θφ = θ`. -/
theorem definable_constant (A : Theory.{u}) {θ : A.Operation 1} (hθ : A.IsDefinableConstant θ)
    (φ : A.Operation 1) : A.IsDefinableConstant (φ ≫ θ) ∧ θ ≫ φ = θ :=
  hθ.comp φ

/-- Proposition 1.5: either every definable constant is expressible, or none is. -/
theorem expressible_or_none (A : Theory.{u}) :
    Function.Bijective (fun x => (⟨A.express x, A.isDefinableConstant_express x⟩ :
      {θ // A.IsDefinableConstant θ})) ∨ IsEmpty (A.ob 1 ⟶ A.ob 0) :=
  A.express_bijective_or_isEmpty

/-- Theorem 1.1, the second half: neither `𝒯 → ({S₀}, C₁)` nor `𝒯 → C₁` is left continuous. -/
theorem not_left_continuous :
    ¬PreservesLimits IsAlgebraicTheory.{u}.ι ∧
      ¬PreservesLimits (IsAlgebraicTheory.{u}.ι ⋙ Under.forget S0) :=
  Theory.not_left_continuous

/-- Page 69: the quotient of a theory by a congruence relation. -/
theorem quotient {B : Theory.{u}} (R : Theory.Congruence B) :
    ∃ (Q : Theory.{u}) (η : B ⟶ Q), Theory.Identifies R.rel η ∧
      (∀ (D : Theory.{u}) (f : B ⟶ D), Theory.Identifies R.rel f → ∃! g : Q ⟶ D, η ≫ g = f) ∧
      η.hom.right.toFunctor.Full :=
  R.exists_quotient

/-- Lemma 1.2: the coequalizer of two maps of theories is the quotient by the congruence the pairs
`⟨φf, φg⟩` generate, which is exactly what it identifies. -/
theorem coequalizer {A B : Theory.{u}} (f g : A ⟶ B) :
    ∃ (Q : Theory.{u}) (η : B ⟶ Q) (w : f ≫ η = g ≫ η),
      Nonempty (IsColimit (Cofork.ofπ η w)) ∧
      ∀ n m θ θ', Theory.Generated f g n m θ θ' ↔ Theory.mapHom η θ = Theory.mapHom η θ' :=
  Theory.generated_coequalizer f g

end DisCoLean.Statements.FunctorialSemantics
