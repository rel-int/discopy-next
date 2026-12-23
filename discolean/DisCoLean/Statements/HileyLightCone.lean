import DisCoLean.Hiley.LightCone

/-! # Hiley's light cones

Sections 2.2 and 4 of *Process, distinction, groupoids and Clifford algebras* (2011): the main
statements of `DisCoLean.Hiley.LightCone`, restated. None of them uses the brackets `[Pᵢ Pⱼ]` of the
Pauli algebra, so none depends on the sign that section 2.3 leaves to choose. -/

open DisCoLean.Hiley Matrix

namespace DisCoLean.Statements.Hiley

/-- Section 2.2: a boost scales one light ray by `k` and the other by `k⁻¹`. -/
theorem k_calculus {A : Type*} [Ring A] [Algebra ℝ A] {e₀ e₁ : A} (h₀ : e₀ * e₀ = 1)
    (h₁ : e₁ * e₁ = -1) (h : e₁ * e₀ = -(e₀ * e₁)) (l : ℝ) :
    boost e₀ e₁ (-l) * (e₀ + e₁) * boost e₀ e₁ l = (kFactor (Real.tanh l))⁻¹ • (e₀ + e₁) ∧
    boost e₀ e₁ (-l) * (e₀ - e₁) * boost e₀ e₁ l = kFactor (Real.tanh l) • (e₀ - e₁) :=
  ⟨(boost_light_rays h₀ h₁ h l).1, (boost_light_rays h₀ h₁ h l).2.1⟩

/-- Section 4.4: the Hopf map sends the even Pauli algebra into the future light cone: `v₀` is a sum
of squares. Surjectivity is not asserted. -/
theorem hopf_light_cone (g : Fin 4 → ℝ) :
    evenSpinor g * (1 + σ₃) * (evenSpinor g)ᴴ = pauliVector (hopfVector g) ∧
    hopfVector g 0 ^ 2 = hopfVector g 1 ^ 2 + hopfVector g 2 ^ 2 + hopfVector g 3 ^ 2 ∧
    0 ≤ hopfVector g 0 :=
  ⟨(hopf g).1, (hopf g).2, by simp [hopfVector]; positivity⟩

/-- Section 4.5: each `Λ ∈ SL(2, ℂ)` carries Penrose's matrix of a point to that of a point with
the same Minkowski square. This is pointwise; it does not state a group action. -/
theorem sl2c_lorentz (Λ : Matrix (Fin 2) (Fin 2) ℂ) (h : Λ.det = 1) (x : Fin 4 → ℝ) :
    ∃ x' : Fin 4 → ℝ, penrose x' = Λ * penrose x * Λᴴ ∧ minkowski x' x' = minkowski x x ∧
      penroseBar x' = (Λᴴ)⁻¹ * penroseBar x * Λ⁻¹ :=
  lorentz_action Λ h x

/-- Section 4.6: the future cone moves by `Λ₁ = 1 + ε M`, the past cone by `1 - ε M†`, with the
same `ω`. -/
theorem cones (M : Matrix (Fin 2) (Fin 2) ℂ) (htr : M.trace = 0) (ψ φ : Fin 2 → ℂ) :
    variation ψ (M *ᵥ ψ) = omega M *ᵥ ray ψ ∧ pastVariation φ ((-Mᴴ) *ᵥ φ) = omega M *ᵥ pastRay φ :=
  ⟨future_cone M htr ψ, past_cone M htr φ⟩

end DisCoLean.Statements.Hiley
