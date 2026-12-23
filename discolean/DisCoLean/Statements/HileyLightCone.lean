import DisCoLean.Hiley.LightCone
import DisCoLean.Hiley.Twistor

/-! # Hiley's light cones

Sections 2.2, 4 and 5 of *Process, distinction, groupoids and Clifford algebras* (2011): the main
statements of `DisCoLean.Hiley.LightCone` and `DisCoLean.Hiley.Twistor`, restated. None of them uses the brackets `[Pᵢ Pⱼ]` of the
Pauli algebra, so none depends on the sign that section 2.3 leaves to choose. -/

open DisCoLean.Hiley Matrix Kronecker Complex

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

/-- Section 5.1: from the Dirac algebra with `γ₅² = -1` and the Pauli relations of `σ₁` and `σ₃`,
the six `β_A` anticommute with the squares the paper prints, the signature of `C₂,₄`. -/
theorem conformal {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (σ₁ σ₃ : Matrix m m R) (γ : Fin 4 → Matrix n n R) (γ₅ : Matrix n n R)
    (h₁ : σ₁ * σ₁ = 1) (h₃ : σ₃ * σ₃ = 1) (h₁₃ : σ₃ * σ₁ = -(σ₁ * σ₃))
    (hsq : ∀ μ, γ μ * γ μ = diracSign μ • 1) (hanti : ∀ μ ν, μ ≠ ν → γ ν * γ μ = -(γ μ * γ ν))
    (h₅ : γ₅ * γ₅ = -1) (h₅μ : ∀ μ, γ μ * γ₅ = -(γ₅ * γ μ)) :
    let β := DisCoLean.Hiley.conformal σ₁ σ₃ γ γ₅
    (∀ A B, A ≠ B → β B * β A = -(β A * β B)) ∧ (∀ μ : Fin 4, β μ.castSucc.castSucc *
      β μ.castSucc.castSucc = diracSign μ • 1) ∧ β 4 * β 4 = -1 ∧ β 5 * β 5 = 1 :=
  conformal_clifford σ₁ σ₃ γ γ₅ h₁ h₃ h₁₃ hsq hanti h₅ h₅μ

/-- Section 5.1: the translations `U(Δx) = 1 - Δx^μ P_μ` form a group. -/
theorem translations {A : Type*} [Ring A] [Algebra ℝ A] {b : Fin 4 → A} {b₄ b₅ : A}
    (h₄ : b₄ * b₄ = -1) (h₅ : b₅ * b₅ = 1) (h₄₅ : b₅ * b₄ = -(b₄ * b₅))
    (hμ₄ : ∀ μ, b μ * b₄ = -(b₄ * b μ)) (hμ₅ : ∀ μ, b μ * b₅ = -(b₅ * b μ)) (Δx Δy : Fin 4 → ℝ) :
    translation b b₄ b₅ Δx * translation b b₄ b₅ Δy = translation b b₄ b₅ (Δx + Δy) ∧
    translation b b₄ b₅ Δx * translation b b₄ b₅ (-Δx) = 1 :=
  translation_add h₄ h₅ h₄₅ hμ₄ hμ₅ Δx Δy

/-- Section 5.1: assuming the first and third equations of (xiInpsi) as printed, the bi-twistor at
the origin is `(ψ_{λ₁}, 0, ψ_{ρ₁}, 0)`. -/
theorem bitwistor_origin (ξ : Fin 6 → ℂ) (ψl₁ ψl₂ ψr₁ ψr₂ : Fin 2 → ℂ)
    (h₀ : ∀ i : Fin 4, ξ i.castSucc.castSucc = 0) (h₄₅ : ξ 4 + ξ 5 ≠ 0)
    (first : (ξ 4 + ξ 5) • ψl₂ = -I • (pauliPoint (-1) ξ *ᵥ ψr₁))
    (third : (ξ 4 + ξ 5) • ψr₂ = I • (pauliPoint 1 ξ *ᵥ ψl₁)) :
    ψl₂ = 0 ∧ ψr₂ = 0 :=
  twistor_origin ξ ψl₁ ψl₂ ψr₁ ψr₂ h₀ h₄₅ first third

end DisCoLean.Statements.Hiley
