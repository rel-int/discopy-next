import DisCoLean.Hiley.LightCone
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Hiley's conformal Clifford algebra and twistors

Section 5.1 of B. J. Hiley, *Process, distinction, groupoids and Clifford algebras* (2011,
[arXiv:1211.2107](https://arxiv.org/abs/1211.2107)): the generators `β_A` of the conformal Clifford
algebra `C₂,₄` built from the Dirac and Pauli algebras, the translations `U(Δx) = 1 - Δx^μ P_μ` with
`P_μ = β_μ (β₄ - β₅) / 2`, and the bi-twistor at the origin.

The paper does not give the matrices of `γ_μ`, so the four equations (xiInpsi) it derives from
`(β_A ξ^A) Ψ = 0` are taken as printed, not derived.
-/

open Matrix Kronecker Complex

namespace DisCoLean.Hiley

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The signature `(+, -, -, -)` of the Dirac algebra. -/
def diracSign : Fin 4 → ℤ := ![1, -1, -1, -1]

/-- The generators `β_μ = 1 ⊗ γ_μ`, `β₄ = σ₁ ⊗ γ₅` and `β₅ = σ₁σ₃ ⊗ γ₅` of section 5.1. -/
def conformal (σ₁ σ₃ : Matrix m m R) (γ : Fin 4 → Matrix n n R) (γ₅ : Matrix n n R) :
    Fin 6 → Matrix (m × n) (m × n) R :=
  ![1 ⊗ₖ γ 0, 1 ⊗ₖ γ 1, 1 ⊗ₖ γ 2, 1 ⊗ₖ γ 3, σ₁ ⊗ₖ γ₅, (σ₁ * σ₃) ⊗ₖ γ₅]

/-- `γ₅ = γ₀ γ₁ γ₂ γ₃` squares to `-1` and anticommutes with every `γ_μ`. The more common
`γ₅ = i γ₀ γ₁ γ₂ γ₃` squares to `1`, which would exchange the signs of `β₄²` and `β₅²` below. -/
theorem gamma_five {A : Type*} [Ring A] (γ : Fin 4 → A)
    (hsq : ∀ μ, γ μ * γ μ = diracSign μ • 1) (hanti : ∀ μ ν, μ ≠ ν → γ ν * γ μ = -(γ μ * γ ν)) :
    γ 0 * γ 1 * γ 2 * γ 3 * (γ 0 * γ 1 * γ 2 * γ 3) = -1 ∧
    ∀ μ, γ μ * (γ 0 * γ 1 * γ 2 * γ 3) = -(γ 0 * γ 1 * γ 2 * γ 3 * γ μ) := by
  have a10 (x : A) : γ 1 * (γ 0 * x) = -(γ 0 * (γ 1 * x)) := by
    rw [← mul_assoc, hanti 0 1 (by decide), neg_mul, mul_assoc]
  have a20 (x : A) : γ 2 * (γ 0 * x) = -(γ 0 * (γ 2 * x)) := by
    rw [← mul_assoc, hanti 0 2 (by decide), neg_mul, mul_assoc]
  have a21 (x : A) : γ 2 * (γ 1 * x) = -(γ 1 * (γ 2 * x)) := by
    rw [← mul_assoc, hanti 1 2 (by decide), neg_mul, mul_assoc]
  have a30 (x : A) : γ 3 * (γ 0 * x) = -(γ 0 * (γ 3 * x)) := by
    rw [← mul_assoc, hanti 0 3 (by decide), neg_mul, mul_assoc]
  have a31 (x : A) : γ 3 * (γ 1 * x) = -(γ 1 * (γ 3 * x)) := by
    rw [← mul_assoc, hanti 1 3 (by decide), neg_mul, mul_assoc]
  have a32 (x : A) : γ 3 * (γ 2 * x) = -(γ 2 * (γ 3 * x)) := by
    rw [← mul_assoc, hanti 2 3 (by decide), neg_mul, mul_assoc]
  have s0 (x : A) : γ 0 * (γ 0 * x) = x := by
    rw [← mul_assoc, hsq 0]; simp [diracSign]
  have s1 (x : A) : γ 1 * (γ 1 * x) = -x := by
    rw [← mul_assoc, hsq 1]; simp [diracSign]
  have s2 (x : A) : γ 2 * (γ 2 * x) = -x := by
    rw [← mul_assoc, hsq 2]; simp [diracSign]
  have s3 (x : A) : γ 3 * (γ 3 * x) = -x := by
    rw [← mul_assoc, hsq 3]; simp [diracSign]
  have norm (x y : A) (h : x * 1 = y * 1) : x = y := by simpa using h
  refine ⟨norm _ _ ?_, fun μ => norm _ _ ?_⟩
  · simp only [mul_assoc, a10, a20, a21, a30, a31, a32, s0, s1, s2, s3, neg_neg, neg_mul, mul_neg, mul_one]
    simpa [diracSign] using hsq 3
  · fin_cases μ <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_assoc,
      a10, a20, a21, a30, a31, a32, s0, s1, s2, s3, neg_neg, neg_mul, mul_neg]

/-- Section 5.1: from the Dirac algebra with `γ₅² = -1` and the Pauli relations of `σ₁` and `σ₃`,
the six `β_A` anticommute and have the squares `β₀² = 1`, `βᵢ² = -1`, `β₄² = -1` and `β₅² = 1` the
paper prints, the signature `(+, -, -, -, -, +)` of `C₂,₄`. -/
theorem conformal_clifford (σ₁ σ₃ : Matrix m m R) (γ : Fin 4 → Matrix n n R) (γ₅ : Matrix n n R)
    (h₁ : σ₁ * σ₁ = 1) (h₃ : σ₃ * σ₃ = 1) (h₁₃ : σ₃ * σ₁ = -(σ₁ * σ₃))
    (hsq : ∀ μ, γ μ * γ μ = diracSign μ • 1) (hanti : ∀ μ ν, μ ≠ ν → γ ν * γ μ = -(γ μ * γ ν))
    (h₅ : γ₅ * γ₅ = -1) (h₅μ : ∀ μ, γ μ * γ₅ = -(γ₅ * γ μ)) :
    let β := conformal σ₁ σ₃ γ γ₅
    (∀ A B, A ≠ B → β B * β A = -(β A * β B)) ∧ (∀ μ : Fin 4, β μ.castSucc.castSucc *
      β μ.castSucc.castSucc = diracSign μ • 1) ∧ β 4 * β 4 = -1 ∧ β 5 * β 5 = 1 := by
  have kneg (X : Matrix m m R) (Y : Matrix n n R) :
      X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by ext; simp [kroneckerMap_apply]
  have negk (X : Matrix m m R) (Y : Matrix n n R) :
      (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by ext; simp [kroneckerMap_apply]
  have s₃₁ : σ₁ * σ₃ * σ₁ = -σ₃ := by
    rw [mul_assoc, ← neg_neg (σ₃ * σ₁), h₁₃, neg_neg, mul_neg, ← mul_assoc, h₁, one_mul]
  have s₁₃ : σ₁ * σ₃ * (σ₁ * σ₃) = -1 := by rw [← mul_assoc, s₃₁, neg_mul, h₃]
  have s₁₁₃ : σ₁ * (σ₁ * σ₃) = σ₃ := by rw [← mul_assoc, h₁, one_mul]
  have fin1 (X X' : Matrix m m R) (Y Y' : Matrix n n R) (hX : X * X' = X' * X)
      (hY : Y * Y' = -(Y' * Y)) : X ⊗ₖ Y * (X' ⊗ₖ Y') = -(X' ⊗ₖ Y' * (X ⊗ₖ Y)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hX, hY, kneg]
  have fin2 (X X' : Matrix m m R) (Y Y' : Matrix n n R) (hX : X * X' = -(X' * X))
      (hY : Y * Y' = Y' * Y) : X ⊗ₖ Y * (X' ⊗ₖ Y') = -(X' ⊗ₖ Y' * (X ⊗ₖ Y)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hX, hY, negk]
  have h₅μ' (μ : Fin 4) : γ₅ * γ μ = -(γ μ * γ₅) := by rw [h₅μ, neg_neg]
  have h₄₅ : σ₁ * σ₃ * σ₁ = -(σ₁ * (σ₁ * σ₃)) := by rw [s₃₁, s₁₁₃]
  have h₅₄ : σ₁ * (σ₁ * σ₃) = -(σ₁ * σ₃ * σ₁) := by rw [h₄₅, neg_neg]
  intro β
  refine ⟨fun A B hAB => ?_, fun μ => ?_, ?_, ?_⟩
  · fin_cases A <;> fin_cases B <;> simp at hAB <;>
      simp only [β, conformal, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;>
      first
      | exact fin1 _ _ _ _ (by simp) (hanti _ _ (by decide))
      | exact fin1 _ _ _ _ (by simp) (h₅μ _)
      | exact fin1 _ _ _ _ (by simp) (h₅μ' _)
      | exact fin2 _ _ _ _ h₄₅ rfl
      | exact fin2 _ _ _ _ h₅₄ rfl
  · fin_cases μ <;>
      simp only [β, conformal, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] <;>
      rw [← mul_kronecker_mul, hsq, mul_one, kronecker_smul, one_kronecker_one]
  · simp only [β, conformal, Fin.isValue, Matrix.cons_val]
    rw [← mul_kronecker_mul, h₁, h₅, kneg, one_kronecker_one]
  · simp only [β, conformal, Fin.isValue, Matrix.cons_val]
    rw [← mul_kronecker_mul, s₁₃, h₅, kneg, negk, neg_neg, one_kronecker_one]

section Translation

variable {A : Type*} [Ring A] [Algebra ℝ A] (b : Fin 4 → A) (b₄ b₅ : A)

/-- The generator of translations `P_μ = β_μ (β₄ - β₅) / 2`. -/
noncomputable def momentum (μ : Fin 4) : A := (1 / 2 : ℝ) • (b μ * (b₄ - b₅))

/-- The translation `U(Δx) = 1 - Δx^μ P_μ`. -/
noncomputable def translation (Δx : Fin 4 → ℝ) : A := 1 - ∑ μ, Δx μ • momentum b b₄ b₅ μ

variable {b b₄ b₅}

/-- Because `(β₄ - β₅)² = 0`, every product of two `P_μ` vanishes. -/
theorem momentum_mul (h₄ : b₄ * b₄ = -1) (h₅ : b₅ * b₅ = 1) (h₄₅ : b₅ * b₄ = -(b₄ * b₅))
    (hμ₄ : ∀ μ, b μ * b₄ = -(b₄ * b μ)) (hμ₅ : ∀ μ, b μ * b₅ = -(b₅ * b μ)) (μ ν : Fin 4) :
    momentum b b₄ b₅ μ * momentum b b₄ b₅ ν = 0 := by
  have sq : (b₄ - b₅) * (b₄ - b₅) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, h₄, h₅, h₄₅]; abel
  have comm : (b₄ - b₅) * b ν = -(b ν * (b₄ - b₅)) := by
    rw [sub_mul, mul_sub, hμ₄, hμ₅]; abel
  simp only [momentum, smul_mul_smul_comm]
  rw [mul_assoc, ← mul_assoc (b₄ - b₅), comm, neg_mul, mul_assoc, sq]; simp

/-- The translations of section 5.1 are exact: `U(Δx) U(Δy) = U(Δx + Δy)`, so they form a group. -/
theorem translation_add (h₄ : b₄ * b₄ = -1) (h₅ : b₅ * b₅ = 1) (h₄₅ : b₅ * b₄ = -(b₄ * b₅))
    (hμ₄ : ∀ μ, b μ * b₄ = -(b₄ * b μ)) (hμ₅ : ∀ μ, b μ * b₅ = -(b₅ * b μ)) (Δx Δy : Fin 4 → ℝ) :
    translation b b₄ b₅ Δx * translation b b₄ b₅ Δy = translation b b₄ b₅ (Δx + Δy) ∧
    translation b b₄ b₅ Δx * translation b b₄ b₅ (-Δx) = 1 := by
  have prod (Δx Δy : Fin 4 → ℝ) :
      translation b b₄ b₅ Δx * translation b b₄ b₅ Δy = translation b b₄ b₅ (Δx + Δy) := by
    have z : (∑ μ, Δx μ • momentum b b₄ b₅ μ) * (∑ μ, Δy μ • momentum b b₄ b₅ μ) = 0 := by
      simp [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
        momentum_mul h₄ h₅ h₄₅ hμ₄ hμ₅]
    simp only [translation, sub_mul, mul_sub, one_mul, mul_one, z, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  refine ⟨prod Δx Δy, ?_⟩
  rw [prod, add_neg_cancel]; simp [translation]

end Translation

/-- The matrix `ξ⁰ ± σᵢ ξⁱ`. -/
def pauliPoint (s : ℂ) (ξ : Fin 6 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ξ 0 • 1 + s • (ξ 1 • σ₁ + ξ 2 • σ₂ + ξ 3 • σ₃)

/-- Section 5.1: at the origin, `ξ⁰ = ξⁱ = 0` and `ξ⁴ + ξ⁵ ≠ 0`, the first and third equations of
(xiInpsi), as printed, force `ψ_{λ₂} = ψ_{ρ₂} = 0`: the bi-twistor at the origin is
`(ψ_{λ₁}, 0, ψ_{ρ₁}, 0)`. Only these two printed equations are assumed: neither their derivation from
`(β_A ξ^A) Ψ = 0` nor the action of `U(Δx)` on the bi-twistor is checked. -/
theorem twistor_origin (ξ : Fin 6 → ℂ) (ψl₁ ψl₂ ψr₁ ψr₂ : Fin 2 → ℂ)
    (h₀ : ∀ i : Fin 4, ξ i.castSucc.castSucc = 0) (h₄₅ : ξ 4 + ξ 5 ≠ 0)
    (first : (ξ 4 + ξ 5) • ψl₂ = -I • (pauliPoint (-1) ξ *ᵥ ψr₁))
    (third : (ξ 4 + ξ 5) • ψr₂ = I • (pauliPoint 1 ξ *ᵥ ψl₁)) :
    ψl₂ = 0 ∧ ψr₂ = 0 := by
  have zero (s : ℂ) : pauliPoint s ξ = 0 := by
    have := h₀ 0; have := h₀ 1; have := h₀ 2; have := h₀ 3
    simp_all [pauliPoint]
  rw [zero, Matrix.zero_mulVec, smul_zero] at first third
  exact ⟨(smul_eq_zero.1 first).resolve_left h₄₅, (smul_eq_zero.1 third).resolve_left h₄₅⟩

end DisCoLean.Hiley
