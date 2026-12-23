import DisCoLean.Hiley
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Hiley's light cones

The light-cone parts of B. J. Hiley, *Process, distinction, groupoids and Clifford algebras*
(2011, [arXiv:1211.2107](https://arxiv.org/abs/1211.2107)):

- section 2.2, the light rays `[P₀ T] ± [P₀ P]` and the boosts of the Clifford algebra `C₁,₁`, with
  the `k` of the k-calculus;
- section 4.3, the radar times `t₁ = t - x` and `t₂ = t + x`;
- section 4.4, the Hopf map from the even part of the Pauli algebra to the light cone and Penrose's
  matrix `X` of a light ray;
- section 4.5, `SL(2, ℂ)` acting on `X` and `X̄`;
- section 4.6, the infinitesimal Lorentz transformation of the future and the past light cone.

The Pauli algebra of sections 4.4 to 4.6 is the algebra of the Pauli matrices, the matrix
representation the paper itself uses there, in which the Clifford conjugate of an even element is
its conjugate transpose. These sections use the Clifford algebra `C₃,₀` with its generators `eᵢ`
and their products `eᵢⱼ = eᵢ eⱼ`; they never use the brackets `[Pᵢ Pⱼ]`, so they do not depend on
the sign of `[ab] • [bc]` that section 2.3 leaves to choose.
-/

open Complex Matrix ComplexConjugate

namespace DisCoLean.Hiley

noncomputable section

/-! ## Section 2.2: light rays in the algebra of process -/

/-- The metric of section 2.2: `[T T] = -1` at the temporal point `T = some 0`, and `1` at `P₀` and
the polar point `P = some 1`. -/
def lorentzMetric : Option (Fin 2) → ℝ := fun p => if p = some 0 then -1 else 1

/-- A process of section 2.2. -/
abbrev lp (p q : Option (Fin 2)) : Process lorentzMetric := process lorentzMetric p q

local notation "𝐓" => (some 0 : Option (Fin 2))
local notation "𝐏" => (some 1 : Option (Fin 2))

/-- Section 2.2: `[P₀ T]` is its own inverse, and the two quotients of `[P₀ P]` by it are `-[P T]`
and `[P T]`, as printed. -/
theorem velocity :
    lp none 𝐓 * lp none 𝐓 = 1 ∧
    lp none 𝐏 * lp none 𝐓 = -lp 𝐏 𝐓 ∧
    lp none 𝐓 * lp none 𝐏 = lp 𝐏 𝐓 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lp, process_sq]; simp [lorentzMetric]
  · rw [lp, process_none_mul]; simp [lorentzMetric]
  · rw [lp, process_none_mul, process_swap _ (by simp : (some 1 : Option (Fin 2)) ≠ some 0)]
    simp [lorentzMetric]

/-- Section 2.2 says both `[P₀ T] + [P₀ P]` and `[P₀ T] - [P₀ P]` are carried to themselves by
`[P T]`. The first is; the second is carried to its negative. -/
theorem light_rays :
    (lp none 𝐓 + lp none 𝐏) * lp 𝐏 𝐓 = lp none 𝐓 + lp none 𝐏 ∧
    (lp none 𝐓 - lp none 𝐏) * lp 𝐏 𝐓 =
      -(lp none 𝐓 - lp none 𝐏) ∧
    (lp none 𝐓 - lp none 𝐏) * lp 𝐏 𝐓 ≠ lp none 𝐓 - lp none 𝐏 := by
  have hT : lp none 𝐓 * lp 𝐏 𝐓 = lp none 𝐏 := by
    simp only [lp]
    rw [process_swap _ (by simp : (some 0 : Option (Fin 2)) ≠ some 1), mul_neg, process_mul]
    simp [lorentzMetric]
  have hP : lp none 𝐏 * lp 𝐏 𝐓 = lp none 𝐓 := by
    simp only [lp]
    rw [process_mul]; simp [lorentzMetric]
  have minus : (lp none 𝐓 - lp none 𝐏) * lp 𝐏 𝐓 = -(lp none 𝐓 - lp none 𝐏) := by
    rw [sub_mul, hT, hP, neg_sub]
  refine ⟨by rw [add_mul, hT, hP, add_comm], minus, fun h => ?_⟩
  rw [minus] at h
  have zero : lp none 𝐓 - lp none 𝐏 = 0 := by
    have : (2 : ℝ) • (lp none 𝐓 - lp none 𝐏) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨h₀, h₁, -⟩ := equivQuaternion_process (g := lorentzMetric) (by simp [lorentzMetric])
    (c₁ := 1) (c₂ := -1) (by simp [lorentzMetric]) (by simp [lorentzMetric])
  have := congrArg (fun x => (equivQuaternion (g := lorentzMetric) (by simp [lorentzMetric])
    (c₁ := 1) (c₂ := -1) (by simp [lorentzMetric]) (by simp [lorentzMetric]) x).imI) zero
  simp [lp, h₀, h₁] at this

section Boost

variable {A : Type*} [Ring A] [Algebra ℝ A] {e₀ e₁ : A}

/-- In `C₁,₁`, with `e₀² = 1` and `e₁² = -1`, the bivector `e₀ e₁` fixes one light ray and negates
the other. Section 2.2 names `[P T]` once `e₁₀` and once, by its table, `e₀ e₁`: either way exactly
one of `e₀ ± e₁` is carried to itself. -/
theorem light_rays_clifford (h₀ : e₀ * e₀ = 1) (h₁ : e₁ * e₁ = -1) (h : e₁ * e₀ = -(e₀ * e₁)) :
    (e₀ + e₁) * (e₀ * e₁) = e₀ + e₁ ∧ (e₀ - e₁) * (e₀ * e₁) = -(e₀ - e₁) := by
  have a : e₀ * (e₀ * e₁) = e₁ := by rw [← mul_assoc, h₀, one_mul]
  have b : e₁ * (e₀ * e₁) = e₀ := by rw [← mul_assoc, h, neg_mul, mul_assoc, h₁, mul_neg_one, neg_neg]
  constructor
  · rw [add_mul, a, b, add_comm]
  · rw [sub_mul, a, b, neg_sub]

variable (e₀ e₁) in
/-- The element `g⁺(λ) = cosh (λ/2) + e₀₁ sinh (λ/2)` of the Clifford group of section 2.2, where
the paper sets `e₀₁ = [P₀ P] • [P₀ T]⁻¹ = e₁ e₀`. Its `g⁻(λ)` is `boost e₀ e₁ (-λ)`. -/
def boost (l : ℝ) : A := Real.cosh (l / 2) • 1 + Real.sinh (l / 2) • (e₁ * e₀)

/-- The `k` of the k-calculus, `k(v) = √((1 + v) / (1 - v))`. -/
def kFactor (v : ℝ) : ℝ := √((1 + v) / (1 - v))

/-- The rapidity `λ` with `tanh λ = v` gives `k = e^λ`. -/
theorem kFactor_tanh (l : ℝ) : kFactor (Real.tanh l) = Real.exp l := by
  have hc : Real.cosh l ≠ 0 := (Real.cosh_pos l).ne'
  have : (1 + Real.tanh l) / (1 - Real.tanh l) = Real.exp l ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, one_add_div hc, one_sub_div hc, div_div_div_cancel_right₀ hc,
      Real.cosh_add_sinh, Real.cosh_sub_sinh, Real.exp_neg, div_inv_eq_mul, sq]
  rw [kFactor, this, Real.sqrt_sq (Real.exp_pos l).le]

theorem boost_neg (l : ℝ) :
    boost e₀ e₁ (-l) = Real.cosh (l / 2) • 1 - Real.sinh (l / 2) • (e₁ * e₀) := by
  rw [boost, neg_div, Real.cosh_neg, Real.sinh_neg, neg_smul, sub_eq_add_neg]

/-- A boost scales a vector `v` that `e₁ e₀` scales by `σ` on the left and `-σ` on the right. -/
theorem boost_conj {v : A} {σ : ℝ} (hl : e₁ * e₀ * v = σ • v) (hr : v * (e₁ * e₀) = -σ • v)
    (l : ℝ) : boost e₀ e₁ l * v * boost e₀ e₁ (-l) =
      (Real.cosh (l / 2) + σ * Real.sinh (l / 2)) ^ 2 • v := by
  rw [boost_neg, boost, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hl, smul_smul, ← add_smul,
    smul_mul_assoc, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hr, smul_smul, ← sub_smul,
    smul_smul]
  congr 1; ring

/-- `g⁻(λ)` inverts `g⁺(λ)`. -/
theorem boost_mul_boost_neg (h₀ : e₀ * e₀ = 1) (h₁ : e₁ * e₁ = -1) (h : e₁ * e₀ = -(e₀ * e₁))
    (l : ℝ) : boost e₀ e₁ l * boost e₀ e₁ (-l) = 1 := by
  have h' : e₀ * e₁ = -(e₁ * e₀) := by rw [h, neg_neg]
  have h' : e₀ * e₁ = -(e₁ * e₀) := by rw [h, neg_neg]
  have hB : e₁ * e₀ * (e₁ * e₀) = 1 := by
    calc e₁ * e₀ * (e₁ * e₀) = e₁ * (e₀ * e₁) * e₀ := by noncomm_ring
      _ = -(e₁ * e₁ * (e₀ * e₀)) := by rw [h']; noncomm_ring
      _ = 1 := by rw [h₁, h₀]; noncomm_ring
  have : (Real.cosh (l / 2) • (1 : A) + Real.sinh (l / 2) • (e₁ * e₀)) *
      (Real.cosh (l / 2) • 1 - Real.sinh (l / 2) • (e₁ * e₀)) =
      (Real.cosh (l / 2) ^ 2 - Real.sinh (l / 2) ^ 2) • 1 := by
    rw [add_mul, mul_sub, mul_sub]
    simp only [smul_mul_smul_comm, one_mul, mul_one, hB]
    module
  rw [boost_neg, boost, this, Real.cosh_sq_sub_sinh_sq, one_smul]

/-- Section 2.2: a boost of rapidity `λ` scales the light rays by `k` and `k⁻¹`. The paper prints
`g (e₀ + e₁) g⁻¹ = k⁻¹ (e₀ + e₁)` and `g (e₀ - e₁) g⁻¹ = k (e₀ - e₁)` for `g = g^±`: this is `g⁻`,
and `g⁺` exchanges the two. -/
theorem boost_light_rays (h₀ : e₀ * e₀ = 1) (h₁ : e₁ * e₁ = -1) (h : e₁ * e₀ = -(e₀ * e₁))
    (l : ℝ) :
    boost e₀ e₁ (-l) * (e₀ + e₁) * boost e₀ e₁ l = (kFactor (Real.tanh l))⁻¹ • (e₀ + e₁) ∧
    boost e₀ e₁ (-l) * (e₀ - e₁) * boost e₀ e₁ l = kFactor (Real.tanh l) • (e₀ - e₁) ∧
    boost e₀ e₁ l * (e₀ + e₁) * boost e₀ e₁ (-l) = kFactor (Real.tanh l) • (e₀ + e₁) ∧
    boost e₀ e₁ l * (e₀ - e₁) * boost e₀ e₁ (-l) = (kFactor (Real.tanh l))⁻¹ • (e₀ - e₁) := by
  have a : e₁ * e₀ * e₀ = e₁ := by rw [mul_assoc, h₀, mul_one]
  have b : e₁ * e₀ * e₁ = e₀ := by
    rw [mul_assoc, ← neg_neg (e₀ * e₁), ← h, mul_neg, ← mul_assoc, h₁, neg_mul, one_mul, neg_neg]
  have c : e₀ * (e₁ * e₀) = -e₁ := by rw [← mul_assoc, ← neg_neg (e₀ * e₁), ← h, neg_mul, mul_assoc, h₀, mul_one]
  have d : e₁ * (e₁ * e₀) = -e₀ := by rw [← mul_assoc, h₁, neg_mul, one_mul]
  have plus (l : ℝ) : boost e₀ e₁ l * (e₀ + e₁) * boost e₀ e₁ (-l) = Real.exp l • (e₀ + e₁) := by
    rw [boost_conj (σ := 1) (by rw [mul_add, a, b, one_smul, add_comm])
      (by rw [add_mul, c, d, neg_smul, one_smul, neg_add, add_comm]), one_mul, Real.cosh_add_sinh,
      ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (l / 2) = l by push_cast; ring]
  have minus (l : ℝ) : boost e₀ e₁ l * (e₀ - e₁) * boost e₀ e₁ (-l) = Real.exp (-l) • (e₀ - e₁) := by
    rw [boost_conj (σ := -1) (by rw [mul_sub, a, b, neg_smul, one_smul, neg_sub])
      (by rw [sub_mul, c, d, neg_neg, one_smul, sub_neg_eq_add, neg_add_eq_sub]), neg_one_mul,
      ← sub_eq_add_neg, Real.cosh_sub_sinh, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(l / 2) = -l by push_cast; ring]
  have p := plus (-l)
  have q := minus (-l)
  rw [neg_neg] at p q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p, kFactor_tanh, Real.exp_neg]
  · rw [q, kFactor_tanh]
  · rw [plus, kFactor_tanh]
  · rw [minus, kFactor_tanh, Real.exp_neg]

end Boost

/-- Section 4.3: radar sent at `t₁` and received at `t₂` after reflection at `(t, x)` gives
`t₁ = t - x` and `t₂ = t + x`; the transformation `t' ± x' = k^∓ (t ± x)` then gives the starting
relations of the k-calculus, `t₁' = k t₁` and `t₂ = k t₂'`. -/
theorem radar {k t x t' x' t₁ t₂ t₁' t₂' : ℝ} (hk : k ≠ 0)
    (h₁ : t₂ - t₁ = 2 * x) (h₂ : t₂ + t₁ = 2 * t) (h₁' : t₂' - t₁' = 2 * x') (h₂' : t₂' + t₁' = 2 * t')
    (hp : t' + x' = k⁻¹ * (t + x)) (hm : t' - x' = k * (t - x)) :
    t₁ = t - x ∧ t₂ = t + x ∧ t₁' = k * t₁ ∧ t₂ = k * t₂' := by
  have e₁ : t₁ = t - x := by linarith
  have e₂ : t₂ = t + x := by linarith
  refine ⟨e₁, e₂, by rw [e₁, ← hm]; linarith, ?_⟩
  rw [e₂, show t₂' = t' + x' by linarith, hp, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-! ## Section 4.4: the Hopf map and Penrose's matrix -/

/-- The Pauli matrices `σ₁`, `σ₂` and `σ₃`, the generators `e₁`, `e₂` and `e₃` of `C₃,₀`. -/
def σ₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- The second Pauli matrix. -/
def σ₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
/-- The third Pauli matrix. -/
def σ₃ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Pauli matrices are a representation of `C₃,₀`, fixed by the conjugate transpose, which is
therefore the reversion. -/
theorem pauli_matrices :
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧ σ₃ * σ₃ = 1 ∧ σ₂ * σ₁ = -(σ₁ * σ₂) ∧ σ₃ * σ₁ = -(σ₁ * σ₃) ∧
    σ₃ * σ₂ = -(σ₂ * σ₃) ∧ σ₁ᴴ = σ₁ ∧ σ₂ᴴ = σ₂ ∧ σ₃ᴴ = σ₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [σ₁, σ₂, σ₃, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The even element `ψ_L = g₀ + g₁ e₂₃ + g₂ e₃₁ + g₃ e₁₂` of section 4.4. -/
def evenSpinor (g : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g 0 : ℂ) • 1 + (g 1 : ℂ) • (σ₂ * σ₃) + (g 2 : ℂ) • (σ₃ * σ₁) + (g 3 : ℂ) • (σ₁ * σ₂)

/-- The components `v₀, …, v₃` the paper prints for `𝒱`, equation (Hopf). -/
def hopfVector (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2, 2 * (g 1 * g 3 - g 0 * g 2), 2 * (g 0 * g 1 + g 2 * g 3),
    g 0 ^ 2 - g 1 ^ 2 - g 2 ^ 2 + g 3 ^ 2]

/-- The vector `v₀ + v₁ e₁ + v₂ e₂ + v₃ e₃` of `C₃,₀`. -/
def pauliVector (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • 1 + (v 1 : ℂ) • σ₁ + (v 2 : ℂ) • σ₂ + (v 3 : ℂ) • σ₃

/-- Section 4.4: `ψ_L (1 + e₃) ψ̃_L = v₀ + v₁ e₁ + v₂ e₂ + v₃ e₃` with the printed `vᵢ`, and
`v₀² = v₁² + v₂² + v₃²`. -/
theorem hopf (g : Fin 4 → ℝ) :
    evenSpinor g * (1 + σ₃) * (evenSpinor g)ᴴ = pauliVector (hopfVector g) ∧
    hopfVector g 0 ^ 2 = hopfVector g 1 ^ 2 + hopfVector g 2 ^ 2 + hopfVector g 3 ^ 2 := by
  refine ⟨?_, by simp [hopfVector]; ring⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [evenSpinor, pauliVector, hopfVector, σ₁, σ₂, σ₃, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, sq] <;>
    apply Complex.ext <;> simp <;> ring

/-- The paper writes `𝒱 = Ψ_L Ψ_R = ψ_L (1 + e₃) ψ_R`, but with `Ψ_L = ψ_L ε`, `Ψ_R = ε ψ_R` and
`ε = (1 + e₃)/2`, `Ψ_L Ψ_R` is half of it. Here `ψ_R = ψ_L†`, the reversion of the even element
`ψ_L`; for an element that is not even, reversion and Clifford conjugation differ. -/
theorem density_half (ψ : Matrix (Fin 2) (Fin 2) ℂ) :
    (ψ * ((1 / 2 : ℂ) • (1 + σ₃))) * (((1 / 2 : ℂ) • (1 + σ₃)) * ψᴴ) =
      (1 / 2 : ℂ) • (ψ * (1 + σ₃) * ψᴴ) := by
  have hε : ((1 / 2 : ℂ) • (1 + σ₃)) * ((1 / 2 : ℂ) • (1 + σ₃)) = (1 / 2 : ℂ) • (1 + σ₃) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ₃, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [show ψ * ((1 / 2 : ℂ) • (1 + σ₃)) * ((1 / 2 : ℂ) • (1 + σ₃) * ψᴴ) =
    ψ * (((1 / 2 : ℂ) • (1 + σ₃)) * ((1 / 2 : ℂ) • (1 + σ₃))) * ψᴴ by simp only [Matrix.mul_assoc],
    hε, Matrix.mul_smul, Matrix.smul_mul]

/-- The form of `C₃,₁` after the paper's lift `1 ↦ e₀` with `e₀² = -1` and `eᵢ² = 1`. -/
def formDirac : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![-1, 1, 1, 1]

/-- Section 4.4: lifted to `C₃,₁`, the vector of the Hopf map is null, a light ray. -/
theorem hopf_null (g : Fin 4 → ℝ) :
    CliffordAlgebra.ι formDirac (hopfVector g) * CliffordAlgebra.ι formDirac (hopfVector g) = 0 := by
  rw [CliffordAlgebra.ι_sq_scalar]
  convert map_zero (algebraMap ℝ (CliffordAlgebra formDirac))
  simp [formDirac, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, hopfVector]
  ring

/-- Penrose's matrix of a point `x = (t, x, y, z)`, equation (Xtox). -/
def penrose (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 0 + x 3, x 1 - x 2 * I; x 1 + x 2 * I, x 0 - x 3]

/-- The dual matrix `X̄` of section 4.5. -/
def penroseBar (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 0 - x 3, -x 1 + x 2 * I; -x 1 - x 2 * I, x 0 + x 3]

/-- The Minkowski product with signature `(+, -, -, -)`. -/
def minkowski (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The point `(t, x, y, z)` the paper reads off a spinor `(ψ₁, ψ₂)`:
`t = |ψ₁|² + |ψ₂|²`, `x = ψ₁ψ₂* + ψ₁*ψ₂`, `y = i (ψ₁ψ₂* - ψ₁*ψ₂)` and `z = |ψ₁|² - |ψ₂|²`. -/
def ray (ψ : Fin 2 → ℂ) : Fin 4 → ℝ :=
  ![normSq (ψ 0) + normSq (ψ 1), (ψ 0 * conj (ψ 1) + conj (ψ 0) * ψ 1).re,
    (I * (ψ 0 * conj (ψ 1) - conj (ψ 0) * ψ 1)).re, normSq (ψ 0) - normSq (ψ 1)]

/-- Section 4.4: the point of a spinor has Penrose matrix `2 |ψ⟩⟨ψ|`, twice the density matrix the
paper compares it with, and it is a light ray. -/
theorem penrose_ray (ψ : Fin 2 → ℂ) :
    penrose (ray ψ) = (2 : ℂ) • vecMulVec ψ (star ψ) ∧ minkowski (ray ψ) (ray ψ) = 0 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [penrose, ray, vecMulVec_apply, normSq_apply] <;> apply Complex.ext <;> simp <;> ring
  · simp [minkowski, ray, normSq_apply]; ring

/-! ## Section 4.5: `SL(2, ℂ)` -/

/-- `det X = x²` with the Minkowski square. -/
theorem det_penrose (x : Fin 4 → ℝ) : (penrose x).det = minkowski x x := by
  rw [penrose, Matrix.det_fin_two_of]
  apply Complex.ext <;> simp [minkowski] <;> ring

/-- The vector `v₁ σ₁ + v₂ σ₂ + v₃ σ₃`. -/
def pauli3 (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • σ₁ + (v 1 : ℂ) • σ₂ + (v 2 : ℂ) • σ₃

/-- The spatial part of a point. -/
def spatial (x : Fin 4 → ℝ) : Fin 3 → ℝ := ![x 1, x 2, x 3]

/-- The four identities of section 4.5. The paper writes the bivector `𝐱 ∧ 𝐲` as `X(𝐱 ∧ 𝐲)`; here
it is `-i (𝐱 × 𝐲)·σ`, the reading under which the second and fourth identities agree. -/
theorem penrose_identities (x y : Fin 4 → ℝ) :
    penroseBar x * penrose y + penroseBar y * penrose x = (2 * minkowski x y : ℂ) • 1 ∧
    penroseBar x * penrose y - penroseBar y * penrose x =
      (2 : ℂ) • pauli3 (x 0 • spatial y - y 0 • spatial x) -
        (2 * I) • pauli3 (crossProduct (spatial x) (spatial y)) ∧
    penroseBar x * penrose x = (penrose x).det • 1 ∧
    penroseBar x * penrose y - penrose y * penroseBar x =
      -((2 * I) • pauli3 (crossProduct (spatial x) (spatial y))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [penrose, penroseBar, pauli3, spatial, minkowski, σ₁, σ₂, σ₃, Matrix.mul_apply,
        Fin.sum_univ_two, crossProduct, Matrix.det_fin_two_of] <;>
      apply Complex.ext <;> simp <;> ring

/-- The matrix `C` of section 4.5, with `C = -C⁻¹`. -/
def matC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Section 4.5: for `Λ ∈ SL(2, ℂ)`, `(Λ†)⁻¹ = C Λ* C⁻¹` is the printed matrix. -/
theorem conj_inverse (Λ : Matrix (Fin 2) (Fin 2) ℂ) (h : Λ.det = 1) :
    matC * matC = -1 ∧ matC * Λ.map conj * (-matC) = (Λᴴ)⁻¹ ∧
    (Λᴴ)⁻¹ = !![conj (Λ 1 1), -conj (Λ 1 0); -conj (Λ 0 1), conj (Λ 0 0)] := by
  have hc : conj (Λ 0 0) * conj (Λ 1 1) - conj (Λ 0 1) * conj (Λ 1 0) = 1 := by
    rw [Matrix.det_fin_two] at h
    simpa using congrArg conj h
  have inv : (Λᴴ)⁻¹ = !![conj (Λ 1 1), -conj (Λ 1 0); -conj (Λ 0 1), conj (Λ 0 0)] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      first | linear_combination hc | ring
  refine ⟨?_, ?_, inv⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matC, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Section 4.5: `Λ ∈ SL(2, ℂ)` acts on points by `X(Lx) = Λ X(x) Λ†`, a Lorentz transformation,
under which `X̄(Lx) = (Λ†)⁻¹ X̄(x) Λ⁻¹`. The paper first prints `X(x') = Λ X(x) Λ`, without the
dagger. -/
theorem lorentz_action (Λ : Matrix (Fin 2) (Fin 2) ℂ) (h : Λ.det = 1) (x : Fin 4 → ℝ) :
    ∃ x' : Fin 4 → ℝ, penrose x' = Λ * penrose x * Λᴴ ∧ minkowski x' x' = minkowski x x ∧
      penroseBar x' = (Λᴴ)⁻¹ * penroseBar x * Λ⁻¹ := by
  have bar (x : Fin 4 → ℝ) : penroseBar x = (penrose x).adjugate := by
    rw [Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [penrose, penroseBar] <;> ring
  have herm (x : Fin 4 → ℝ) : (penrose x)ᴴ = penrose x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [penrose, Matrix.conjTranspose_apply] <;> apply Complex.ext <;> simp
  set Y := Λ * penrose x * Λᴴ with hY
  have hH : Yᴴ = Y := by
    simp [hY, Matrix.conjTranspose_mul, herm, Matrix.mul_assoc]
  have e (i j : Fin 2) : conj (Y j i) = Y i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
  have h00 : (Y 0 0).im = 0 := Complex.conj_eq_iff_im.1 (e 0 0)
  have h11 : (Y 1 1).im = 0 := Complex.conj_eq_iff_im.1 (e 1 1)
  have h01 : Y 0 1 = conj (Y 1 0) := (e 0 1).symm
  have hx' : penrose ![((Y 0 0 + Y 1 1) / 2).re, (Y 1 0).re, (Y 1 0).im,
      ((Y 0 0 - Y 1 1) / 2).re] = Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [penrose] <;> try rw [h01]
    all_goals apply Complex.ext <;> simp [h00, h11] <;> ring
  have dΛ : Λᴴ.det = 1 := by rw [Matrix.det_conjTranspose, h, star_one]
  have inv (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) : A⁻¹ = A.adjugate := by
    simp [Matrix.inv_def, hA]
  refine ⟨_, hx', ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [← det_penrose, ← det_penrose, hx', hY, Matrix.det_mul, Matrix.det_mul, h, dΛ, one_mul,
      mul_one]
  · rw [bar, bar, hx', hY, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, inv _ h,
      inv _ dΛ, Matrix.mul_assoc]

/-! ## Section 4.6: the infinitesimal Lorentz transformation -/

/-- The first-order change of the point of `ψ` along `φ`: `ray (ψ + ε φ)` is
`ray ψ + ε • variation ψ φ + ε² • ray φ`, by `ray_add_smul`. -/
def variation (ψ φ : Fin 2 → ℂ) : Fin 4 → ℝ := ray (ψ + φ) - ray ψ - ray φ

theorem ray_add_smul (ψ φ : Fin 2 → ℂ) (ε : ℝ) :
    ray (ψ + (ε : ℂ) • φ) = ray ψ + ε • variation ψ φ + (ε ^ 2) • ray φ := by
  ext i; fin_cases i <;> simp [variation, ray, normSq_apply] <;> ring

/-- The coefficients `a₁, …, a₆` of equation (slilt), for `Λ₁ = 1 + ε M`. -/
def lorentzCoeff (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 6 → ℝ :=
  let α := M 0 0; let β := M 0 1; let γ := M 1 0; let δ := M 1 1
  ![(I * (-β + conj β - γ + conj γ) / 2).re, ((β + conj β - γ - conj γ) / 2).re,
    (I * (-α + conj α + δ - conj δ) / 2).re, ((-β - conj β - γ - conj γ) / 2).re,
    (I * (-β + conj β + γ - conj γ) / 2).re, ((-α - conj α + δ + conj δ) / 2).re]

/-- The matrix `ω` of equation (ilt). -/
def omega (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := lorentzCoeff M
  !![0, -a 3, -a 4, -a 5; -a 3, 0, a 2, -a 1; -a 4, -a 2, 0, a 0; -a 5, a 1, -a 0, 0]

/-- Section 4.6, the future light cone: for `Λ₁ = 1 + ε M` in `SL(2, ℂ)`, so `tr M = 0`, the point
of the spinor changes by `ω x`, with `ω` as printed. -/
theorem future_cone (M : Matrix (Fin 2) (Fin 2) ℂ) (htr : M.trace = 0) (ψ : Fin 2 → ℂ) :
    variation ψ (M *ᵥ ψ) = omega M *ᵥ ray ψ := by
  have hδ : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
  ext i; fin_cases i <;>
    simp [variation, ray, omega, lorentzCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two, normSq_apply, hδ] <;> ring

/-- The vector `y` the paper builds from the spinor `φ = (σ, τ)` of the past light cone. -/
def pastRay (φ : Fin 2 → ℂ) : Fin 4 → ℝ := Function.update (ray φ) 0 (-ray φ 0)

/-- The first-order change of `pastRay`. -/
def pastVariation (ψ φ : Fin 2 → ℂ) : Fin 4 → ℝ := pastRay (ψ + φ) - pastRay ψ - pastRay φ

/-- Section 4.6, the past light cone: the past spinor moves by `Λ₂ = 1 - ε M†`, the first order of
`(Λ₁†)⁻¹`, and its point `y` then changes by the same `ω`. -/
theorem past_cone (M : Matrix (Fin 2) (Fin 2) ℂ) (htr : M.trace = 0) (φ : Fin 2 → ℂ) :
    pastVariation φ ((-Mᴴ) *ᵥ φ) = omega M *ᵥ pastRay φ := by
  have hδ : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
  ext i; fin_cases i <;>
    simp [pastVariation, pastRay, ray, omega, lorentzCoeff, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, normSq_apply, hδ, Matrix.conjTranspose_apply,
      Function.update] <;> ring

/-- Section 4.6 finds `Λ₂ = 1 + ε (δ̄, -γ̄; -β̄, ᾱ)`, which is `1 - ε M†` for `tr M = 0`: the first
order of `(Λ₁†)⁻¹`, as `past_cone` confirms. The paper concludes `Λ₂ = (Λ*)⁻¹`, whose first order
`1 - ε M*` is a different matrix. -/
theorem past_matrix :
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 →
      !![conj (M 1 1), -conj (M 1 0); -conj (M 0 1), conj (M 0 0)] = -Mᴴ) ∧
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 ∧
      !![conj (M 1 1), -conj (M 1 0); -conj (M 0 1), conj (M 0 0)] ≠ -M.map conj := by
  refine ⟨fun M htr => ?_, !![0, 1; 0, 0], by simp [Matrix.trace_fin_two], fun h => ?_⟩
  · have hδ : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
    ext i j; fin_cases i <;> fin_cases j <;> simp [hδ, Matrix.conjTranspose_apply]
  · simpa using congrFun (congrFun h 0) 1

end

end DisCoLean.Hiley
