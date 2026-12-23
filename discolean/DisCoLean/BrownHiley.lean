import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! # The algebraic Schrödinger equation and the quantum potential

M. R. Brown and B. J. Hiley, *Schrödinger revisited: an algebraic approach* (2000,
[arXiv:quant-ph/0005026v5](https://arxiv.org/abs/quant-ph/0005026v5)), with `ħ = 1`. Equation
numbers are those of v5, numbered consecutively.

Section 2 writes a pure state as `ρ = B ε C`, with `ε` a primitive idempotent, `B ε` in a left
ideal and `ε C` in a right ideal. The time derivative of an element is an independent element of
the algebra (`B'`, `C'`, `S'`, `S'†`), so the equations of section 2 hold in any complex algebra at
each instant. Sections 3 and 6 write the wave function in polar form `ψ = R e^{iS}` in one
dimension.

What follows from the algebra, and what the paper assumes:

* (9) and (10) imply the Liouville equation (6): `liouville_of_ideals`.
* The paper's step from (8) to (9) and (10) fails for a given lift `B`, even
  with `C = B†` and `tr ρ = 1`: `schrodinger_of_liouville_false`. When `ε` has rank one some
  `H + λ` with a complex scalar `λ` satisfies them: `schrodinger_of_liouville_of_rankOne`.
* (9) gives (16) only under the assumption `∂B/∂t = i (∂S_Q/∂t) B`, which `B = exp(i S_Q)`
  gives when `S_Q` commutes with its derivative: `hamilton_jacobi_of_schrodinger`.
* (19) and (20) together are equivalent to (16) and (17) when `B† B = 1` and `C C† = 1`, which
  the paper does not state: `phase_equations_iff`.
* The real and imaginary parts of the Schrödinger equation in polar form are the quantum
  Hamilton-Jacobi equation (22), (25), with the quantum potential `-R''/(2mR)`, and the
  continuity equation (23): `schrodinger_iff_polar`.
-/

open Complex

namespace DisCoLean.BrownHiley

section Ideals

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Section 2, from the equations (9) `i (∂B/∂t) ε = H B ε` and (10) `-i ε (∂C/∂t) = ε C H` to
the quantum Liouville equation (6), `i ∂ρ/∂t = [H, ρ]` for `ρ = B ε C`, with
`∂ρ/∂t = B' ε C + B ε C'` by the product rule. -/
theorem liouville_of_ideals {ε B C B' C' H : A} (h9 : I • (B' * ε) = H * B * ε)
    (h10 : -(I • (ε * C')) = ε * C * H) :
    I • (B' * ε * C + B * ε * C') = H * (B * ε * C) - B * ε * C * H := by
  have h10' : I • (ε * C') = -(ε * C * H) := by rw [← h10, neg_neg]
  rw [smul_add, ← smul_mul_assoc, h9, mul_assoc B ε C', ← mul_smul_comm, h10']
  noncomm_ring

/-- Section 2, the step from (8) to (9) the paper takes from "`B` is *any* non-null element":
Liouville's equation (6) for `ρ = B ε C` with `C = B†` and `B† B = 1` does not give (9) for that
`B`. Here `A = ℂ`, `ε = 1`, `H = 0` and `B = e^{it}`: `ρ = 1 = tr ρ` is constant, but
`i ∂B/∂t = -B ≠ 0 = H B`. This refutes the derivation for a given lift `B`, not the existence of
some lift: see `schrodinger_of_liouville_of_rankOne`. -/
theorem schrodinger_of_liouville_false :
    ¬ ∀ (B : ℝ → ℂ) (ε H : ℂ), IsIdempotentElem ε → ε ≠ 0 → star H = H → Differentiable ℝ B →
      (∀ t, star (B t) * B t = 1) →
      (∀ t, HasDerivAt (fun s => B s * ε * star (B s))
        (I⁻¹ * (H * (B t * ε * star (B t)) - B t * ε * star (B t) * H)) t) →
      ∀ t, I * deriv B t * ε = H * B t * ε := by
  intro h
  have hB (t : ℝ) : HasDerivAt (fun s : ℝ => exp (s * I)) (I * exp (t * I)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
  have hu (t : ℝ) : star (exp (t * I)) * exp (t * I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hρ : (fun s : ℝ => exp (s * I) * 1 * star (exp (s * I))) = fun _ => 1 := by
    funext s; rw [mul_one, mul_comm, hu]
  have := h (fun s => exp (s * I)) 1 0 (IsIdempotentElem.one) one_ne_zero (by simp)
    (fun t => (hB t).differentiableAt) hu (fun t => by rw [hρ]; simpa using hasDerivAt_const t (1 : ℂ)) 0
  rw [(hB 0).deriv] at this
  simp at this

open Matrix in
/-- Section 2, corrected: in the matrix algebra, with the rank-one idempotent `ε = e fᵀ`
(`fᵀ e = 1`; the primitive idempotents of `Mₙ(ℂ)` are the rank-one ones) and invertible `B`, `C`,
Liouville's equation (6) for `ρ = B ε C` gives (9) and (10) for `H + λ` with a complex scalar `λ`.
With `B = C = 1`, `B' = 1`, `C' = -1`, `H = 0` it forces `λ = i`, a rescaling of `B ε` rather than a
phase; a real shift would need a Hermitian `H`, derivatives compatible with the adjoint and a
normalisation, which are not assumed here. -/
theorem schrodinger_of_liouville_of_rankOne {n : Type*} [Fintype n] [DecidableEq n]
    (e f : n → ℂ) (hfe : f ⬝ᵥ e = 1) {B C B' C' H : Matrix n n ℂ} (hB : IsUnit B) (hC : IsUnit C)
    (hL : I • (B' * Matrix.vecMulVec e f * C + B * Matrix.vecMulVec e f * C') =
      H * (B * Matrix.vecMulVec e f * C) - B * Matrix.vecMulVec e f * C * H) :
    ∃ l : ℂ, I • (B' * Matrix.vecMulVec e f) = (H + l • 1) * B * Matrix.vecMulVec e f ∧
      -(I • (Matrix.vecMulVec e f * C')) = Matrix.vecMulVec e f * C * (H + l • 1) := by
  set ε := Matrix.vecMulVec e f with hε
  set α := I • B' - H * B with hα
  set β := I • C' + C * H with hβ
  have h0 : α * ε * C + B * ε * β = 0 := by
    rw [← sub_eq_zero.mpr hL, hα, hβ]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc]
    abel
  have hαε : α * ε = Matrix.vecMulVec (α *ᵥ e) f := by rw [hε, Matrix.mul_vecMulVec]
  have hBε : B * ε = Matrix.vecMulVec (B *ᵥ e) f := by rw [hε, Matrix.mul_vecMulVec]
  have hεC : ε * C = Matrix.vecMulVec e (f ᵥ* C) := by rw [hε, Matrix.vecMulVec_mul]
  have hεβ : ε * β = Matrix.vecMulVec e (f ᵥ* β) := by rw [hε, Matrix.vecMulVec_mul]
  have h1 (a b : n) : (α *ᵥ e) a * (f ᵥ* C) b + (B *ᵥ e) a * (f ᵥ* β) b = 0 := by
    have := congrFun (congrFun h0 a) b
    rw [hαε, hBε, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul] at this
    simpa [Matrix.vecMulVec_apply] using this
  have he : e ≠ 0 := by rintro rfl; rw [dotProduct_zero] at hfe; exact zero_ne_one hfe
  have hf : f ≠ 0 := by rintro rfl; rw [zero_dotProduct] at hfe; exact zero_ne_one hfe
  have hu : B *ᵥ e ≠ 0 := fun h =>
    he (Matrix.mulVec_injective_iff_isUnit.mpr hB (h.trans (Matrix.mulVec_zero B).symm))
  have hy : f ᵥ* C ≠ 0 := fun h =>
    hf (Matrix.vecMul_injective_iff_isUnit.mpr hC (h.trans (Matrix.zero_vecMul C).symm))
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hy
  simp only [Pi.zero_apply] at ha hb
  set l := -((f ᵥ* β) b / (f ᵥ* C) b) with hl
  have hx (c : n) : (α *ᵥ e) c = l * (B *ᵥ e) c := by
    have := h1 c b
    rw [hl]
    field_simp
    linear_combination this
  have hv (c : n) : (f ᵥ* β) c = -l * (f ᵥ* C) c := by
    have := h1 a c
    rw [hx a] at this
    exact mul_left_cancel₀ ha (by linear_combination this)
  refine ⟨l, ?_, ?_⟩
  · have hk : α * ε = l • (B * ε) := by
      rw [hαε, hBε]; ext c d; simp [Matrix.vecMulVec_apply, hx, mul_assoc]
    calc I • (B' * ε) = α * ε + H * B * ε := by
          rw [hα]; simp only [sub_mul, smul_mul_assoc]; abel
      _ = (H + l • 1) * B * ε := by
          rw [hk]; simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc]; abel
  · have hk : ε * β = (-l) • (ε * C) := by
      rw [hεβ, hεC]; ext c d
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, hv, smul_eq_mul]
      ring
    calc -(I • (ε * C')) = -(ε * β) + ε * C * H := by
          rw [hβ]; simp only [mul_add, mul_smul_comm, mul_assoc]; abel
      _ = ε * C * (H + l • 1) := by
          rw [hk]; simp only [mul_add, mul_smul_comm, mul_one, neg_smul, neg_neg]; abel

/-- Section 2, from (9) to the quantum Hamilton-Jacobi equation (16),
`-(∂S_Q/∂t) B ε = H B ε`, under the assumption `∂B/∂t = i (∂S_Q/∂t) B`. The paper takes it from
`B = exp(i S_Q)`; it holds when `S_Q` commutes with its derivative, and the paper does not say
so. Conditional on that assumption; not a proof that the exponential differentiates so. -/
theorem hamilton_jacobi_of_schrodinger {ε B B' S' H : A} (hB' : B' = I • (S' * B))
    (h9 : I • (B' * ε) = H * B * ε) : -(S' * B * ε) = H * B * ε := by
  rw [← h9, hB', smul_mul_assoc, smul_smul, I_mul_I, neg_one_smul, mul_assoc]

/-- Section 2, the dual pair (16) `-(∂S_Q/∂t) B ε = H B ε` and (17)
`-ε C (∂S_Q†/∂t) = ε C H` is equivalent to the pair (19) and (20) for `ρ = B ε C`:
`-(∂S_Q/∂t) ρ + ρ (∂S_Q†/∂t) = [H, ρ]` and `-(∂S_Q/∂t) ρ - ρ (∂S_Q†/∂t) = [H, ρ]₊`.
The paper says so; one direction needs `B† B = 1` and `C C† = 1`. -/
theorem phase_equations_iff {ε B C Bd Cd S' Sd' H : A} (hB : Bd * B = 1) (hC : C * Cd = 1) :
    (-(S' * (B * ε * C)) + B * ε * C * Sd' = H * (B * ε * C) - B * ε * C * H ∧
      -(S' * (B * ε * C)) - B * ε * C * Sd' = H * (B * ε * C) + B * ε * C * H) ↔
    (-(S' * B * ε) = H * B * ε ∧ -(ε * C * Sd') = ε * C * H) := by
  constructor
  · rintro ⟨h19, h20⟩
    have e1 : (2 : ℂ) • (-(S' * (B * ε * C))) = (2 : ℂ) • (H * (B * ε * C)) := by
      rw [two_smul, two_smul, ← sub_eq_zero]
      linear_combination (norm := skip) h19 + h20
      noncomm_ring
    have e2 : (2 : ℂ) • (B * ε * C * Sd') = (2 : ℂ) • (-(B * ε * C * H)) := by
      rw [two_smul, two_smul, ← sub_eq_zero]
      linear_combination (norm := skip) h19 - h20
      noncomm_ring
    replace e1 := smul_right_injective A (two_ne_zero) e1
    replace e2 := smul_right_injective A (two_ne_zero) e2
    constructor
    · calc -(S' * B * ε) = -(S' * (B * ε * C)) * Cd := by simp [mul_assoc, hC]
        _ = H * (B * ε * C) * Cd := by rw [e1]
        _ = H * B * ε := by simp [mul_assoc, hC]
    · calc -(ε * C * Sd') = -(Bd * (B * ε * C * Sd')) := by simp [← mul_assoc, hB]
        _ = Bd * (B * ε * C * H) := by rw [e2, mul_neg, neg_neg]
        _ = ε * C * H := by simp [← mul_assoc, hB]
  · rintro ⟨h16, h17⟩
    have r1 : S' * (B * ε * C) = -(H * (B * ε * C)) := by
      calc S' * (B * ε * C) = (S' * B * ε) * C := by noncomm_ring
        _ = -(H * B * ε) * C := by rw [neg_eq_iff_eq_neg.mp h16]
        _ = _ := by noncomm_ring
    have r2 : B * ε * C * Sd' = -(B * ε * C * H) := by
      calc B * ε * C * Sd' = B * (ε * C * Sd') := by noncomm_ring
        _ = B * -(ε * C * H) := by rw [neg_eq_iff_eq_neg.mp h17]
        _ = _ := by noncomm_ring
    refine ⟨?_, ?_⟩ <;> rw [r1, r2] <;> noncomm_ring

/-- Section 3.1, gauge invariance of the quantum phase equation (20) under `H ↦ H + V₀` with both
`∂S_Q/∂t` and `∂S_Q†/∂t` shifted by `-V₀` (for actual adjoints `V₀` is real): the phase of
`ψ' = φ e^{-i(E + V₀)t}` decreases by `V₀ t`. The paper prints `S_Q' = S_Q + V₀` and the display
(26), see `phase_equation_gauge_as_printed`. -/
theorem phase_equation_gauge {ρ S' Sd' H : A} (V₀ : ℂ) :
    -((S' - V₀ • 1) * ρ) - ρ * (Sd' - V₀ • 1) = (H + V₀ • 1) * ρ + ρ * (H + V₀ • 1) ↔
      -(S' * ρ) - ρ * Sd' = H * ρ + ρ * H := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  constructor <;> intro h <;> linear_combination (norm := module) h

/-- Section 3.1, the display (26) the paper prints for the gauge transformation,
`((-∂S_Q/∂t + V₀) ρ - ρ (∂S_Q†/∂t + V₀)) = [H, ρ]₊ + [V₀, ρ]₊`, together with (20) forces
`V₀ ρ = 0`. -/
theorem phase_equation_gauge_as_printed {ρ S' Sd' H : A} (V₀ : ℂ)
    (h20 : -(S' * ρ) - ρ * Sd' = H * ρ + ρ * H)
    (printed : (-S' + V₀ • 1) * ρ - ρ * (Sd' + V₀ • 1) =
      (H * ρ + ρ * H) + (V₀ • 1 * ρ + ρ * (V₀ • 1))) : V₀ • ρ = 0 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul] at printed
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • printed + (1 / 2 : ℂ) • h20

/-- The derivative (54) with respect to `X` of `ρ X^k` that section 4 takes from Born and Jordan,
`X^{k-1} ρ + X^{k-2} ρ X + ⋯ + ρ X^{k-1}`. The paper defines it for `ρ X^k P^n` with `n ≥ 1`;
this is its case `n = 0`, which the paper uses for `∇_X(ρ V(X))`. -/
def derivX (X ρ : A) (k : ℕ) : A := ∑ j ∈ Finset.range k, X ^ (k - 1 - j) * ρ * X ^ j

omit [Algebra ℂ A] in
theorem derivX_comm (X ρ : A) (k : ℕ) :
    derivX X ρ k * X - X * derivX X ρ k = ρ * X ^ k - X ^ k * ρ := by
  have succ (k : ℕ) : derivX X ρ (k + 1) = X * derivX X ρ k + ρ * X ^ k := by
    rw [derivX, Finset.sum_range_succ, derivX, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [show k - j = k - 1 - j + 1 by omega, pow_succ', mul_assoc, mul_assoc, mul_assoc]
  induction k with
  | zero => simp [derivX]
  | succ k ih =>
    rw [succ]
    calc (X * derivX X ρ k + ρ * X ^ k) * X - X * (X * derivX X ρ k + ρ * X ^ k)
        = X * (derivX X ρ k * X - X * derivX X ρ k) + ρ * (X ^ k * X) - X * ρ * X ^ k := by
          noncomm_ring
      _ = ρ * X ^ (k + 1) - X ^ (k + 1) * ρ := by rw [ih, ← pow_succ, pow_succ']; noncomm_ring

/-- Section 4, equations (52) and (53): for `H = P²/(2m) + V(X)` with a polynomial `V`, the
currents `J_X = ∇_P(ρ H) = (ρ P + P ρ)/(2m)` and `J_P = -∇_X(ρ H) = -∇_X(ρ V)` turn the operator
continuity equation `i ∂ρ/∂t + [J_X, P] - [J_P, X] = 0` into Liouville's equation
`i ∂ρ/∂t = [H, ρ]` (6). Polynomial potentials only. No commutation relation between `X` and `P` is needed. -/
theorem current_equation_iff (X P ρ ρ' : A) (m : ℝ) (V : Polynomial ℂ) :
    let H := ((2 * m : ℂ)⁻¹) • (P * P) + Polynomial.aeval X V
    let JX := ((2 * m : ℂ)⁻¹) • (ρ * P + P * ρ)
    let JP := -(V.sum fun k a => a • derivX X ρ k)
    (I • ρ' + (JX * P - P * JX) - (JP * X - X * JP) = 0 ↔ I • ρ' = H * ρ - ρ * H) := by
  dsimp only
  set s := V.sum fun k a => a • (X ^ k * ρ - ρ * X ^ k)
  have hV : Polynomial.aeval X V * ρ - ρ * Polynomial.aeval X V = s := by
    simp only [s, Polynomial.sum_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Algebra.smul_def, smul_sub, smul_mul_assoc, mul_smul_comm]
  have hJP : -(V.sum fun k a => a • derivX X ρ k) * X - X * -(V.sum fun k a => a • derivX X ρ k)
      = s := by
    simp only [s, neg_mul, mul_neg, neg_sub_neg, Polynomial.sum_def, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have := derivX_comm X ρ k
    rw [show X * derivX X ρ k - derivX X ρ k * X = -(derivX X ρ k * X - X * derivX X ρ k) by abel,
      this]
    abel
  have hJX : ((2 * m : ℂ)⁻¹ • (ρ * P + P * ρ)) * P - P * ((2 * m : ℂ)⁻¹ • (ρ * P + P * ρ)) =
      (2 * m : ℂ)⁻¹ • (ρ * (P * P) - P * P * ρ) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    noncomm_ring
  have hH : ((2 * m : ℂ)⁻¹ • (P * P) + Polynomial.aeval X V) * ρ -
      ρ * ((2 * m : ℂ)⁻¹ • (P * P) + Polynomial.aeval X V) =
      (2 * m : ℂ)⁻¹ • (P * P * ρ - ρ * (P * P)) + s := by
    rw [← hV]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [hJX, hJP, hH]
  constructor <;> intro h <;> linear_combination (norm := module) h

end Ideals

section Polar

/-! ## The polar form of the Schrödinger equation

The wave function `ψ(t, x) = R(t, x) e^{i S(t, x)}` with real `R` and `S`. The Schrödinger equation
`i ∂ψ/∂t = -a ∂²ψ/∂x² + V ψ` with `a = 1/(2m)` gives (25) in the `x`-representation, and with
`a = K/2` and `V = p²/(2m)` it gives the `p`-representation (43) of the harmonic oscillator. -/

/-- `ψ = R e^{iS}`. -/
noncomputable def polar (R S : ℝ → ℝ → ℝ) (t x : ℝ) : ℂ := R t x * exp (I * S t x)

/-- The quantum phase equation (22) in a representation, (25):
`∂S/∂t + a (∂S/∂x)² + V - a (∂²R/∂x²)/R`, whose last term is the quantum potential. -/
noncomputable def quantumHJ (a : ℝ) (V : ℝ → ℝ) (R S : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => S s x) t + a * deriv (S t) x ^ 2 + V x - a * deriv (deriv (R t)) x / R t x

/-- The continuity equation (23), `∂R²/∂t + ∂j/∂x` with the current `j = 2a R² ∂S/∂x`. -/
noncomputable def continuity (a : ℝ) (R S : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => R s x ^ 2) t + deriv (fun y => 2 * a * (R t y ^ 2 * deriv (S t) y)) x

/-- Sections 2 and 3: at a point where `R ≠ 0`, the Schrödinger equation
`i ∂ψ/∂t = -a ∂²ψ/∂x² + V ψ` for `ψ = R e^{iS}` holds if and only if its real part, the quantum
Hamilton-Jacobi equation (22), (25), and its imaginary part, the continuity equation (23),
hold. The functions are differentiable in `t` at the point and twice in `x`. -/
theorem schrodinger_iff_polar (a : ℝ) (V : ℝ → ℝ) (R S : ℝ → ℝ → ℝ) (t x : ℝ)
    (hRx : Differentiable ℝ (R t)) (hSx : Differentiable ℝ (S t))
    (hRxx : DifferentiableAt ℝ (deriv (R t)) x) (hSxx : DifferentiableAt ℝ (deriv (S t)) x)
    (hRt : DifferentiableAt ℝ (fun s => R s x) t) (hSt : DifferentiableAt ℝ (fun s => S s x) t)
    (hR : R t x ≠ 0) :
    I * deriv (fun s => polar R S s x) t =
        -a * deriv (deriv (polar R S t)) x + V x * polar R S t x ↔
      quantumHJ a V R S t x = 0 ∧ continuity a R S t x = 0 := by
  simp only [quantumHJ, continuity]
  have dR2 : deriv (fun s => R s x ^ 2) t = 2 * R t x * deriv (fun s => R s x) t :=
    (hRt.hasDerivAt.pow 2).deriv.trans (by norm_num)
  have dJ : deriv (fun y => 2 * a * (R t y ^ 2 * deriv (S t) y)) x =
      2 * a * (2 * R t x * deriv (R t) x * deriv (S t) x + R t x ^ 2 * deriv (deriv (S t)) x) :=
    ((((hRx x).hasDerivAt.pow 2).mul hSxx.hasDerivAt).const_mul (2 * a)).deriv.trans
      (by norm_num)
  have dt : HasDerivAt (fun s => polar R S s x)
      ((((deriv (fun s => R s x) t : ℝ) : ℂ) + I * R t x * ((deriv (fun s => S s x) t : ℝ) : ℂ)) *
        exp (I * S t x)) t := by
    have h := hRt.hasDerivAt.ofReal_comp.mul ((hSt.hasDerivAt.ofReal_comp.const_mul I).cexp)
    convert h using 1 <;> first | rfl | ring
  have dx (y : ℝ) : HasDerivAt (polar R S t)
      ((((deriv (R t) y : ℝ) : ℂ) + I * R t y * ((deriv (S t) y : ℝ) : ℂ)) * exp (I * S t y)) y := by
    have h := (hRx y).hasDerivAt.ofReal_comp.mul
      (((hSx y).hasDerivAt.ofReal_comp.const_mul I).cexp)
    convert h using 1 <;> first | rfl | ring
  have hd1 : deriv (polar R S t) =
      fun y => (((deriv (R t) y : ℝ) : ℂ) + I * R t y * ((deriv (S t) y : ℝ) : ℂ)) * exp (I * S t y) :=
    funext fun y => (dx y).deriv
  have dxx := ((hRxx.hasDerivAt.ofReal_comp).add
    (((hRx x).hasDerivAt.ofReal_comp.const_mul I).mul hSxx.hasDerivAt.ofReal_comp)).mul
    (((hSx x).hasDerivAt.ofReal_comp.const_mul I).cexp)
  rw [dt.deriv, hd1]
  erw [dxx.deriv]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [dR2, dJ,
    show polar R S t x = (R t x : ℂ) * exp (I * S t x) from rfl]
  set r := R t x
  set rt := deriv (fun s => R s x) t
  set st := deriv (fun s => S s x) t
  set r1 := deriv (R t) x
  set s1 := deriv (S t) x
  set r2 := deriv (deriv (R t)) x
  set s2 := deriv (deriv (S t)) x
  have key (A B : ℝ) (u : ℂ) (hu : u = ((A : ℂ) + (B : ℂ) * I) * exp (I * S t x)) :
      u = 0 ↔ A = 0 ∧ B = 0 := by
    rw [hu, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
    simp [Complex.ext_iff]
  rw [← sub_eq_zero]
  refine (key (-(r * st) + a * r2 - a * r * s1 ^ 2 - V x * r) (rt + a * (2 * r1 * s1 + r * s2)) _
    ?_).trans ?_
  · push_cast
    linear_combination exp (I * S t x) * ((r : ℂ) * st + a * r * s1 ^ 2) * I_sq
  · have hA : -(r * st) + a * r2 - a * r * s1 ^ 2 - V x * r =
        -r * (st + a * s1 ^ 2 + V x - a * r2 / r) := by
      field_simp
      ring
    have hB : 2 * r * rt + 2 * a * (2 * r * r1 * s1 + r ^ 2 * s2) =
        2 * r * (rt + a * (2 * r1 * s1 + r * s2)) := by ring
    rw [hA, hB]
    simp [hR]

/-- The second derivative of a Gaussian, divided by it: `(e^{-c y²})'' = (4c²y² - 2c) e^{-c y²}`. -/
theorem gaussian_deriv_deriv (k c y : ℝ) :
    deriv (deriv fun y => k * Real.exp (-(c * y ^ 2))) y =
      (4 * c ^ 2 * y ^ 2 - 2 * c) * (k * Real.exp (-(c * y ^ 2))) := by
  have hg (y : ℝ) : HasDerivAt (fun y => -(c * y ^ 2)) (-(c * (2 * y))) y := by
    exact ((hasDerivAt_pow 2 y).const_mul c).neg.congr_deriv (by norm_num)
  have e1 : deriv (fun y => k * Real.exp (-(c * y ^ 2))) =
      fun y => -(2 * c * k) * (y * Real.exp (-(c * y ^ 2))) := by
    funext y; rw [((hg y).exp.const_mul k).deriv]; ring
  rw [e1]
  exact (((hasDerivAt_id' y).mul (hg y).exp).const_mul (-(2 * c * k))).deriv.trans (by ring)

/-- Section 3.2: for the ground state `R = e^{-mωx²/2}`, `S = -E t` of the harmonic oscillator
`H = p²/(2m) + K x²/2` with `K = mω²`, the `x`-representation (42) of the quantum phase
equation holds everywhere if and only if `E = ω/2`. The algebra needs only `m ≠ 0`; the state is
a physical, normalisable ground state when `m, ω > 0`. -/
theorem oscillator_ground_x (m ω E : ℝ) (hm : m ≠ 0) :
    (∀ t x, quantumHJ (1 / (2 * m)) (fun x => m * ω ^ 2 * x ^ 2 / 2)
      (fun _ x => Real.exp (-(m * ω / 2 * x ^ 2))) (fun t _ => -(E * t)) t x = 0) ↔
      E = ω / 2 := by
  have hR (x : ℝ) : Real.exp (-(m * ω / 2 * x ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have g (x : ℝ) := gaussian_deriv_deriv 1 (m * ω / 2) x
  simp only [one_mul] at g
  have key (t x : ℝ) : quantumHJ (1 / (2 * m)) (fun x => m * ω ^ 2 * x ^ 2 / 2)
      (fun _ x => Real.exp (-(m * ω / 2 * x ^ 2))) (fun t _ => -(E * t)) t x = ω / 2 - E := by
    simp only [quantumHJ]
    rw [g x, deriv_const,
      show (fun s : ℝ => -(E * s)) = fun s => -E * s by funext; ring, deriv_const_mul_field',
      deriv_id'']
    field_simp
    ring
  simp only [key]
  constructor
  · intro h; linarith [h 0 0]
  · intro h _ _; linarith

/-- Section 3.2: for the ground state `R_p = e^{-p²/(2mω)}`, `S_p = -E t` in the
`p`-representation, where `X = i ∂/∂p` makes the Schrödinger equation
`i ∂φ/∂t = -(K/2) ∂²φ/∂p² + p²/(2m) φ`, the quantum phase equation (43) holds everywhere if
and only if `E = ω/2`: both representations give the zero-point energy, as the paper says. The
state is physical when `m, ω > 0`. -/
theorem oscillator_ground_p (m ω E : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    (∀ t p, quantumHJ (m * ω ^ 2 / 2) (fun p => p ^ 2 / (2 * m))
      (fun _ p => Real.exp (-(1 / (2 * m * ω) * p ^ 2))) (fun t _ => -(E * t)) t p = 0) ↔
      E = ω / 2 := by
  have hR (x : ℝ) : Real.exp (-(1 / (2 * m * ω) * x ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have g (x : ℝ) := gaussian_deriv_deriv 1 (1 / (2 * m * ω)) x
  simp only [one_mul] at g
  have key (t p : ℝ) : quantumHJ (m * ω ^ 2 / 2) (fun p => p ^ 2 / (2 * m))
      (fun _ p => Real.exp (-(1 / (2 * m * ω) * p ^ 2))) (fun t _ => -(E * t)) t p = ω / 2 - E := by
    simp only [quantumHJ]
    rw [g p, deriv_const,
      show (fun s : ℝ => -(E * s)) = fun s => -E * s by funext; ring, deriv_const_mul_field',
      deriv_id'']
    field_simp
    ring
  simp only [key]
  constructor
  · intro h; linarith [h 0 0]
  · intro h _ _; linarith

/-- Equations (44) and (47): the local expectation values of `P = -i ∂/∂x` in the
`x`-representation and of `X = i ∂/∂p` in the `p`-representation, at a point where
`ψ = R e^{iS}` has derivative `ψ' = (R' + i R S') e^{iS}`, are `S'` and `-S'`. -/
theorem local_expectation (R S R' S' : ℝ) (hR : R ≠ 0) :
    let ψ : ℂ := R * exp (I * S)
    let ψ' : ℂ := (R' + I * R * S') * exp (I * S)
    (starRingEnd ℂ ψ * (-I * ψ')).re / normSq ψ = S' ∧
      (starRingEnd ℂ ψ * (I * ψ')).re / normSq ψ = -S' := by
  intro ψ ψ'
  have hc : starRingEnd ℂ (exp (I * S)) = exp (-(I * S)) := by
    rw [← Complex.exp_conj]; simp
  have hee : exp (-(I * S)) * exp (I * S) = 1 := by rw [← Complex.exp_add]; simp
  have hn : normSq ψ = R ^ 2 := by
    simp only [ψ, Complex.normSq_eq_norm_sq, mul_comm I]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
      sq_abs]
  have h1 : starRingEnd ℂ ψ * (-I * ψ') = ((R * R * S' : ℝ) : ℂ) + ((-(R * R') : ℝ) : ℂ) * I := by
    simp only [ψ, ψ', map_mul, Complex.conj_ofReal, hc]
    push_cast
    linear_combination (-(R : ℂ) * I * (R' + I * R * S')) * hee - (R : ℂ) ^ 2 * S' * I_sq
  have h2 : starRingEnd ℂ ψ * (I * ψ') = ((-(R * R * S') : ℝ) : ℂ) + ((R * R' : ℝ) : ℂ) * I := by
    simp only [ψ, ψ', map_mul, Complex.conj_ofReal, hc]
    push_cast
    linear_combination ((R : ℂ) * I * (R' + I * R * S')) * hee + (R : ℂ) ^ 2 * S' * I_sq
  rw [hn, h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]
  constructor <;> field_simp

/-- The width `D(t) = Δx² + t²/(4m²Δx²)` of the free Gaussian packet of section 6.1, after (69). -/
noncomputable def width (m σ t : ℝ) : ℝ := σ + t ^ 2 / (4 * m ^ 2 * σ)

/-- The amplitude `R = (2πD)^{-1/4} e^{-x²/(4D)}` of the packet. -/
noncomputable def packetR (m σ : ℝ) (t x : ℝ) : ℝ :=
  (2 * Real.pi * width m σ t) ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / (4 * width m σ t) * x ^ 2))

/-- The phase `S = x² t/(8mΔx²D) - ½ arctan(t/(2mΔx²))` of the packet. -/
noncomputable def packetS (m σ : ℝ) (t x : ℝ) : ℝ :=
  x ^ 2 * t / (8 * m * σ * width m σ t) - Real.arctan (t / (2 * m * σ)) / 2

/-- Section 6.1, (71): the quantum potential of the spreading Gaussian packet is
`1/(4mD) - x²/(8mD²)`, where `σ = Δx² > 0`. -/
theorem packet_potential (m σ t x : ℝ) (hm : m ≠ 0) (hσ : 0 < σ) :
    -(1 / (2 * m)) * deriv (deriv (packetR m σ t)) x / packetR m σ t x =
      1 / (4 * m * width m σ t) - x ^ 2 / (8 * m * width m σ t ^ 2) := by
  have hD : 0 < width m σ t := by unfold width; positivity
  have hK : 0 < (2 * Real.pi * width m σ t) ^ (-(1 / 4 : ℝ)) := by positivity
  have hR : packetR m σ t x ≠ 0 := by unfold packetR; positivity
  have g := gaussian_deriv_deriv ((2 * Real.pi * width m σ t) ^ (-(1 / 4 : ℝ)))
    (1 / (4 * width m σ t)) x
  have g' : deriv (deriv (packetR m σ t)) x =
      (4 * (1 / (4 * width m σ t)) ^ 2 * x ^ 2 - 2 * (1 / (4 * width m σ t))) * packetR m σ t x := g
  rw [g', mul_div_assoc, mul_div_cancel_right₀ _ hR]
  field_simp
  ring

/-- Section 6.1, (69) to (71): the packet solves the quantum phase equation and the continuity equation of the
free particle, so by `schrodinger_iff_polar` it solves the Schrödinger equation. -/
theorem packet_solves (m σ t x : ℝ) (hm : 0 < m) (hσ : 0 < σ) :
    quantumHJ (1 / (2 * m)) (fun _ => 0) (packetR m σ) (packetS m σ) t x = 0 ∧
      continuity (1 / (2 * m)) (packetR m σ) (packetS m σ) t x = 0 := by
  have hm0 : m ≠ 0 := hm.ne'
  have hWp (s : ℝ) : 0 < width m σ s := by unfold width; positivity
  have hW8 : 8 * m * σ * width m σ t ≠ 0 := mul_ne_zero (by positivity) (hWp t).ne'
  have hW : HasDerivAt (width m σ) (2 * t / (4 * m ^ 2 * σ)) t :=
    (((hasDerivAt_pow 2 t).div_const (4 * m ^ 2 * σ)).const_add σ).congr_deriv (by norm_num)
  have hSt : HasDerivAt (fun s => packetS m σ s x) _ t :=
    (((hasDerivAt_id' t).const_mul (x ^ 2)).div (hW.const_mul (8 * m * σ)) hW8).sub
      (((hasDerivAt_id' t).div_const (2 * m * σ)).arctan.div_const 2)
  have hSx (y : ℝ) : HasDerivAt (packetS m σ t) (2 * y * t / (8 * m * σ * width m σ t)) y :=
    ((((hasDerivAt_pow 2 y).mul_const t).div_const (8 * m * σ * width m σ t)).sub_const
      (Real.arctan (t / (2 * m * σ)) / 2)).congr_deriv (by norm_num)
  have hSfun : deriv (packetS m σ t) = fun y => 2 * y * t / (8 * m * σ * width m σ t) :=
    funext fun y => (hSx y).deriv
  have hP := packet_potential m σ t x hm0 hσ
  constructor
  · simp only [quantumHJ]
    rw [hSt.deriv, hSfun]
    beta_reduce
    have harc : 1 / (1 + (t / (2 * m * σ)) ^ 2) = 4 * m ^ 2 * σ ^ 2 / (4 * m ^ 2 * σ ^ 2 + t ^ 2) := by
      field_simp
      ring
    have hA : (x ^ 2 * 1 * (8 * m * σ * width m σ t) -
          x ^ 2 * t * (8 * m * σ * (2 * t / (4 * m ^ 2 * σ)))) / (8 * m * σ * width m σ t) ^ 2 -
        4 * m ^ 2 * σ ^ 2 / (4 * m ^ 2 * σ ^ 2 + t ^ 2) * (1 / (2 * m * σ)) / 2 +
        1 / (2 * m) * (2 * x * t / (8 * m * σ * width m σ t)) ^ 2 +
        (1 / (4 * m * width m σ t) - x ^ 2 / (8 * m * width m σ t ^ 2)) = 0 := by
      unfold width
      field_simp
      ring
    rw [harc]
    linear_combination hA + hP
  · simp only [continuity]
    have hne : 4 * width m σ t ≠ 0 := by have := hWp t; positivity
    have hG : HasDerivAt (fun s => -(1 / (4 * width m σ s) * x ^ 2)) _ t :=
      (((hasDerivAt_const t (1 : ℝ)).div (hW.const_mul 4) hne).mul_const (x ^ 2)).neg
    have hK : HasDerivAt (fun s => (2 * Real.pi * width m σ s) ^ (-(1 / 4 : ℝ))) _ t :=
      (hW.const_mul (2 * Real.pi)).rpow_const (Or.inl (by have := hWp t; positivity))
    have hRt : HasDerivAt (fun s => packetR m σ s x) _ t := hK.mul hG.exp
    have hg (y : ℝ) : HasDerivAt (fun y => -(1 / (4 * width m σ t) * y ^ 2))
        (-(1 / (4 * width m σ t) * (2 * y))) y :=
      ((hasDerivAt_pow 2 y).const_mul _).neg.congr_deriv (by norm_num)
    have hRx (y : ℝ) : HasDerivAt (packetR m σ t) _ y :=
      (hg y).exp.const_mul ((2 * Real.pi * width m σ t) ^ (-(1 / 4 : ℝ)))
    have hJ : HasDerivAt (fun y => 2 * (1 / (2 * m)) *
        (packetR m σ t y ^ 2 * (2 * y * t / (8 * m * σ * width m σ t)))) _ x :=
      (((hRx x).pow 2).mul ((((hasDerivAt_id' x).const_mul 2).mul_const t).div_const
        (8 * m * σ * width m σ t))).const_mul (2 * (1 / (2 * m)))
    have hR2 : HasDerivAt (fun s => packetR m σ s x ^ 2) _ t := hRt.pow 2
    rw [hR2.deriv, hSfun]
    beta_reduce
    rw [hJ.deriv, Real.rpow_sub_one (by have := hWp t; positivity)]
    simp only [Pi.pow_apply, packetR, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hπ : (2 * Real.pi * width m σ t) ≠ 0 := by have := hWp t; positivity
    have hW0 := (hWp t).ne'
    field_simp
    ring

/-- Section 6.3, (86): a real solution of `ψ'' = A³ x ψ`, `A³ = 2ma`, the zero-energy Schrödinger
equation of the linear potential `V = a x`, has quantum potential `-ψ''/(2mψ) = -a x`, the
negative of the classical potential, away from its zeros: the cancellation after (88). The
equation is assumed: this does not show that the Airy function (87) solves it. -/
theorem airy_potential (m a x : ℝ) (ψ : ℝ → ℝ) (hm : m ≠ 0) (hψ : ψ x ≠ 0)
    (h : deriv (deriv ψ) x = 2 * m * a * x * ψ x) :
    -(1 / (2 * m)) * deriv (deriv ψ) x / ψ x = -(a * x) := by
  field_simp
  rw [h]
  ring

end Polar

end DisCoLean.BrownHiley
