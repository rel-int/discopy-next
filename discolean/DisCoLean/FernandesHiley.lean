import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # The metaplectic group, the symplectic spinor and the Gouy phase

M. Fernandes and B. J. Hiley, *The metaplectic group, the symplectic spinor and the Gouy phase*
(2013, [arXiv:1304.7347](https://arxiv.org/abs/1304.7347)).

* Section 3.2: the quadratic elements `X = Q²/2`, `Y = P²/2`, `H = (PQ + QP)/2` satisfy bracket
  identities scaled by `c = [Q, P]`, a copy of `sp(2)` only for `c ≠ 0` in a nontrivial algebra,
  `sp2_relations`, but not the brackets the paper prints, `sp2_as_printed_false`; the
  canonical decomposition of a symplectic matrix holds as printed for `2 × 2` matrices,
  `decomposition_two`, and needs `D⁻ᵀ` and `D⁻¹C` in general, `decomposition` and
  `decomposition_as_printed_false`.
* Section 5.2, (28): in the Heisenberg algebra extended by an idempotent `E` with `DE = 0 = EQ`, the
  unnormalised products `Q^m E D^n` multiply with a factor `n!`, so the normalised `E^{mn}` of
  (28) are matrix units, `unit_mul`; the rule (29) the paper prints reverses the multiplication,
  `unit_mul_as_printed_false`. The extension is consistent: `schrodinger_ext`.
* Section 5.3: the boson operators, `boson`, and the Weyl harmonic oscillator `N + ½`.
* Section 6: the lens system, `lens`, and the double cover. In a Fock model on `ℂ[z]`,
  the lift `U θ` of the rotation by `θ` with generator `N + ½` covers the rotation,
  `rotate_cover`, is `-1` at `2π`, `rotate_two_pi`, and multiplies the even states by `-i` and
  the odd ones by `i` at `π`, `rotate_pi`: the paper's `M_s² E = -i E` and `M_s² Q E = i Q E`. The
  family with generator `N` implements the same rotations and is `1` at `2π`,
  `rotate_normal_two_pi`: the sign is the `½` of the Weyl ordering.
* Section 2.2: the orthogonal Clifford relation as printed, `clifford_as_printed`.
-/

open Matrix Complex

namespace DisCoLean.FernandesHiley

/-! ## Section 3.2: the symplectic Lie algebra -/

section SL2

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Section 3.2 (p. 9): with `[Q, P] = c`, `X = Q²/2`, `Y = P²/2` and `H = (PQ + QP)/2` satisfy
the bracket identities `[X, Y] = c H`, `[H, X] = -2c X` and `[H, Y] = 2c Y`; for `c ≠ 0` in a
nontrivial algebra they span a copy of `sp(2)`. With (18), `[D, Q] = 1` and `D = iP/ħ`, one gets
`[Q, P] = iħ`; the relations (3) and (4) of section 2.3 give `[Q, D] = 1` instead, the opposite
sign. -/
theorem sp2_relations (Q P : A) (c : ℂ) (h : Q * P - P * Q = c • 1) :
    let X := (1 / 2 : ℂ) • (Q * Q)
    let Y := (1 / 2 : ℂ) • (P * P)
    let H := (1 / 2 : ℂ) • (P * Q + Q * P)
    X * Y - Y * X = c • H ∧ H * X - X * H = (-2 * c) • X ∧ H * Y - Y * H = (2 * c) • Y := by
  intro X Y H
  have hQP : Q * P = P * Q + c • 1 := by rw [← h]; abel
  have hQPx (Z : A) : Q * (P * Z) = P * (Q * Z) + c • Z := by
    rw [← mul_assoc, hQP, add_mul, smul_mul_assoc, one_mul, mul_assoc]
  simp only [X, Y, H, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, mul_assoc,
    hQPx, hQP, smul_add, mul_one, one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-- Section 3.2 (p. 9): the relations the paper prints, `[X, Y] = H`, `[H, X] = 2X`,
`[H, Y] = -2Y`, hold for no value of `[Q, P] = c` in the Schrödinger representation `Q = x`,
`P = -c d/dx` on `ℂ[x]`: acting on `1`, the second forces `c = -1`, and then the first fails. -/
theorem sp2_as_printed_false (c : ℂ) :
    let Q : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X
    let P : Module.End ℂ (Polynomial ℂ) := (-c) • Polynomial.derivative
    let X := (1 / 2 : ℂ) • (Q * Q)
    let Y := (1 / 2 : ℂ) • (P * P)
    let H := (1 / 2 : ℂ) • (P * Q + Q * P)
    Q * P - P * Q = c • 1 ∧
      ¬ (X * Y - Y * X = H ∧ H * X - X * H = (2 : ℂ) • X ∧ H * Y - Y * H = (-2 : ℂ) • Y) := by
  intro Q P X Y H
  refine ⟨LinearMap.ext fun f => ?_, fun ⟨h1, h2, _⟩ => ?_⟩
  · simp [Q, P, Polynomial.derivative_mul]
  · have e2 := congrArg (fun F : Module.End ℂ (Polynomial ℂ) => (F 1).coeff 2) h2
    have e1 := congrArg (fun F : Module.End ℂ (Polynomial ℂ) => (F 1).coeff 0) h1
    simp [Q, P, X, Y, H, Polynomial.derivative_mul, Polynomial.coeff_X, Polynomial.coeff_one,
      mul_assoc] at e1 e2
    have hc : c = -1 := by linear_combination -e2
    subst hc
    norm_num at e1

end SL2

/-! ## Section 3.2: the canonical decomposition of a symplectic matrix -/

section Decomposition

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- The blocks of a symplectic `S = (A B; C D)` satisfy `A Dᵀ - B Cᵀ = 1` and `C Dᵀ = D Cᵀ`. -/
theorem symplectic_blocks {A B C D : Matrix r r ℝ}
    (hS : fromBlocks A B C D ∈ symplecticGroup r ℝ) :
    A * Dᵀ - B * Cᵀ = 1 ∧ C * Dᵀ = D * Cᵀ := by
  rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at hS
  obtain ⟨-, h2, -, h4⟩ := hS
  simp at h2 h4
  refine ⟨?_, ?_⟩
  · rw [← neg_neg (1 : Matrix r r ℝ), ← h2]; abel
  · exact eq_of_sub_eq_zero (by
      rw [show C * Dᵀ - D * Cᵀ = -(D * Cᵀ + -(C * Dᵀ)) by abel, h4, neg_zero])

/-- Section 3.2, corrected: a symplectic `S = (A B; C D)` with `D` invertible is
`(I, BD⁻¹; 0, I) (D⁻ᵀ, 0; 0, D) (I, 0; D⁻¹C, I)`. Mathlib's symplectic group is the paper's,
its `J` being the paper's `-J`. -/
theorem decomposition {A B C D : Matrix r r ℝ} (hS : fromBlocks A B C D ∈ symplecticGroup r ℝ)
    (hD : IsUnit D) :
    fromBlocks A B C D =
      fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks (D⁻¹)ᵀ 0 0 D * fromBlocks 1 0 (D⁻¹ * C) 1 := by
  obtain ⟨h1, h2⟩ := symplectic_blocks hS
  have hd : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD
  have hdt : IsUnit Dᵀ.det := by rwa [det_transpose]
  have hA : A = (1 + B * Cᵀ) * (Dᵀ)⁻¹ := by
    rw [← h1, sub_add_cancel, mul_nonsing_inv_cancel_right _ _ hdt]
  have hC : D⁻¹ * C = Cᵀ * (Dᵀ)⁻¹ := by
    calc D⁻¹ * C = D⁻¹ * (C * Dᵀ) * (Dᵀ)⁻¹ := by
          rw [mul_assoc, mul_nonsing_inv_cancel_right _ _ hdt]
      _ = Cᵀ * (Dᵀ)⁻¹ := by rw [h2, ← mul_assoc, nonsing_inv_mul _ hd, one_mul]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul,
    nonsing_inv_mul_cancel_right _ _ hd, mul_nonsing_inv_cancel_left _ _ hd]
  rw [hA, hC, transpose_nonsing_inv]
  congr 1
  noncomm_ring

/-- Section 3.2: the paper's decomposition `S = S₁ S₂ S₃` with `S₂ = (D⁻¹, 0; 0, D)` and
`S₃ = (I, 0; CD⁻¹, I)` holds for `2 × 2` symplectic matrices with `D ≠ 0`. -/
theorem decomposition_two {A B C D : Matrix (Fin 1) (Fin 1) ℝ}
    (hS : fromBlocks A B C D ∈ symplecticGroup (Fin 1) ℝ) (hD : IsUnit D) :
    fromBlocks A B C D =
      fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks D⁻¹ 0 0 D * fromBlocks 1 0 (C * D⁻¹) 1 := by
  have ht (M : Matrix (Fin 1) (Fin 1) ℝ) : Mᵀ = M := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hc (M N : Matrix (Fin 1) (Fin 1) ℝ) : M * N = N * M := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  rw [decomposition hS hD, ht, hc D⁻¹ C]

/-- Section 3.2: for `4 × 4` matrices the paper's decomposition fails: `S = (D⁻ᵀ, 0; 0, D)` with
`D = (1 1; 0 1)` is symplectic, and its `S₁ S₂ S₃ = (D⁻¹, 0; 0, D)` is not `S`. -/
theorem decomposition_as_printed_false :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ, fromBlocks A B C D ∈ symplecticGroup (Fin 2) ℝ ∧
      IsUnit D ∧
      fromBlocks A B C D ≠
        fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks D⁻¹ 0 0 D * fromBlocks 1 0 (C * D⁻¹) 1 := by
  have hinv : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1, -1; 0, 1] :=
    inv_eq_left_inv (by simp [one_fin_two])
  refine ⟨!![1, 0; -1, 1], 0, 0, !![1, 1; 0, 1], ?_, ?_, ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [isUnit_iff_isUnit_det]; simp [det_fin_two]
  · intro h
    have := congrFun (congrFun h (Sum.inl 1)) (Sum.inl 0)
    simp [hinv] at this

end Decomposition

/-! ## Section 4: the extended Heisenberg algebra -/

section Extended

/-- The Heisenberg algebra extended by Schönberg's idempotent: `[D, Q] = 1`, `E² = E`, `DE = 0`
and `EQ = 0`, where `D = iP/ħ`. -/
structure IsExtended {A : Type*} [Ring A] (Q D E : A) : Prop where
  ccr : D * Q - Q * D = 1
  idem : E * E = E
  DE : D * E = 0
  EQ : E * Q = 0

variable {A : Type*} [Ring A] {Q D E : A}

theorem E_mul_pow (h : IsExtended Q D E) (n i : ℕ) :
    E * D ^ n * Q ^ i * E = if n = i then (n.factorial : A) * E else 0 := by
  have hDQ1 : D * Q = Q * D + 1 := by rw [← h.ccr]; abel
  have hDQ (j : ℕ) : D * Q ^ (j + 1) = Q ^ (j + 1) * D + (j + 1) • Q ^ j := by
    induction j with
    | zero => simp [hDQ1]
    | succ j ih =>
      calc D * Q ^ (j + 1 + 1) = (D * Q ^ (j + 1)) * Q := by rw [pow_succ _ (j + 1), mul_assoc]
        _ = (Q ^ (j + 1) * D + (j + 1) • Q ^ j) * Q := by rw [ih]
        _ = Q ^ (j + 1) * (D * Q) + (j + 1) • Q ^ (j + 1) := by
          rw [add_mul, mul_assoc, smul_mul_assoc, ← pow_succ]
        _ = Q ^ (j + 1 + 1) * D + (j + 1 + 1) • Q ^ (j + 1) := by
          rw [hDQ1, mul_add, mul_one, ← mul_assoc, ← pow_succ, add_assoc, ← succ_nsmul']
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [h.idem]
    | succ i => simp [pow_succ', ← mul_assoc, h.EQ]
  | succ n ih =>
    cases i with
    | zero => simp [pow_succ, mul_assoc, h.DE]
    | succ j =>
      calc E * D ^ (n + 1) * Q ^ (j + 1) * E = E * D ^ n * (D * Q ^ (j + 1)) * E := by
            simp only [pow_succ, mul_assoc]
        _ = E * D ^ n * (Q ^ (j + 1) * D + (j + 1) • Q ^ j) * E := by rw [hDQ]
        _ = E * D ^ n * Q ^ (j + 1) * (D * E) + (j + 1) • (E * D ^ n * Q ^ j * E) := by
            simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]
        _ = (j + 1) • (E * D ^ n * Q ^ j * E) := by rw [h.DE]; simp
        _ = _ := by
          rw [ih j]
          by_cases hnj : n = j
          · subst hnj
            simp [Nat.factorial_succ, nsmul_eq_mul, mul_assoc]
          · simp [hnj]

/-- Section 5.2, (28)–(29): the unnormalised products `Q^m E D^n`, which are the paper's `E^{mn}`
without the factor `(m! n!)^{-1/2}`, multiply as `(Q^m E D^n)(Q^i E D^j) = δₙᵢ n! Q^m E D^j`, so
that the normalised ones satisfy `E^{mn} E^{ij} = δₙᵢ E^{mj}`. The `n!` is essential: for
`m = j = 0` and `n = i = 2` the product is `2E`. -/
theorem unit_mul (h : IsExtended Q D E) (m n i j : ℕ) :
    (Q ^ m * E * D ^ n) * (Q ^ i * E * D ^ j) =
      if n = i then (n.factorial : A) * (Q ^ m * E * D ^ j) else 0 := by
  have := E_mul_pow h n i
  calc (Q ^ m * E * D ^ n) * (Q ^ i * E * D ^ j) = Q ^ m * (E * D ^ n * Q ^ i * E) * D ^ j := by
        simp only [mul_assoc]
    _ = _ := by
      rw [this]
      split_ifs
      · rw [← mul_assoc, ← (Nat.cast_commute _ _).eq, mul_assoc, mul_assoc, mul_assoc]
      · simp

/-- The Schrödinger representation of the extended algebra on `ℂ[x]`: `Q = x`, `D = d/dx`, and
`E f = f(0)`, the projection onto the constants, Dirac's standard ket. -/
noncomputable def evalZero : Module.End ℂ (Polynomial ℂ) where
  toFun f := Polynomial.C (f.eval 0)
  map_add' f g := by simp
  map_smul' a f := by simp [Polynomial.smul_eq_C_mul]

theorem schrodinger_ext :
    IsExtended (LinearMap.mulLeft ℂ Polynomial.X : Module.End ℂ (Polynomial ℂ))
      Polynomial.derivative evalZero ∧ evalZero ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact LinearMap.ext fun f => by simp [Polynomial.derivative_mul]
  · exact LinearMap.ext fun f => by simp [evalZero]
  · exact LinearMap.ext fun f => by simp [evalZero]
  · exact LinearMap.ext fun f => by simp [evalZero]
  · intro h
    have := congrArg (fun F : Module.End ℂ (Polynomial ℂ) => F 1) h
    simp [evalZero] at this

/-- Section 5.2: the rule `E^{mn} E^{ij} = δ^{jm} E^{in}` the paper prints, the multiplication
reversed, fails for
`(m, n, i, j) = (0, 1, 1, 0)`, where it gives `E^{01} E^{10} = E^{11}` and `unit_mul` gives
`E^{00}`; the normalising factors are all `1`, and on `1` the two sides give `1` and `0`. -/
theorem unit_mul_as_printed_false :
    let Q : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X
    let D : Module.End ℂ (Polynomial ℂ) := Polynomial.derivative
    let E := evalZero
    (Q ^ 0 * E * D ^ 1) * (Q ^ 1 * E * D ^ 0) ≠ Q ^ 1 * E * D ^ 1 := by
  intro Q D E h
  have := congrArg (fun F : Module.End ℂ (Polynomial ℂ) => F 1) h
  simp [Q, D, E, evalZero] at this

end Extended

/-! ## Section 5.3: boson operators -/

/-- Section 5.3, (32)–(33): `a = (Q + D)/√2` and `a† = (Q - D)/√2` satisfy `[a, a†] = 1`, and
with `P = -iD` (`ħ = 1`) the Weyl harmonic oscillator `(Q² + P²)/2` is `a† a + ½`. Only the
commutation relations: nothing here proves that `V` of (36) is the vacuum projector `|0⟩⟨0|` or
that `a†` is the adjoint of `a`. -/
theorem boson {A : Type*} [Ring A] [Algebra ℂ A] (Q D : A) (h : D * Q - Q * D = 1) :
    let a := ((Real.sqrt 2 : ℂ)⁻¹) • (Q + D)
    let ad := ((Real.sqrt 2 : ℂ)⁻¹) • (Q - D)
    let P := (-I) • D
    a * ad - ad * a = 1 ∧ (1 / 2 : ℂ) • (Q * Q + P * P) = ad * a + (1 / 2 : ℂ) • 1 := by
  intro a ad P
  have hDQ : D * Q = Q * D + 1 := by rw [← h]; abel
  have hDQx (Z : A) : D * (Q * Z) = Q * (D * Z) + Z := by
    rw [← mul_assoc, hDQ, add_mul, one_mul, mul_assoc]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [a, ad, P, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, mul_sub,
    sub_mul, hDQ, smul_add, smul_sub, hs, neg_mul_neg, I_mul_I]
  constructor <;> module

/-! ## Section 6: the lens system and the double cover -/

/-- Section 6.1, (42)–(43): a thin lens of focal length `f` between two free flights of length `f`
is the symplectic matrix `S = (0 f; -1/f 0)`, and `S² = -1`, `S⁴ = 1`. -/
theorem lens (f : ℝ) (hf : f ≠ 0) :
    !![1, f; 0, 1] * !![1, 0; -1 / f, 1] * !![1, f; 0, 1] = !![0, f; -1 / f, 0] ∧
      (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = -1 ∧
      (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = 1 := by
  have hS : (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = -1 := by
    rw [sq, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hf]
    field_simp
  refine ⟨?_, ?_, hS, ?_⟩
  · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hf] <;> field_simp <;> ring
  · rw [Matrix.det_fin_two_of]
    field_simp
    ring
  · rw [show 4 = 2 * 2 from rfl, pow_mul, hS]
    simp

section Fock

open Polynomial

/-- A Fock model of the lift of the rotation by `θ` of phase space, on `ℂ[z]` (`a = d/dz`,
`a† = z`, `N = z d/dz`, the constant `1` the vacuum vector `|0⟩`, whose projector `|0⟩⟨0|` is the
`V` of (36), related to `E` by (39)):
`zⁿ ↦ e^{-iθ(n + ½)} zⁿ`, i.e. `e^{-iθ(N + ½)}`, generated by the harmonic oscillator
`(Q² + P²)/2 = N + ½`. This models (51) and the paragraph after it on p. 21; it does not identify
this operator with the paper's kernel lift of the lens matrices. -/
noncomputable def rotate (θ : ℝ) : Module.End ℂ ℂ[X] :=
  exp (-(I * θ / 2)) • (aeval (C (exp (-(I * θ))) * X : ℂ[X])).toLinearMap

/-- The coefficients of `f(w z)` are those of `f` times `wⁿ`. -/
theorem coeff_aeval_C_mul_X (w : ℂ) (f : ℂ[X]) (n : ℕ) :
    (aeval (C w * X) f).coeff n = w ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial k c =>
    rw [aeval_monomial, mul_pow, ← C_pow, ← mul_assoc, Polynomial.algebraMap_eq, ← C_mul,
      coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 <;> subst_vars <;> simp_all [mul_comm]

theorem rotate_coeff (θ : ℝ) (f : ℂ[X]) (n : ℕ) :
    (rotate θ f).coeff n = exp (-(I * θ * (n + 1 / 2))) * f.coeff n := by
  rw [rotate, LinearMap.smul_apply, coeff_smul, AlgHom.toLinearMap_apply, coeff_aeval_C_mul_X,
    smul_eq_mul, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  ring

theorem rotate_add (θ φ : ℝ) : rotate (θ + φ) = rotate θ * rotate φ := by
  refine LinearMap.ext fun f => Polynomial.ext fun n => ?_
  rw [Module.End.mul_apply, rotate_coeff, rotate_coeff, rotate_coeff, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The lift covers the rotation, acting by its inverse: `U a U⁻¹ = e^{iθ} a`, i.e.
`U a = e^{iθ} a U`, and `U a† = e^{-iθ} a† U`, which say `U⁻¹ (Q, P) U = S_θ (Q, P)`. The paper's
(15) writes `M_s (Q, P) M_s⁻¹ = S (Q, P)`; at `θ = π/2`, `f = 1` this gives `U Q U⁻¹ = -P` where
(42) gives `+P`. The two conventions agree at `θ = π` and `2π`. -/
theorem rotate_cover (θ : ℝ) :
    rotate θ * derivative = exp (I * θ) • (derivative * rotate θ) ∧
      rotate θ * LinearMap.mulLeft ℂ X = exp (-(I * θ)) • (LinearMap.mulLeft ℂ X * rotate θ) := by
  have he (n : ℕ) : exp (-(I * θ * ((n + 1 : ℕ) + 1 / 2))) =
      exp (-(I * θ * (n + 1 / 2))) * exp (-(I * θ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨LinearMap.ext fun f => Polynomial.ext fun n => ?_,
    LinearMap.ext fun f => Polynomial.ext fun n => ?_⟩
  · simp only [Module.End.mul_apply, LinearMap.smul_apply, coeff_smul, smul_eq_mul,
      rotate_coeff, coeff_derivative]
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, he]
    rw [show exp (I * θ) * (exp (-(I * θ * (n + 1 / 2))) * exp (-(I * θ)) * f.coeff (n + 1) *
        ((n + 1 : ℕ) : ℂ)) = exp (-(I * θ * (n + 1 / 2))) * (f.coeff (n + 1) * ((n + 1 : ℕ) : ℂ)) *
        (exp (I * θ) * exp (-(I * θ))) by ring, ← Complex.exp_add]
    simp
  · simp only [Module.End.mul_apply, LinearMap.smul_apply, coeff_smul, smul_eq_mul,
      rotate_coeff, LinearMap.mulLeft_apply]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_X_mul, coeff_X_mul, rotate_coeff, he]
      ring

/-- Section 6.4, in the Fock model: the rotation by `2π` is the identity of phase space, and its
lift is `-1`. -/
theorem rotate_two_pi : rotate (2 * Real.pi) = -1 := by
  refine LinearMap.ext fun f => Polynomial.ext fun n => ?_
  have : exp (-(I * ((2 * Real.pi : ℝ) : ℂ) * (n + 1 / 2))) = -1 := by
    rw [show -(I * ((2 * Real.pi : ℝ) : ℂ) * (n + 1 / 2)) =
        ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * I) + Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  rw [rotate_coeff, this]
  simp

/-- Section 6.1, p. 21, in the Fock model: the half turn `S² = -1` lifts to `-i` on the even
states and `i` on the odd ones, the phases of the paper's `M_s² E = -i E` and `M_s² Q E = i Q E`:
the Gouy phase `π/2`. The paper's `E` is the constant wave function, which is not normalisable;
it matches the even states, and `Q E` the odd ones, only by parity. -/
theorem rotate_pi (n : ℕ) : rotate Real.pi (X ^ n) = (-I * (-1) ^ n) • X ^ n := by
  refine Polynomial.ext fun m => ?_
  rw [rotate_coeff, coeff_smul, coeff_X_pow, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [show -(I * (Real.pi : ℂ) * (m + 1 / 2)) = (m : ℂ) * (-(Real.pi * I)) + -(Real.pi / 2 * I)
        by ring, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp [inv_I, mul_comm]
  · simp

/-- The rephased family `e^{-iθN}` implements the same rotations on `a` and `a†` and is `1` at
`2π`. It is an implementer of the rotations, not another metaplectic lift: the sign of
`rotate_two_pi` comes from the zero-point `½` of the Weyl ordering. -/
theorem rotate_normal_two_pi :
    (∀ θ : ℝ, exp (I * θ / 2) • rotate θ * derivative =
      exp (I * θ) • (derivative * (exp (I * θ / 2) • rotate θ)) ∧
      exp (I * θ / 2) • rotate θ * LinearMap.mulLeft ℂ X =
        exp (-(I * θ)) • (LinearMap.mulLeft ℂ X * (exp (I * θ / 2) • rotate θ))) ∧
      exp (I * (2 * Real.pi : ℝ) / 2) • rotate (2 * Real.pi) = 1 := by
  refine ⟨fun θ => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := rotate_cover θ
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h1, h2, smul_comm _ (exp _),
      smul_comm _ (exp (-(I * θ)))]
    exact ⟨rfl, rfl⟩
  · rw [rotate_two_pi, show I * ((2 * Real.pi : ℝ) : ℂ) / 2 = Real.pi * I by push_cast; ring,
      Complex.exp_pi_mul_I]
    simp

end Fock

/-- Section 2.2, (1)–(2): read with `gᵢᵢ = Q(eᵢ)`, as in the Pauli and Dirac examples, the
relation `eᵢ eⱼ + eⱼ eᵢ = gᵢⱼ` the paper prints for `⊗E/(x ⊗ x - Q(x))` forces the image of `Q(eᵢ)`
in the algebra to vanish; the algebra has `eᵢ eⱼ + eⱼ eᵢ = 2gᵢⱼ`. With the polar form
`g(v, v) = 2Q(v)` instead, (1) holds. This concludes only that the mapped scalar is zero. -/
theorem clifford_as_printed {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (q : QuadraticForm R M) (v : M)
    (h : CliffordAlgebra.ι q v * CliffordAlgebra.ι q v + CliffordAlgebra.ι q v *
      CliffordAlgebra.ι q v = algebraMap R _ (q v)) :
    algebraMap R (CliffordAlgebra q) (q v) = 0 := by
  rw [CliffordAlgebra.ι_sq_scalar] at h
  simpa using h

end DisCoLean.FernandesHiley
