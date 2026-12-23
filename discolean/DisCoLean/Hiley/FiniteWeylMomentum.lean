import DisCoLean.Hiley.FiniteWeyl
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The momentum points of the finite Weyl algebra and the uncertainty relation

D. J. Bohm, P. G. Davies and B. J. Hiley, *Algebraic quantum mechanics and pregeometry* (written
1981, published 2006, [arXiv:quant-ph/0612002](https://arxiv.org/abs/quant-ph/0612002)), sections 4
to 6, on the algebra `C₂ⁿ` of `DisCoLean.Hiley.FiniteWeyl`. The idempotents `ε'ⱼⱼ` of the generator
`e¹₀` are the momentum points, labelled by `X' = P`; the transformation `Z` takes the position
points to them, as a Fourier transform; kets are the left ideals `εᵢ₀`; and over `ℂ` the generators
are exponentials of `X` and `P`, which are Hermitian and obey the uncertainty relation.

Here the field is any `K` and `ω` any primitive `n`-th root of unity in it, except in the last
section, over `ℂ` with `ω = exp(2πi/n)`; the statements are in `DisCoLean.Statements.HileyMomentum`.

Two equations are wrong as printed and are proved so, each next to its corrected form: (30), whose
sign should be `+`; and (31), whose prefactor should be `1/n²`. The limit (32) is about `n → ∞` and
is not formalised; the caveat that no finite `n` attains it, since a commutator has trace zero, is
proved.
-/

open FreeAlgebra Matrix DisCoLean.Hiley.FiniteWeyl

namespace DisCoLean.Hiley.FiniteWeylMomentum

variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

section General

variable (ω : K)

/-! ## Section 4: the momentum points -/

/-- The momentum points `ε'ⱼⱼ = (1/n) ∑ₖ ω^{-jk} eᵏ₀`, equation (22). The paper prints it for
`ε'₀₀` with a free index `i`; this is the reading for `ε'ᵢᵢ`, which (23) then translates. -/
def eps' (j : ZMod n) : Weyl n ω := (n : K)⁻¹ • ∑ k, w ω (-(j * k)) • e ω k 0

variable (n) in
/-- The momentum operator `P = X' = ∑ⱼ j ε'ⱼⱼ`, equation (26). -/
def X' : Weyl n ω := ∑ j, (j.val : K) • eps' ω j

variable (n) in
/-- The transformation `Z = c ∑ᵢⱼₖ ω^{j(i-k)} e^{j-i}ₖ` of equation (28), whose prefactor
`c = n^{-3/2}` is a parameter here. -/
def Z (c : K) : Weyl n ω := c • ∑ i, ∑ j, ∑ k, w ω (j * (i - k)) • e ω (j - i) k

/-- The momentum ket `|Pⱼ⟩ = c ∑ᵢ ω^{ij} |xᵢ⟩` of equation (38), with `|xᵢ⟩ = εᵢ₀` and the
prefactor `c = n^{-1/2}` a parameter. -/
def ketP (c : K) (j : ZMod n) : Weyl n ω := c • ∑ i, w ω (i * j) • eps ω i 0

theorem mul_single_mul_apply (M N : Matrix (ZMod n) (ZMod n) K) (i j x y : ZMod n) :
    (M * Matrix.single i j (1 : K) * N) x y = M x i * N j y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · simp

theorem toMatrix_eps'_apply (hω : IsPrimitiveRoot ω n) (j x y : ZMod n) :
    toMatrix ω hω.pow_eq_one (eps' ω j) x y = (n : K)⁻¹ * w ω (-(j * (y - x))) := by
  have h : ∀ k : ZMod n, (x + k = y) = (k = y - x) := fun k =>
    propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  simp only [eps', map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, toMatrix_e_apply,
    smul_eq_mul, h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_zero,
    w_zero, mul_one]

variable (n) in
/-- The Fourier matrix `F x y = ω^{xy}`. -/
def fourier : Matrix (ZMod n) (ZMod n) K := Matrix.of fun x y => w ω (x * y)

variable (n) in
/-- The conjugate Fourier matrix `F̄ x y = ω^{-xy}`. -/
def fourierBar : Matrix (ZMod n) (ZMod n) K := Matrix.of fun x y => w ω (-(x * y))

theorem fourier_mul (hω : IsPrimitiveRoot ω n) :
    fourier n ω * fourierBar n ω = (n : K) • 1 ∧ fourierBar n ω * fourier n ω = (n : K) • 1 := by
  have h1 := hω.pow_eq_one
  constructor <;> ext x z <;>
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · have hy (y : ZMod n) : fourier n ω x y * fourierBar n ω y z = w ω (y * (x - z)) := by
      simp only [fourier, fourierBar, Matrix.of_apply]; rw [← w_add h1]; congr 1; ring
    simp only [hy, sum_w hω, sub_eq_zero]
    by_cases hxz : x = z <;> simp [hxz]
  · have hy (y : ZMod n) : fourierBar n ω x y * fourier n ω y z = w ω (y * (z - x)) := by
      simp only [fourier, fourierBar, Matrix.of_apply]; rw [← w_add h1]; congr 1; ring
    simp only [hy, sum_w hω, sub_eq_zero]
    by_cases hxz : x = z
    · simp [hxz]
    · simp [hxz, Ne.symm hxz]

theorem toMatrix_Z (hω : IsPrimitiveRoot ω n) (c : K) :
    toMatrix ω hω.pow_eq_one (Z n ω c) = (c * n) • fourier n ω := by
  have h1 := hω.pow_eq_one
  ext x y
  have step (i j k : ZMod n) : toMatrix ω h1 (w ω (j * (i - k)) • e ω (j - i) k) x y =
      if i = x + j - y then w ω (j * (x + j - y - k)) * w ω (y * k) else 0 := by
    rw [map_smul, Matrix.smul_apply, toMatrix_e_apply, smul_eq_mul]
    by_cases h : i = x + j - y
    · subst h; rw [if_pos (by ring), if_pos rfl]
    · rw [if_neg (fun h' => h (by rw [← h']; ring)), if_neg h, mul_zero]
  have inner (j : ZMod n) : ∑ i, ∑ k, (if i = x + j - y then
      w ω (j * (x + j - y - k)) * w ω (y * k) else 0) =
      w ω (j * (x + j - y)) * (if y = j then (n : K) else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hk (k : ZMod n) : w ω (j * (x + j - y - k)) * w ω (y * k) =
        w ω (j * (x + j - y)) * w ω (k * (y - j)) := by
      rw [← w_add h1, ← w_add h1]; congr 1; ring
    simp only [hk, ← Finset.mul_sum, sum_w hω, sub_eq_zero]
  rw [Z, map_smul, Matrix.smul_apply, map_sum, Matrix.sum_apply, smul_eq_mul]
  simp only [map_sum, Matrix.sum_apply, step]
  rw [Finset.sum_comm]
  simp only [inner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.smul_apply, fourier, Matrix.of_apply, smul_eq_mul]
  rw [show y * (x + y - y) = x * y by ring]; ring

/-- Equations (27) and (28): `Z` is invertible and `Z εⱼⱼ Z⁻¹ = ε'ⱼⱼ`, for any nonzero
prefactor. -/
theorem Z_conj (hω : IsPrimitiveRoot ω n) {c : K} (hc : c ≠ 0) :
    ∃ U : (Weyl n ω)ˣ, (U : Weyl n ω) = Z n ω c ∧
      ∀ j : ZMod n, U * eps ω j j * ↑U⁻¹ = eps' ω j := by
  have h1 := hω.pow_eq_one
  have hn := natCast_ne_zero hω
  obtain ⟨hFFb, hFbF⟩ := fourier_mul ω hω
  obtain ⟨V, hV⟩ := toMatrix_surjective ω hω (((c * n)⁻¹ * (n : K)⁻¹) • fourierBar n ω)
  have hs : c * n * ((c * n)⁻¹ * (n : K)⁻¹) * n = 1 := by field_simp
  have hs' : (c * n)⁻¹ * (n : K)⁻¹ * (c * n) * n = 1 := by field_simp
  have hZV : Z n ω c * V = 1 := by
    apply toMatrix_injective ω hω
    rw [map_mul, toMatrix_Z ω hω, hV, smul_mul_smul_comm, hFFb, smul_smul, hs, one_smul, map_one]
  have hVZ : V * Z n ω c = 1 := by
    apply toMatrix_injective ω hω
    rw [map_mul, toMatrix_Z ω hω, hV, smul_mul_smul_comm, hFbF, smul_smul, hs', one_smul, map_one]
  refine ⟨⟨Z n ω c, V, hZV, hVZ⟩, rfl, fun j => ?_⟩
  apply toMatrix_injective ω hω
  change toMatrix ω h1 (Z n ω c * eps ω j j * V) = _
  rw [map_mul, map_mul, toMatrix_Z ω hω, hV, toMatrix_eps ω hω]
  ext x y
  rw [mul_single_mul_apply, toMatrix_eps'_apply ω hω]
  simp only [Matrix.smul_apply, fourier, fourierBar, Matrix.of_apply, smul_eq_mul]
  rw [show w ω (-(j * (y - x))) = w ω (x * j) * w ω (-(j * y)) by
    rw [← w_add h1]; congr 1; ring]
  field_simp

theorem X'_conj (hω : IsPrimitiveRoot ω n) (U : (Weyl n ω)ˣ)
    (hU : ∀ j : ZMod n, U * eps ω j j * ↑U⁻¹ = eps' ω j) : X' n ω = U * X n ω * ↑U⁻¹ := by
  simp only [X', X, ← hU, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem toMatrix_ketP (hω : IsPrimitiveRoot ω n) (c : K) (j x y : ZMod n) :
    toMatrix ω hω.pow_eq_one (ketP ω c j) x y = if y = 0 then c * w ω (x * j) else 0 := by
  simp [ketP, toMatrix_eps ω hω, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]

/-- Equation (22): the `ε'ⱼⱼ` are another complete set of orthogonal primitive idempotents. -/
theorem eps'_points (hω : IsPrimitiveRoot ω n) (j m : ZMod n) :
    eps' ω j * eps' ω m = (if j = m then eps' ω j else 0) ∧ ∑ k : ZMod n, eps' ω k = 1 ∧
      eps' ω j ≠ 0 ∧ ∀ A : Weyl n ω, ∃ c : K, eps' ω j * A * eps' ω j = c • eps' ω j := by
  obtain ⟨U, -, hU⟩ := Z_conj ω hω (one_ne_zero (α := K))
  have hc := conj_eps ω hω U
  refine ⟨?_, ?_, fun h => ?_, fun A => ?_⟩
  · rw [← hU j, ← hU m, hc.1]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [← hU]; exact hc.2.1
  · rw [← hU] at h
    apply (eps_primitive ω hω j).1
    have := congrArg (fun a : Weyl n ω => (↑U⁻¹ : Weyl n ω) * a * (U : Weyl n ω)) h
    simpa [mul_assoc] using this
  · rw [← hU j]; exact hc.2.2 j A

/-- Equation (23): `ε'ⱼⱼ = e⁰ⱼ ε'₀₀ e⁰₋ⱼ`, so `T' = e⁰₁` translates the momentum points. -/
theorem eps'_eq (hω : ω ^ n = 1) (j : ZMod n) :
    eps' ω j = e ω 0 j * eps' ω 0 * e ω 0 (-j) := by
  simp only [eps', Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    e_mul_e ω hω, smul_smul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp [w_zero]

/-- Equation (24): `X' ε'ⱼⱼ = j ε'ⱼⱼ`. The paper's (25) is about `ε'ⱼₘ`, which it does not
define. -/
theorem X'_mul_eps' (hω : IsPrimitiveRoot ω n) (j : ZMod n) :
    X' n ω * eps' ω j = (j.val : K) • eps' ω j := by
  obtain ⟨U, -, hU⟩ := Z_conj ω hω (one_ne_zero (α := K))
  rw [X'_conj ω hω U hU, ← hU j]
  calc ↑U * X n ω * ↑U⁻¹ * (↑U * eps ω j j * ↑U⁻¹) = ↑U * (X n ω * eps ω j j) * ↑U⁻¹ := by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = _ := by rw [X_mul_eps_self ω hω, mul_smul_comm, smul_mul_assoc]

/-- Equation (26): `X' = (1/n) ∑ⱼₖ j ω^{-jk} eᵏ₀`. -/
theorem X'_eq : X' n ω = (n : K)⁻¹ • ∑ j, ∑ k, ((j.val : K) * w ω (-(j * k))) • e ω k 0 := by
  simp only [X', eps', Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

/-- The commutator of `X` and `P = X'` as printed in equation (31), with prefactor `1/n`. The
coefficient `s - j` is an integer, `j` and `s` being labels in `0, …, n - 1`. -/
def commutatorAsPrinted (c : K) : Weyl n ω :=
  c • ∑ j, ∑ k, ∑ r, ∑ s, (((s.val : K) - j.val) * r.val * w ω (r * (s - j)) * w ω (-(j * k))) •
    e ω (j - s) k

theorem toMatrix_X'_apply (hω : IsPrimitiveRoot ω n) (x y : ZMod n) :
    toMatrix ω hω.pow_eq_one (X' n ω) x y =
      (n : K)⁻¹ * ∑ j : ZMod n, (j.val : K) * w ω (j * (x - y)) := by
  simp only [X', map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    toMatrix_eps'_apply ω hω, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -(j * (y - x)) = j * (x - y) by ring]; ring

theorem toMatrix_commutator_apply (hω : IsPrimitiveRoot ω n) (x y : ZMod n) :
    toMatrix ω hω.pow_eq_one (X n ω * X' n ω - X' n ω * X n ω) x y =
      ((x.val : K) - y.val) * ((n : K)⁻¹ * ∑ j : ZMod n, (j.val : K) * w ω (j * (x - y))) := by
  rw [map_sub, map_mul, map_mul, toMatrix_X ω hω, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, toMatrix_X'_apply ω hω]
  ring

/-- `∑ⱼ j ωʲ (ω - 1) = n`, so the sum is nonzero. -/
theorem sum_val_w (hω : IsPrimitiveRoot ω n) (hn : 2 ≤ n) :
    (∑ j : ZMod n, (j.val : K) * w ω j) * (ω - 1) = n := by
  have h1 := hω.pow_eq_one
  have : Fact (1 < n) := ⟨hn⟩
  have hsum : ∑ j : ZMod n, w ω j = 0 := by
    have := sum_w hω 1
    simpa [one_ne_zero] using this
  have hval (j : ZMod n) : (((j - 1).val : ℕ) : K) = j.val - 1 + if j = 0 then (n : K) else 0 := by
    by_cases hj : j = 0
    · subst hj
      rw [zero_sub, ZMod.val_neg_of_ne_zero, ZMod.val_one, if_pos rfl, ZMod.val_zero,
        Nat.cast_sub (by omega)]
      · push_cast; ring
    · have hle : (1 : ZMod n).val ≤ j.val := by
        rw [ZMod.val_one]; exact Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero j).2 hj)
      rw [ZMod.val_sub hle, ZMod.val_one, if_neg hj, Nat.cast_sub (by rwa [ZMod.val_one] at hle)]
      push_cast; ring
  have hω' : (∑ j : ZMod n, (j.val : K) * w ω j) * ω =
      ∑ j : ZMod n, (((j - 1).val : ℕ) : K) * w ω j := by
    rw [Finset.sum_mul]
    calc ∑ j : ZMod n, (j.val : K) * w ω j * ω = ∑ j : ZMod n, (j.val : K) * w ω (j + 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [w_add h1, w_one h1, mul_assoc]
      _ = ∑ j : ZMod n, (((j - 1).val : ℕ) : K) * w ω (j - 1 + 1) :=
          (Equiv.sum_comp (Equiv.subRight 1) (fun j => (j.val : K) * w ω (j + 1))).symm
      _ = _ := by simp
  rw [mul_sub, mul_one, hω']
  simp only [hval, add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hsum, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, w_zero]
  ring

theorem commutator_ne_zero (hω : IsPrimitiveRoot ω n) (hn : 2 ≤ n) :
    X n ω * X' n ω - X' n ω * X n ω ≠ 0 := by
  have : Fact (1 < n) := ⟨hn⟩
  intro h
  have h10 := congrArg (fun A => toMatrix ω hω.pow_eq_one A 1 0) h
  simp only [toMatrix_commutator_apply ω hω, map_zero, Matrix.zero_apply, sub_zero, mul_one,
    ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul] at h10
  have hS := sum_val_w ω hω hn
  rw [(mul_eq_zero.1 h10).resolve_left (inv_ne_zero (natCast_ne_zero hω)), zero_mul] at hS
  exact natCast_ne_zero hω hS.symm

/-- Equation (31) with the prefactor `1/n²`. -/
theorem commutator_X_X' (hω : IsPrimitiveRoot ω n) :
    X n ω * X' n ω - X' n ω * X n ω = commutatorAsPrinted ω ((n : K)⁻¹ ^ 2) := by
  have h1 := hω.pow_eq_one
  apply toMatrix_injective ω hω
  ext x y
  rw [toMatrix_commutator_apply ω hω]
  have step (j k s : ZMod n) : toMatrix ω h1 (e ω (j - s) k) x y =
      if s = x + j - y then w ω (y * k) else 0 := by
    rw [toMatrix_e_apply]
    by_cases h : s = x + j - y
    · subst h; rw [if_pos (by ring), if_pos rfl]
    · rw [if_neg (fun h' => h (by rw [← h']; ring)), if_neg h]
  simp only [commutatorAsPrinted, map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, step, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hj (j : ZMod n) : ∑ k : ZMod n, ∑ r : ZMod n,
      ((((x + j - y).val : K) - j.val) * r.val * w ω (r * (x + j - y - j)) * w ω (-(j * k))) *
        w ω (y * k) =
      (∑ r : ZMod n, (((x + j - y).val : K) - j.val) * r.val * w ω (r * (x + j - y - j))) *
        (if y = j then (n : K) else 0) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hk (k : ZMod n) : (((x + j - y).val : K) - j.val) * r.val * w ω (r * (x + j - y - j)) *
        w ω (-(j * k)) * w ω (y * k) = (((x + j - y).val : K) - j.val) * r.val *
        w ω (r * (x + j - y - j)) * w ω (k * (y - j)) := by
      rw [mul_assoc _ (w ω _), ← w_add h1]; congr 2; ring
    simp only [hk, ← Finset.mul_sum, sum_w hω, sub_eq_zero]
  simp only [hj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    add_sub_cancel_right]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  field_simp [natCast_ne_zero hω]

/-- Equation (31) as printed, with prefactor `1/n`, fails for `n ≥ 2` in characteristic zero. In
characteristic `2` with `n = 3` the two prefactors are both `1`. -/
theorem commutator_X_X'_as_printed [CharZero K] (hω : IsPrimitiveRoot ω n) (hn : 2 ≤ n) :
    X n ω * X' n ω - X' n ω * X n ω ≠ commutatorAsPrinted ω (n : K)⁻¹ := by
  intro h
  have hlin (c : K) : commutatorAsPrinted ω c = c • commutatorAsPrinted ω (n := n) 1 := by
    simp [commutatorAsPrinted]
  have h2 : commutatorAsPrinted ω (n : K)⁻¹ = commutatorAsPrinted ω ((n : K)⁻¹ ^ 2) :=
    h.symm.trans (commutator_X_X' ω hω)
  rw [hlin (n : K)⁻¹, hlin ((n : K)⁻¹ ^ 2)] at h2
  have hn0 := natCast_ne_zero hω
  have hn1 : (n : K) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  have hT : commutatorAsPrinted ω (n := n) 1 = 0 := by
    have : ((n : K)⁻¹ - (n : K)⁻¹ ^ 2) • commutatorAsPrinted ω (n := n) 1 = 0 := by
      rw [sub_smul, h2, sub_self]
    refine (smul_eq_zero.1 this).resolve_left ?_
    rw [sq, ← mul_one_sub]
    refine mul_ne_zero (inv_ne_zero hn0) (sub_ne_zero.2 fun h' => hn1 ?_)
    rw [eq_comm, inv_eq_one] at h'; exact h'
  apply commutator_ne_zero ω hω hn
  rw [h, hlin, hT, smul_zero]

/-- A caveat to equation (32), not a refutation: the paper's `[X, P] = i` concerns the limit
`n → ∞`, taken by replacing sums with integrals, which is not formalised. At every finite `n` no
commutator in `C₂ⁿ` is a nonzero scalar, since its image has trace zero, so the limit cannot be
reached at any finite stage. -/
theorem commutator_ne_scalar [CharZero K] (hω : IsPrimitiveRoot ω n) (A B : Weyl n ω) {c : K}
    (hc : c ≠ 0) : A * B - B * A ≠ algebraMap K _ c := by
  intro h
  have := congrArg (fun M => Matrix.trace (toMatrix ω hω.pow_eq_one M)) h
  simp only [map_sub, map_mul, Matrix.trace_sub, AlgHom.commutes] at this
  rw [Matrix.trace_mul_comm (toMatrix ω hω.pow_eq_one A), sub_self,
    Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal] at this
  simp [Finset.sum_const, ZMod.card, hc] at this
  exact NeZero.ne n this

/-! ## Section 5: kets -/

/-- Equation (35): `|j + a⟩ = e⁻ᵃ₀ |j⟩`, with `|j⟩ = εⱼ₀`. -/
theorem ket_translate (hω : ω ^ n = 1) (a j : ZMod n) :
    e ω (-a) 0 * eps ω j 0 = eps ω (j + a) 0 := by
  simp only [eps, Finset.mul_sum, mul_smul_comm, e_mul_e ω hω, smul_smul]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  simp only [zero_mul, neg_zero, w_zero, one_mul, zero_add]
  congr 2; ring

/-- Equations (37) and (38): `|Pⱼ⟩ = c ∑ᵢ ω^{ij} |xᵢ⟩ = (c/n) ∑ᵢₖ ω^{ij} e⁻ⁱₖ`, an eigenvector of
`P` translated by `e⁰_b`: `|P_{j+b}⟩ = e⁰_b |Pⱼ⟩`. -/
theorem ketP_spec (hω : IsPrimitiveRoot ω n) (c : K) (j b : ZMod n) :
    ketP ω c j = (c * (n : K)⁻¹) • ∑ i, ∑ k, w ω (i * j) • e ω (-i) k ∧
      X' n ω * ketP ω c j = (j.val : K) • ketP ω c j ∧
      e ω 0 b * ketP ω c j = ketP ω c (j + b) := by
  have h1 := hω.pow_eq_one
  obtain ⟨U, hUZ, hU⟩ := Z_conj ω hω (one_ne_zero (α := K))
  have hket : ketP ω c j = (c * (n : K)⁻¹) • (↑U * eps ω j 0) := by
    apply toMatrix_injective ω hω
    ext x y
    rw [toMatrix_ketP ω hω, map_smul, Matrix.smul_apply, map_mul, hUZ, toMatrix_Z ω hω,
      toMatrix_eps ω hω, smul_eq_mul]
    by_cases hy : y = 0
    · subst hy
      rw [if_pos rfl, Matrix.mul_single_apply_same]
      simp only [Matrix.smul_apply, fourier, Matrix.of_apply, smul_eq_mul]
      field_simp [natCast_ne_zero hω]
    · rw [if_neg hy, Matrix.mul_single_apply_of_ne _ _ _ _ _ hy, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ketP, (left_ideal ω hω).1, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring
  · rw [hket, mul_smul_comm, X'_conj ω hω U hU, smul_comm (j.val : K) (c * (n : K)⁻¹)]
    congr 1
    calc ↑U * X n ω * ↑U⁻¹ * (↑U * eps ω j 0) = ↑U * (X n ω * eps ω j 0) := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = _ := by rw [X_mul_eps ω hω, mul_smul_comm]
  · apply toMatrix_injective ω hω
    ext x y
    rw [map_mul, toMatrix_e, ZMod.val_zero, pow_zero, one_mul, clockM_pow, Matrix.diagonal_mul,
      toMatrix_ketP ω hω, toMatrix_ketP ω hω]
    split_ifs
    · rw [← w_mul h1, mul_left_comm, ← w_add h1, mul_add, add_comm]
    · rw [mul_zero]

/-! ## Section 6: neighbourhood operators -/

/-- Equation (40): the neighbourhood operators `N₊ ψⱼ = ψⱼ₊₁` and `N₋ ψⱼ = ψⱼ₋₁` are `e¹₀` and
`T`. -/
theorem neighbourhood (hω : ω ^ n = 1) (ψ : ZMod n → K) :
    toMatrix ω hω (e ω 1 0) *ᵥ ψ = (fun j => ψ (j + 1)) ∧
      toMatrix ω hω (T n ω) *ᵥ ψ = (fun j => ψ (j - 1)) := by
  constructor <;> funext x <;>
    simp [Matrix.mulVec, dotProduct, toMatrix_e_apply, T, w_zero, sub_eq_add_neg]

end General

/-! ## Over the complex numbers: exponentials and Hermitian operators -/

section Complex

open Complex

variable (ω : ℂ)

variable {ω} in
theorem star_w (hω : IsPrimitiveRoot ω n) (hω' : ω = exp (2 * Real.pi * I / n)) (a : ZMod n) :
    star (w ω a) = w ω (-a) := by
  have hs : star ω = ω⁻¹ := by
    rw [hω', ← Complex.exp_neg]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [w_neg hω.pow_eq_one, w, star_pow, hs, inv_pow]

theorem exp_smul_X (hω : IsPrimitiveRoot ω n) (s : ℂ) :
    NormedSpace.exp (s • toMatrix ω hω.pow_eq_one (X n ω)) =
      Matrix.diagonal fun j : ZMod n => exp (s * j.val) := by
  rw [toMatrix_X ω hω, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext j
  simp [← Complex.exp_eq_exp_ℂ]

/-- The quadratic form of `C` on `e_a + z e_b`. -/
theorem quad_single {m : Type*} [Fintype m] [DecidableEq m] (C : Matrix m m ℂ) {a b : m}
    (hab : a ≠ b) (z : ℂ) :
    star (Pi.single a 1 + z • Pi.single b 1 : m → ℂ) ⬝ᵥ
        (C *ᵥ (Pi.single a 1 + z • Pi.single b 1)) =
      C a a + z * C a b + star z * C b a + star z * z * C b b := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, star_add,
    star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    Pi.star_single, star_one, single_one_dotProduct, Matrix.col_apply, smul_eq_mul]
  ring

/-- Equation (30) corrected: `e⁰₁ = exp(2πiX/n)`. -/
theorem e01_eq_exp (hω : IsPrimitiveRoot ω n) (hω' : ω = exp (2 * Real.pi * I / n)) :
    toMatrix ω hω.pow_eq_one (e ω 0 1) =
      NormedSpace.exp ((2 * Real.pi * I / n) • toMatrix ω hω.pow_eq_one (X n ω)) := by
  ext x y
  rw [toMatrix_e_apply, exp_smul_X ω hω, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos (add_zero x), if_pos rfl, mul_one, w, hω', ← Complex.exp_nat_mul]
    congr 1; ring
  · rw [if_neg (by simpa using h), if_neg h]

/-- Equation (29): `e¹₀ = exp(2πiP/n)`. -/
theorem e10_eq_exp (hω : IsPrimitiveRoot ω n) (hω' : ω = exp (2 * Real.pi * I / n)) :
    toMatrix ω hω.pow_eq_one (e ω 1 0) =
      NormedSpace.exp ((2 * Real.pi * I / n) • toMatrix ω hω.pow_eq_one (X' n ω)) := by
  have h1 := hω.pow_eq_one
  obtain ⟨U, hUZ, hU⟩ := Z_conj ω hω (one_ne_zero (α := ℂ))
  set M := toMatrix ω h1 (U : Weyl n ω)
  set Mi := toMatrix ω h1 (↑U⁻¹ : Weyl n ω)
  have hMMi : M * Mi = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hMiM : Mi * M = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hinv : M⁻¹ = Mi := Matrix.inv_eq_right_inv hMMi
  have hunit : IsUnit M := ⟨⟨M, Mi, hMMi, hMiM⟩, rfl⟩
  have hshift : e ω 1 0 * (U : Weyl n ω) = (U : Weyl n ω) * e ω 0 1 := by
    apply toMatrix_injective ω hω
    rw [map_mul, map_mul, hUZ, toMatrix_Z ω hω, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext x z
    simp only [Matrix.mul_apply, toMatrix_e_apply, fourier, Matrix.of_apply, ite_mul, zero_mul,
      mul_zero, w_zero, one_mul, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_ite, mul_one]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_mul, one_mul, w_add h1]
  have hconj : toMatrix ω h1 (e ω 1 0) = M * toMatrix ω h1 (e ω 0 1) * Mi := by
    have : e ω 1 0 = (U : Weyl n ω) * e ω 0 1 * ((U⁻¹ : (Weyl n ω)ˣ) : Weyl n ω) := by
      rw [← hshift, mul_assoc, Units.mul_inv, mul_one]
    rw [this, map_mul, map_mul]
  have hX' : toMatrix ω h1 (X' n ω) = M * toMatrix ω h1 (X n ω) * Mi := by
    rw [X'_conj ω hω U hU, map_mul, map_mul]
  rw [hconj, e01_eq_exp ω hω hω', hX', ← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul,
    Matrix.exp_conj _ _ hunit]

/-- Equation (30) as printed, `e⁰₁ = exp(-2πiX/n)`, fails for `n ≥ 3`. -/
theorem e01_eq_exp_as_printed (hω : IsPrimitiveRoot ω n) (hω' : ω = exp (2 * Real.pi * I / n))
    (hn : 3 ≤ n) :
    toMatrix ω hω.pow_eq_one (e ω 0 1) ≠
      NormedSpace.exp ((-2 * Real.pi * I / n) • toMatrix ω hω.pow_eq_one (X n ω)) := by
  intro h
  have : Fact (1 < n) := ⟨by omega⟩
  have h11 := congrFun (congrFun h 1) 1
  rw [toMatrix_e_apply, exp_smul_X ω hω, Matrix.diagonal_apply, if_pos (add_zero 1), if_pos rfl,
    mul_one, w_one hω.pow_eq_one, ZMod.val_one, Nat.cast_one, mul_one,
    show -2 * (Real.pi : ℂ) * I / n = -(2 * Real.pi * I / n) by ring, Complex.exp_neg, ← hω'] at h11
  have hω0 : ω ≠ 0 := ne_zero_of_pow hω.pow_eq_one
  have h2 : ω ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [h11]; exact inv_mul_cancel₀ hω0
  have := Nat.le_of_dvd (by norm_num) ((hω.pow_eq_one_iff_dvd 2).1 h2)
  omega

/-- Section 4: `X` and `P` are Hermitian, and their commutator is nonzero for `n ≥ 2`, nonzero even
in the mean on some state. -/
theorem X_X'_hermitian (hω : IsPrimitiveRoot ω n) (hω' : ω = exp (2 * Real.pi * I / n)) :
    (toMatrix ω hω.pow_eq_one (X n ω)).IsHermitian ∧
      (toMatrix ω hω.pow_eq_one (X' n ω)).IsHermitian ∧
      (2 ≤ n → ∃ ψ : ZMod n → ℂ, star ψ ⬝ᵥ
        (toMatrix ω hω.pow_eq_one (X n ω * X' n ω - X' n ω * X n ω) *ᵥ ψ) ≠ 0) := by
  have h1 := hω.pow_eq_one
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, Matrix.IsHermitian.ext fun i j => ?_, fun hn => ?_⟩
  · rw [toMatrix_X ω hω]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq]; exact star_natCast _
    · simp [h, Ne.symm h]
  · rw [toMatrix_X'_apply ω hω, toMatrix_X'_apply ω hω, star_mul', star_sum, star_inv₀,
      star_natCast]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', star_natCast, star_w hω hω']
    congr 2; ring
  · have : Fact (1 < n) := ⟨hn⟩
    refine ⟨Pi.single 0 1 + I • Pi.single 1 1, ?_⟩
    rw [quad_single _ (zero_ne_one (α := ZMod n)), toMatrix_commutator_apply ω hω,
      toMatrix_commutator_apply ω hω, toMatrix_commutator_apply ω hω,
      toMatrix_commutator_apply ω hω]
    simp only [sub_self, zero_mul, zero_add, ZMod.val_zero, ZMod.val_one, Nat.cast_zero,
      Nat.cast_one, zero_sub, sub_zero, mul_one, one_mul]
    set S := ∑ j : ZMod n, (j.val : ℂ) * w ω j
    have hS1 : ∑ j : ZMod n, (j.val : ℂ) * w ω (j * -1) = star S := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', star_natCast, star_w hω hω', mul_neg_one]
    have hS : S * (ω - 1) = n := sum_val_w ω hω hn
    have hω0 : ω ≠ 0 := ne_zero_of_pow h1
    have hω1 : ω - 1 ≠ 0 := by
      refine sub_ne_zero.2 fun h => ?_
      have := (hω.pow_eq_one_iff_dvd 1).1 (by rw [pow_one, h])
      have := Nat.le_of_dvd one_pos this
      omega
    have hsω : star ω = ω⁻¹ := by
      have := star_w hω hω' 1
      rwa [w_one h1, w_neg h1, w_one h1] at this
    have hS' : star S * (ω⁻¹ - 1) = n := by
      have := congrArg star hS
      rwa [star_mul', star_sub, star_one, star_natCast, hsω] at this
    have hω1' : ω⁻¹ - 1 ≠ 0 := by
      refine sub_ne_zero.2 fun h => hω1 (sub_eq_zero.2 ?_)
      rw [← inv_inv ω, h, inv_one]
    have hsum : S + star S = -n := by
      have h1ω : (1 : ℂ) - ω ≠ 0 := fun h => hω1 (by linear_combination -h)
      rw [eq_div_of_mul_eq hω1' hS', eq_div_of_mul_eq hω1 hS]
      field_simp
      ring
    have hn0 : (n : ℂ) ≠ 0 := natCast_ne_zero hω
    have hI : star I = -I := Complex.conj_I
    rw [hS1, hI]
    intro h0
    have : I * (n : ℂ)⁻¹ * -(S + star S) = 0 := by linear_combination h0
    rw [hsum, neg_neg, mul_assoc, inv_mul_cancel₀ hn0, mul_one] at this
    exact I_ne_zero this

/-- The mean `⟨ψ, A ψ⟩` of `A` on `ψ`. -/
noncomputable def mean {m : Type*} [Fintype m] (A : Matrix m m ℂ) (ψ : m → ℂ) : ℂ :=
  star ψ ⬝ᵥ (A *ᵥ ψ)

/-- The spread `ΔA = ‖(A - ⟨A⟩) ψ‖`. -/
noncomputable def spread {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (ψ : m → ℂ) :
    ℝ :=
  √(star ψ ⬝ᵥ ((A - mean A ψ • 1) * (A - mean A ψ • 1)) *ᵥ ψ).re

theorem herm_dot {m : Type*} [Fintype m] {M : Matrix m m ℂ} (hM : M.IsHermitian) (u v : m → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec]

/-- Section 4: the uncertainty relation `ΔA ΔB ≥ ½ |⟨[A, B]⟩|` for Hermitian `A` and `B` on a
unit vector, which the paper invokes against Santhanam and Tekumalla for `A = X`, `B = P`. The proof
does not use that `ψ` has norm `1`: with `mean` and `spread` the unnormalised quadratic forms, the
inequality holds for every vector. -/
theorem uncertainty {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ψ : m → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ‖mean (A * B - B * A) ψ‖ / 2 ≤ spread A ψ * spread B ψ := by
  set a := mean A ψ
  set b := mean B ψ
  have hreal {M : Matrix m m ℂ} (hM : M.IsHermitian) : star (mean M ψ) = mean M ψ := by
    rw [mean, ← star_dotProduct_star, star_star, ← herm_dot hM]
  have hshift {M : Matrix m m ℂ} (hM : M.IsHermitian) : (M - mean M ψ • 1).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM.eq,
      hreal hM]
  set A' := A - a • (1 : Matrix m m ℂ)
  set B' := B - b • (1 : Matrix m m ℂ)
  have hA' : A'.IsHermitian := hshift hA
  have hB' : B'.IsHermitian := hshift hB
  set u := A' *ᵥ ψ
  set v := B' *ᵥ ψ
  have hcomm : A * B - B * A = A' * B' - B' * A' := by
    simp only [A', B', sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul, mul_comm b a]
    abel
  have hmean : mean (A * B - B * A) ψ = star u ⬝ᵥ v - star (star u ⬝ᵥ v) := by
    rw [hcomm, mean, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, herm_dot hA' ψ (B' *ᵥ ψ), herm_dot hB' ψ (A' *ᵥ ψ),
      Matrix.star_dotProduct (v := B' *ᵥ ψ) (w := A' *ᵥ ψ)]
  have hspread {M : Matrix m m ℂ} (hM : (M - mean M ψ • 1).IsHermitian) :
      spread M ψ = ‖(WithLp.toLp 2 ((M - mean M ψ • 1) *ᵥ ψ) : EuclideanSpace ℂ m)‖ := by
    rw [spread, norm_eq_sqrt_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
      ← Matrix.mulVec_mulVec, herm_dot hM, dotProduct_comm]
    rfl
  have hcs : ‖star u ⬝ᵥ v‖ ≤ spread A ψ * spread B ψ := by
    rw [hspread hA', hspread hB']
    have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ m)
      (WithLp.toLp 2 v : EuclideanSpace ℂ m)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  rw [hmean]
  calc ‖star u ⬝ᵥ v - star (star u ⬝ᵥ v)‖ / 2 ≤ (‖star u ⬝ᵥ v‖ + ‖star (star u ⬝ᵥ v)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = ‖star u ⬝ᵥ v‖ := by rw [norm_star]; ring
    _ ≤ _ := hcs

end Complex

end DisCoLean.Hiley.FiniteWeylMomentum
