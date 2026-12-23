import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Hiley's symplectic groupoid and the discrete Weyl algebra

Section 8 of B. J. Hiley, *Process, distinction, groupoids and Clifford algebras* (2011,
[arXiv:1211.2107](https://arxiv.org/abs/1211.2107)). Heisenberg's commutator `[X, P] = i` has no
finite-dimensional solution, so the paper turns to the discrete Weyl algebra `C²ₙ`:
`U V = ω V U` and `Uⁿ = Vⁿ = 1`, with `ω` a primitive `n`-th root of unity. Its idempotents
`ε_j = (1/n) Σ_k ω^{-jk} V^k` are the points of position space, and `ε'_j`, built the same way from
`U`, the points of momentum space.

The relations are hypotheses on elements of any complex algebra; `clock_shift` shows they hold in
`ℂ^ℤ/n`. The continuum limit (section 8.1) and the Schrödinger representation (section 8.2) are
limits the paper takes informally, and are left out. So is the Fourier element `Z`: with either
square root of `ω` in `R(j, k) = ω^{-jk/2} U^j V^k`, conjugation by the printed `Z` does not carry
`ε_j` to any `ε'_l` for `n = 4` or `5`, by a numerical check; the discrete Fourier transform does.
-/

open Finset

namespace DisCoLean.Hiley

/-- Section 8: no `n × n` complex matrices, `n ≥ 1`, satisfy Heisenberg's `X P - P X = i`, which is
why the symplectic groupoid is infinite-dimensional. -/
theorem no_finite_heisenberg {n : ℕ} [NeZero n] (X P : Matrix (Fin n) (Fin n) ℂ) :
    X * P - P * X ≠ Complex.I • 1 := by
  intro h
  have := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at this
  exact mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) this.symm

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {ω : ℂ}

variable (n ω) in
/-- The idempotent `ε_j = (1/n) Σ_{k<n} ω^{-jk} V^k` of `V`. With `V` it gives the position points
`ε_j`, with `U` the momentum points `ε'_j`. -/
noncomputable def point (V : A) (j : ℕ) : A :=
  (n : ℂ)⁻¹ • ∑ k ∈ range n, (ω⁻¹) ^ (j * k) • V ^ k

/-- `U V^k = ω^k V^k U`. -/
theorem mul_pow_comm {U V : A} (hUV : U * V = ω • (V * U)) (k : ℕ) :
    U * V ^ k = ω ^ k • (V ^ k * U) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hUV, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- `V ε_j = ω^j ε_j`: `ε_j` projects onto an eigenvalue of `V`, and `V^t x_j = ω^{jt} x_j` as in
section 8.2. -/
theorem point_eigen (hω : IsPrimitiveRoot ω n) {V : A} (hV : V ^ n = 1) (j : ℕ) :
    V * point n ω V j = ω ^ j • point n ω V j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [point]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have key (k : ℕ) : ω ^ j * ω⁻¹ ^ (j * (k + 1)) = ω⁻¹ ^ (j * k) := by
    rw [mul_add, mul_one, pow_add, inv_pow ω j]
    field_simp
  have last : ω⁻¹ ^ (j * n) = ω ^ j := by
    rw [← key n, mul_comm j, pow_mul, inv_pow, hω.pow_eq_one]; simp
  have core : V * ∑ k ∈ range (n + 1), ω⁻¹ ^ (j * k) • V ^ k =
      ω ^ j • ∑ k ∈ range (n + 1), ω⁻¹ ^ (j * k) • V ^ k := by
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, ← pow_succ']
    rw [Finset.sum_range_succ, Finset.smul_sum, Finset.sum_range_succ', hV, last]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, key]
    · simp
  rw [point, mul_smul_comm, core, smul_comm]

/-- The `ε_j` are orthogonal idempotents: `ε_j ε_l = δ_{jl} ε_j`. -/
theorem point_mul (hω : IsPrimitiveRoot ω n) {V : A} (hV : V ^ n = 1) {j l : ℕ} (hj : j < n)
    (hl : l < n) : point n ω V j * point n ω V l = if j = l then point n ω V j else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have powV (k : ℕ) : V ^ k * point n ω V l = (ω ^ l) ^ k • point n ω V l := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, point_eigen hω hV, smul_smul,
        pow_succ]
  have expand : point n ω V j * point n ω V l =
      ((n : ℂ)⁻¹ * ∑ k ∈ range n, (ω ^ l * ω⁻¹ ^ j) ^ k) • point n ω V l := by
    set e := point n ω V l
    rw [point, smul_mul_assoc, Finset.sum_mul]
    simp only [smul_mul_assoc, powV, smul_smul]
    rw [← Finset.sum_smul, smul_smul]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [expand]
  split_ifs with hjl
  · subst hjl
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [mul_inv_cancel₀ (pow_ne_zero j hω0), hn]
  · have hζ : ω ^ l * ω⁻¹ ^ j ≠ 1 := by
      intro h
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h
      exact hjl (hω.pow_inj hj hl h.symm)
    have hζn : (ω ^ l * ω⁻¹ ^ j) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        inv_pow, hω.pow_eq_one]; simp
    have : ∑ k ∈ range n, (ω ^ l * ω⁻¹ ^ j) ^ k = 0 := by
      have := geom_sum_mul (ω ^ l * ω⁻¹ ^ j) n
      rw [hζn, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hζ)
    rw [this, mul_zero, zero_smul]

/-- The `ε_j` sum to `1`, so `Σ_k ε_k ε_j = ε_j` as printed. -/
theorem point_sum [NeZero n] (hω : IsPrimitiveRoot ω n) {V : A} (hV : V ^ n = 1) :
    ∑ j ∈ range n, point n ω V j = 1 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (NeZero.ne n)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [point, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, pow_mul']
  rw [Finset.sum_eq_single 0]
  · simp [hn]
  · intro k hk hk0
    have hζ : (ω⁻¹) ^ k ≠ 1 := by
      rw [inv_pow, Ne, inv_eq_one]
      exact hω.pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.1 hk)
    have hζn : ((ω⁻¹) ^ k) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, hω.pow_eq_one]; simp
    have := geom_sum_mul ((ω⁻¹) ^ k) n
    rw [hζn, sub_self] at this
    rw [(mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hζ), zero_smul]
  · simp [NeZero.pos n]

/-- Section 8 says `ε_{j+1} = T ε_j T⁻¹` with `T = U`. With `U V = ω V U`, conjugation by `U` goes
the other way: `U` intertwines `ε_{j+1}` with `ε_j`, `U ε_{j+1} = ε_j U`. This is a conjugation,
`U ε_{j+1} U⁻¹ = ε_j`, only when `U` is invertible, as when `Uⁿ = 1` (`point_conj`). -/
theorem point_shift {U V : A} (hUV : U * V = ω • (V * U)) (hω : ω ≠ 0) (j : ℕ) :
    U * point n ω V (j + 1) = point n ω V j * U := by
  simp only [point, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, mul_pow_comm hUV, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [add_mul, one_mul, pow_add]
  field_simp
  rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hω)]

/-- With `Uⁿ = 1`, `U` is invertible with inverse `U^{n-1}`, and the shift is a conjugation:
`U ε_{j+1} U⁻¹ = ε_j`. With three points, `U ε₁ U⁻¹ = ε₀`, where the paper has `ε₂`. -/
theorem point_conj {U V : A} (hUV : U * V = ω • (V * U)) (hω : ω ≠ 0) (hU : U ^ (n + 1) = 1)
    (j : ℕ) : U * point (n + 1) ω V (j + 1) * U ^ n = point (n + 1) ω V j := by
  rw [point_shift hUV hω, mul_assoc, ← pow_succ', hU, mul_one]

/-- Section 8 prints the position element `X = δx Σ_k ε_k`, which is `δx`; it labels the points,
`X ε_j = δx j ε_j`, only as `δx Σ_k k ε_k`. -/
theorem position [NeZero n] (hω : IsPrimitiveRoot ω n) {V : A} (hV : V ^ n = 1) (δx : ℂ) {j : ℕ}
    (hj : j < n) :
    (δx • ∑ k ∈ range n, point n ω V k) * point n ω V j = δx • point n ω V j ∧
    (δx • ∑ k ∈ range n, (k : ℂ) • point n ω V k) * point n ω V j = (δx * j) • point n ω V j := by
  constructor
  · rw [point_sum hω hV, smul_mul_assoc, one_mul]
  · rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc,
      point_mul hω hV hj hj, if_pos rfl, smul_smul]
    · intro k hk hkj
      rw [smul_mul_assoc, point_mul hω hV (Finset.mem_range.1 hk) hj, if_neg hkj, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- The clock and shift operators on `ℂ^ℤ/n` satisfy the relations of `C²ₙ`, so the hypotheses
above are consistent. -/
theorem clock_shift [NeZero n] (hω : IsPrimitiveRoot ω n) :
    ∃ U V : Module.End ℂ (ZMod n → ℂ),
      U * V = ω • (V * U) ∧ U ^ n = 1 ∧ V ^ n = 1 ∧ (1 < n → V ≠ 1) := by
  have hpow (a : ℕ) : ω ^ (a % n) = ω ^ a := by
    conv_rhs => rw [← Nat.mod_add_div a n, pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  let U : Module.End ℂ (ZMod n → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)
  let V : Module.End ℂ (ZMod n → ℂ) :=
    { toFun := fun f x => ω ^ x.val * f x
      map_add' := fun f g => by ext; simp [mul_add]
      map_smul' := fun c f => by ext; simp; ring }
  have hU (k : ℕ) (f : ZMod n → ℂ) (x : ZMod n) : (U ^ k) f x = f (x + k) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      simp only [U, LinearMap.funLeft_apply]
      rw [ih]; push_cast; ring_nf
  have hV (k : ℕ) (f : ZMod n → ℂ) (x : ZMod n) : (V ^ k) f x = (ω ^ x.val) ^ k * f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      simp only [V, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ih, pow_succ]; ring
  refine ⟨U, V, ?_, ?_, ?_, fun hn h => ?_⟩
  · refine LinearMap.ext fun f => funext fun x => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    simp only [U, V, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ZMod.val_add, hpow, pow_add, ZMod.val_one_eq_one_mod, hpow, pow_one]
    ring
  · refine LinearMap.ext fun f => funext fun x => ?_
    simp [hU]
  · refine LinearMap.ext fun f => funext fun x => ?_
    rw [hV, ← pow_mul, mul_comm x.val n, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    rfl
  · have := congrFun (LinearMap.congr_fun h (fun _ => 1)) 1
    simp only [V, LinearMap.coe_mk, AddHom.coe_mk, mul_one, Module.End.one_apply] at this
    rw [ZMod.val_one'' (by omega), pow_one] at this
    exact hω.pow_ne_one_of_pos_of_lt one_ne_zero hn (by simpa using this)

end DisCoLean.Hiley
