import DisCoLean.HileyCallaghan.DiracRep
import Mathlib.Algebra.Quaternion

/-! # The Dirac particle in a Clifford algebra

The algebra of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach to quantum mechanics
B: the Dirac particle and its relation to the Bohm approach* (2010,
[arXiv:1011.4033](https://arxiv.org/abs/1011.4033)), sections 3 and 4.1 to 4.2. The energy-momentum
tensor and the time evolution of sections 4.3 to 5 need derivatives and are not here.

`C(1,3)` is the real Clifford algebra of `γ₀² = 1`, `γⱼ² = -1`. It is the algebra of `2 × 2`
quaternion matrices (`toQuat`), by a representation that sends `ε₁ = (1 + γ₀)/2` to `E₀₀`, which is
how its idempotents are shown primitive. The paper takes the complex numbers inside `C(4,1)`, whose
generators `F_A` have `F₀² = -1` and `F_A² = 1` otherwise: `γ_μ = F_μ F₄` generate `C(1,3)` in it
and `i = F₀₁₂₃₄` is central with `i² = -1`. `C(4,1)` is the algebra of complex `4 × 4` matrices
by the Dirac representation (`toDirac`), sending `i` to `i` and `ε_γ = (1 + γ₀)(1 + i γ₁₂)/4` to
`E₀₀`.

Errors as printed, with conventions and corrections (the ε_F and trace-factor remarks are
observations, not separate theorems):
* the relation `ε₂ = (1 - γ₃) ε₁ (1 + γ₃)/2` of section 3.2 gives `(1 - γ₃₀)/2`;
* (3.5) holds for the spans but not term by term: `γ₅ γ₁₂ = -γ₀₃`, `γ₅ γ₂₃ = -γ₀₁`,
  `γ₅ γ₁₃ = γ₀₂`, a signed permutation;
* (3.12), introduced as an element of `(1 + γ₀) 𝒜`, is not `(1 + γ₀) φ_R`;
* the components `A^ν` of the current in section 4.2, as coefficients on the lower `γ_ν`, have the
  opposite spatial signs (which hold for a trace against the lower `γ_ν`), and `A¹` has `dg` for
  `dh` either way; the trace normalised by `1/4` with the idempotent (4.4) also loses a factor
  `1/4`;
* with the metric `(1, -1, -1, -1)` the paper chooses, `J·J = ρ²` and `Ĵ·Ĵ = -ρ²`, not the printed
  `J·J = -ρ²` and `Ĵ·Ĵ = ρ²`;
* (3.9) has `γ₃₀` where (3.11) and the basis listed above it need `γ₀₃`;
* the idempotent `ε_F = (1 + F₀₄)(1 + F₅ F₁₂)/4` printed in section 3.5 maps to `E₁₁`, not to the
  `ε_γ` of (3.8), since `γ₁₂ = -F₁₂`; `(1 + F₀₄)(1 - F₅ F₁₂)/4` gives `ε_γ`;
* footnote 3's Clifford conjugation followed by complex conjugation, read literally as Clifford
  conjugation of `C(4,1)`, gives `Φ_R Φ_L = 0` at `Φ_L = ε_γ`. The `φᵢ` of section 3.9 are, up to the
  signs `(φ₁, -φ₂, -φ₃, -φ₄)/4` that its coefficients absorb, the Dirac adjoints of the basis of
  section 3.6, i.e. reversion of `C(1,3)` with complex conjugation:
  `Φ̄ = (F₄ Φ F₄)~`, whose matrix is `γ₀ Φ† γ₀`, and `Φ̄ Φ = ψ̄ψ ε_γ`.
-/

open CliffordAlgebra Matrix Complex Quaternion

noncomputable section

namespace DisCoLean.HileyCallaghan

/-- Conjugating a primitive idempotent by a unit gives a primitive idempotent. -/
theorem IsPrimitiveIdempotent.conj {A : Type*} [Ring A] {ε : A} (h : IsPrimitiveIdempotent ε)
    (u : Aˣ) : IsPrimitiveIdempotent ((u : A) * ε * ↑u⁻¹) :=
  h.map
    { toFun x := u * x * ↑u⁻¹
      invFun x := ↑u⁻¹ * x * u
      left_inv x := by simp [mul_assoc]
      right_inv x := by simp [mul_assoc]
      map_mul' x y := by simp [mul_assoc]
      map_add' x y := by simp [mul_add, add_mul] }

end DisCoLean.HileyCallaghan

namespace DisCoLean.HileyCallaghan.Dirac

/-! ## The real algebra `C(1,3)` (sections 3.1 to 3.3, 3.8 and 4.1 to 4.2) -/

local notation "γ₀" => e q 0
local notation "γ₁" => e q 1
local notation "γ₂" => e q 2
local notation "γ₃" => e q 3

/-- `γ₅ = γ₀₁₂₃`. -/
def γ₅ : C13 := γ₀ * (γ₁ * (γ₂ * γ₃))

/-- The three classes of primitive idempotents (3.1). -/
def ε₁ : C13 := (1 / 2 : ℝ) • (1 + γ₀)
def ε₂ : C13 := (1 / 2 : ℝ) • (1 + γ₃ * γ₀)
def ε₃ : C13 := (1 / 2 : ℝ) • (1 + γ₁ * (γ₂ * γ₃))

/-- The quaternion units. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The images of `γ₀, γ₁, γ₂, γ₃` among `2 × 2` quaternion matrices. -/
def Γ : Fin 4 → Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  ![!![1, 0; 0, -1], !![0, qi; qi, 0], !![0, qj; qj, 0], !![0, qk; qk, 0]]

/-- The representation of `C(1,3)` by quaternion matrices. -/
def toQuat : C13 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ Γ, fun v => by
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_four, diag,
      QuadraticMap.weightedSumSquares_apply, Γ, q, Algebra.algebraMap_eq_smul_one]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, qi, qj, qk] <;> ring⟩

theorem toQuat_e (i : Fin 4) : toQuat (e q i) = Γ i := by
  rw [toQuat, e, lift_ι_apply]
  simp [Fintype.linearCombination_apply_single]

theorem toQuat_ε₁ : toQuat ε₁ = Matrix.single 0 0 1 := by
  simp only [ε₁, map_smul, map_add, map_one, toQuat_e]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> ext <;> simp [Γ, qi, qj, qk]
  norm_num

/-- The real quaternion `w` as the element `w₀ + w₁ γ₂₃ + w₂ γ₃₁ + w₃ γ₁₂`. -/
def Lq (w : ℍ[ℝ]) : C13 := w.re • 1 + w.imI • (γ₂ * γ₃) + w.imJ • (γ₃ * γ₁) + w.imK • (γ₁ * γ₂)

theorem toQuat_Lq (w : ℍ[ℝ]) : toQuat (Lq w) = w • 1 := by
  simp only [Lq, map_smul, map_add, map_mul, map_one, toQuat_e]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> ext <;> simp [Γ, qi, qj, qk]

/-- `(1 - γ₀)/2` and the swap `-γ₁₂₃`. -/
def ε₁' : C13 := (1 / 2 : ℝ) • (1 - γ₀)
def swap : C13 := -(γ₁ * (γ₂ * γ₃))

theorem toQuat_ε₁' : toQuat ε₁' = Matrix.single 1 1 1 := by
  simp only [ε₁', map_smul, map_sub, map_one, toQuat_e]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> ext <;> simp [Γ, qi, qj, qk]
  norm_num

theorem toQuat_swap : toQuat swap = !![0, 1; 1, 0] := by
  simp only [swap, map_neg, map_mul, toQuat_e]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> ext <;> simp [Γ, qi, qj, qk]

theorem toQuat_surjective : Function.Surjective toQuat := by
  intro M
  refine ⟨Lq (M 0 0) * ε₁ + Lq (M 0 1) * (swap * ε₁') + Lq (M 1 0) * (swap * ε₁) +
    Lq (M 1 1) * ε₁', ?_⟩
  simp only [map_add, map_mul, toQuat_Lq, toQuat_ε₁, toQuat_ε₁', toQuat_swap]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.single_apply, Matrix.vecMul, dotProduct]

theorem toQuat_bijective : Function.Bijective toQuat :=
  ⟨injective_of_surjective_of_span basis16 span_basis16 toQuat.toLinearMap toQuat_surjective
    (by simp [Module.finrank_matrix, Quaternion.finrank_eq_four]), toQuat_surjective⟩

/-- `C(1,3)` is the algebra of `2 × 2` quaternion matrices. -/
def equivQuat : C13 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] := AlgEquiv.ofBijective toQuat toQuat_bijective

theorem isIdempotentElem_ε : IsIdempotentElem ε₁ ∧ IsIdempotentElem ε₂ ∧ IsIdempotentElem ε₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [IsIdempotentElem, ε₁, ε₂, ε₃] <;> cl_auto [q_0, q_1, q_2, q_3]

/-- Section 3.2, corrected: `ε₂ = (1 + γ₃) ε₁ (1 - γ₃)/2`. -/
theorem ε₂_eq : ε₂ = (1 + γ₃) * ε₁ * ((1 / 2 : ℝ) • (1 - γ₃)) := by
  simp only [ε₁, ε₂]; cl_auto [q_0, q_1, q_2, q_3]

/-- Section 3.2 as printed: `(1 - γ₃) ε₁ (1 + γ₃)/2` is `(1 - γ₃₀)/2`, not `ε₂`. -/
theorem ε₂_printed : (1 - γ₃) * ε₁ * ((1 / 2 : ℝ) • (1 + γ₃)) = (1 / 2 : ℝ) • (1 - γ₃ * γ₀) ∧
    (1 - γ₃) * ε₁ * ((1 / 2 : ℝ) • (1 + γ₃)) ≠ ε₂ := by
  have h1 : (1 - γ₃) * ε₁ * ((1 / 2 : ℝ) • (1 + γ₃)) = (1 / 2 : ℝ) • (1 - γ₃ * γ₀) := by
    simp only [ε₁]; cl_auto [q_0, q_1, q_2, q_3]
  refine ⟨h1, ?_⟩
  rw [h1]
  intro h
  have := congrArg (fun x => (toQuat x 0 1).imK) h
  simp [ε₂, toQuat_e, Γ, qk] at this
  norm_num at this

/-- Section 3.2: `ε₃ = (1 - γ₅) ε₁ (1 + γ₅)/2 = (1 - γ₀₁₂) ε₂ (1 + γ₀₁₂)/2`. -/
theorem ε₃_eq : ε₃ = (1 - γ₅) * ε₁ * ((1 / 2 : ℝ) • (1 + γ₅)) ∧
    ε₃ = (1 - γ₀ * (γ₁ * γ₂)) * ε₂ * ((1 / 2 : ℝ) • (1 + γ₀ * (γ₁ * γ₂))) := by
  constructor <;> simp only [ε₁, ε₂, ε₃, γ₅] <;> cl_auto [q_0, q_1, q_2, q_3]

/-- Section 3.2: the three idempotents are primitive, being conjugate by units of the algebra.
The classification into classes up to the spin group is not stated. -/
theorem isPrimitiveIdempotent_ε :
    IsPrimitiveIdempotent ε₁ ∧ IsPrimitiveIdempotent ε₂ ∧ IsPrimitiveIdempotent ε₃ := by
  have h1 : IsPrimitiveIdempotent ε₁ := by
    have := (isPrimitiveIdempotent_single (D := ℍ[ℝ]) (0 : Fin 2)).map equivQuat.symm.toRingEquiv
    have hε : equivQuat.symm (Matrix.single 0 0 1) = ε₁ := by
      rw [AlgEquiv.symm_apply_eq]; exact toQuat_ε₁.symm
    simpa [hε] using this
  let u : C13ˣ := ⟨1 + γ₃, (1 / 2 : ℝ) • (1 - γ₃), by cl_auto [q_0, q_1, q_2, q_3], by cl_auto [q_0, q_1, q_2, q_3]⟩
  let w : C13ˣ := ⟨1 - γ₅, (1 / 2 : ℝ) • (1 + γ₅), by simp only [γ₅]; cl_auto [q_0, q_1, q_2, q_3],
    by simp only [γ₅]; cl_auto [q_0, q_1, q_2, q_3]⟩
  refine ⟨h1, ?_, ?_⟩
  · rw [ε₂_eq]; exact h1.conj u
  · rw [ε₃_eq.1]; exact h1.conj w

/-- Section 3.3: `ε₁` generates a minimal left ideal. -/
theorem isMinimalLeftIdeal_ε₁ : IsMinimalLeftIdeal (Submodule.span C13 {ε₁}) := by
  have := isMinimalLeftIdeal_map (isIdempotentElem_single (D := ℍ[ℝ]) (0 : Fin 2))
    (isMinimalLeftIdeal_single 0) equivQuat.symm.toRingEquiv
  have hε : equivQuat.symm (Matrix.single 0 0 1) = ε₁ := by
    rw [AlgEquiv.symm_apply_eq]; exact toQuat_ε₁.symm
  simpa [hε] using this

/-- The even element `φ_L` of (3.3). -/
def φL (a b c d f g h n : ℝ) : C13 :=
  a • 1 + b • (γ₁ * γ₂) + c • (γ₂ * γ₃) + d • (γ₁ * γ₃) + f • (γ₀ * γ₁) + g • (γ₀ * γ₂) +
    h • (γ₀ * γ₃) + n • γ₅

/-- (3.2): `2 Φ_L = φ_L (1 + γ₀)`. -/
theorem minLI (a b c d f g h n : ℝ) :
    a • (1 + γ₀) + b • (γ₁ * γ₂ + γ₀ * (γ₁ * γ₂)) + c • (γ₂ * γ₃ + γ₀ * (γ₂ * γ₃)) +
      d • (γ₁ * γ₃ + γ₀ * (γ₁ * γ₃)) + f • (γ₀ * γ₁ - γ₁) + g • (γ₀ * γ₂ - γ₂) +
      h • (γ₀ * γ₃ - γ₃) + n • (γ₅ - γ₁ * (γ₂ * γ₃)) = φL a b c d f g h n * (1 + γ₀) := by
  simp only [φL, γ₅]; cl_auto [q_0, q_1, q_2, q_3]

/-- (3.5): `γ₅` takes `1, γ₁₂, γ₂₃, γ₁₃` to `γ₅, -γ₀₃, -γ₀₁, γ₀₂`, a signed permutation of the
bracket `γ₅, γ₀₁, γ₀₂, γ₀₃`, so the two sides of (3.5) span the same space (multiplying on the right
by `1 + γ₀` keeps this). -/
theorem γ₅_mul : γ₅ * γ₅ = -1 ∧ γ₅ * (γ₁ * γ₂) = -(γ₀ * γ₃) ∧ γ₅ * (γ₂ * γ₃) = -(γ₀ * γ₁) ∧
    γ₅ * (γ₁ * γ₃) = γ₀ * γ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [γ₅] <;> cl_auto [q_0, q_1, q_2, q_3]

/-- (3.5) read term by term fails: `γ₅ γ₁₂ (1 + γ₀) ≠ γ₀₁ (1 + γ₀)`. -/
theorem γ₅_mul_printed : γ₅ * (γ₁ * γ₂) * (1 + γ₀) ≠ γ₀ * γ₁ * (1 + γ₀) := by
  rw [γ₅_mul.2.1]
  intro h
  have := congrArg (fun x => (toQuat x 1 0).imK) h
  simp [toQuat_e, Matrix.mul_apply, Fin.sum_univ_two, Γ, qi, qk, Matrix.vecMul, dotProduct,
    Matrix.one_apply] at this

/-- (3.13): `φ_R = φ̃_L`. -/
theorem conj_φL (a b c d f g h n : ℝ) :
    conj q (φL a b c d f g h n) =
      a • 1 - b • (γ₁ * γ₂) - c • (γ₂ * γ₃) - d • (γ₁ * γ₃) - f • (γ₀ * γ₁) - g • (γ₀ * γ₂) -
        h • (γ₀ * γ₃) + n • γ₅ := by
  simp only [φL, γ₅]; cl_auto [q_0, q_1, q_2, q_3]

/-- The conjugate of (3.2) lies in the right ideal of `ε̃₁ = (1 - γ₀)/2`: `(2Φ_L)~ = (1 - γ₀) φ_R`. -/
theorem conj_minLI (a b c d f g h n : ℝ) :
    conj q (φL a b c d f g h n * (1 + γ₀)) = (1 - γ₀) * conj q (φL a b c d f g h n) := by
  rw [conj_mul]; congr 1; cl_auto [q_0, q_1, q_2, q_3]

/-- (3.12) as printed is not `(1 + γ₀) φ_R`, the element of `(1 + γ₀) 𝒜` the paper introduces it as:
it fails at `f = 1` and the other coefficients `0`. -/
theorem minRI_printed : ¬ ∀ a b c d f g h n : ℝ,
    a • (1 + γ₀) - b • (γ₁ * γ₂ + γ₀ * (γ₁ * γ₂)) - c • (γ₂ * γ₃ - γ₀ * (γ₂ * γ₃)) -
      d • (γ₁ * γ₃ - γ₀ * (γ₁ * γ₃)) - f • (γ₀ * γ₁ - γ₁) - g • (γ₀ * γ₂ - γ₂) -
      h • (γ₀ * γ₃ - γ₃) + n • (γ₅ - γ₁ * (γ₂ * γ₃)) = (1 + γ₀) * conj q (φL a b c d f g h n) := by
  intro h
  have h' := h 0 0 0 0 1 0 0 0
  rw [conj_φL] at h'
  have := congrArg (fun x => (toQuat x 0 1).imI) h'
  simp [γ₅, toQuat_e, Matrix.mul_apply, Fin.sum_univ_two, Γ, qi, qj, qk] at this
  norm_num at this

/-- The scalar and pseudoscalar invariants `Ω` and `Ω̂`. -/
def Ω (a b c d f g h n : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - f ^ 2 - g ^ 2 - h ^ 2 - n ^ 2
def Ωh (a b c d f g h n : ℝ) : ℝ := 2 * (a * n - b * h - c * f + d * g)

/-- Section 4.1 and (4.6): `φ_L φ_R = Ω + Ω̂ γ₅`. -/
theorem scalar (a b c d f g h n : ℝ) :
    φL a b c d f g h n * conj q (φL a b c d f g h n) =
      Ω a b c d f g h n • 1 + Ωh a b c d f g h n • γ₅ := by
  rw [conj_φL]; simp only [φL, γ₅, Ω, Ωh]; cl_auto [q_0, q_1, q_2, q_3]

/-- The Dirac current `J = φ_L γ₀ φ_R = ∑ J^ν γ_ν`, corrected. -/
def J (a b c d f g h n : ℝ) : Fin 4 → ℝ :=
  ![a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + n ^ 2,
    -2 * (a * f - b * g + c * n - d * h), -2 * (a * g + b * f - c * h - d * n),
    -2 * (a * h + b * n + c * g + d * f)]

/-- The current as printed in section 4.2. -/
def Jprinted (a b c d f g h n : ℝ) : Fin 4 → ℝ :=
  ![a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + n ^ 2,
    2 * (a * f - b * g + c * n - d * g), 2 * (a * g + b * f - c * h - d * n),
    2 * (a * h + b * n + c * g + d * f)]

/-- The axial current `Ĵ = φ_L γ₃ φ_R`. -/
def Jh (a b c d f g h n : ℝ) : Fin 4 → ℝ :=
  ![-2 * (a * h + b * n - c * g - d * f), -2 * (a * d - b * c - f * h + g * n),
    -2 * (a * c + b * d - f * n - g * h), a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 - f ^ 2 - g ^ 2 + h ^ 2 + n ^ 2]

theorem current (a b c d f g h n : ℝ) :
    φL a b c d f g h n * γ₀ * conj q (φL a b c d f g h n) = ∑ ν, J a b c d f g h n ν • e q ν := by
  rw [conj_φL, Fin.sum_univ_four]
  simp only [φL, γ₅, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  cl_auto [q_0, q_1, q_2, q_3]

/-- The printed current fails at `a = f = 1`, which tests the overall sign of the spatial parts;
the `dg` for `dh` in `A¹` alone shows at `d = h = 1`. -/
theorem current_printed : ¬ ∀ a b c d f g h n : ℝ,
    φL a b c d f g h n * γ₀ * conj q (φL a b c d f g h n) =
      ∑ ν, Jprinted a b c d f g h n ν • e q ν := by
  intro h
  have h' := h 1 0 0 0 1 0 0 0
  rw [current] at h'
  have := congrArg (fun x => (toQuat x 0 1).imI) h'
  simp [J, Jprinted, Fin.sum_univ_four, toQuat_e, Γ, qi, qj, qk] at this
  norm_num at this

/-- (4.8): `Ĵ = γ₅ φ_L γ₀₁₂ φ_R = φ_L γ₃ φ_R`. -/
theorem axial (a b c d f g h n : ℝ) :
    γ₅ * φL a b c d f g h n * (γ₀ * (γ₁ * γ₂)) * conj q (φL a b c d f g h n) =
      φL a b c d f g h n * γ₃ * conj q (φL a b c d f g h n) ∧
    φL a b c d f g h n * γ₃ * conj q (φL a b c d f g h n) = ∑ ν, Jh a b c d f g h n ν • e q ν := by
  rw [conj_φL, Fin.sum_univ_four]
  constructor <;>
  simp only [φL, γ₅, Jh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
  cl_auto [q_0, q_1, q_2, q_3]

/-- The Minkowski product of the metric `(1, -1, -1, -1)`. -/
def dot (x y : Fin 4 → ℝ) : ℝ := ∑ μ, q μ * x μ * y μ

/-- Takabayasi's identities of section 4.2, corrected: `J·J = ρ²`, `Ĵ·Ĵ = -ρ²` and `J·Ĵ = 0`
for `ρ² = Ω² + Ω̂²`. -/
theorem fierz (a b c d f g h n : ℝ) :
    dot (J a b c d f g h n) (J a b c d f g h n) = Ω a b c d f g h n ^ 2 + Ωh a b c d f g h n ^ 2 ∧
    dot (Jh a b c d f g h n) (Jh a b c d f g h n) =
      -(Ω a b c d f g h n ^ 2 + Ωh a b c d f g h n ^ 2) ∧
    dot (J a b c d f g h n) (Jh a b c d f g h n) = 0 := by
  simp only [dot, Fin.sum_univ_four, J, Jh, Ω, Ωh, q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The printed `J^μ J_μ = -ρ²` fails, at `a = 1`. -/
theorem fierz_printed : dot (J 1 0 0 0 0 0 0 0) (J 1 0 0 0 0 0 0 0) ≠
    -(Ω 1 0 0 0 0 0 0 0 ^ 2 + Ωh 1 0 0 0 0 0 0 0 ^ 2) := by
  simp only [dot, Fin.sum_univ_four, J, Ω, Ωh, q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-! ## The complex algebra in `C(4,1)` (sections 3.4 to 3.9) -/

local notation "F" => e q41

/-- Section 3.4: the `γ_μ` satisfy the relations of `C(1,3)`, and `F₅` is central with square
`-1`, so it plays the role of `i`. -/
theorem γ_mul_self (μ : Fin 4) : γ μ * γ μ = q μ • 1 := by
  fin_cases μ <;> simp only [γ, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc] <;> cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4] <;> simp

theorem γ_anticomm {μ ν : Fin 4} (h : μ ≠ ν) : γ ν * γ μ = -(γ μ * γ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp at h <;> simp only [γ, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc] <;> cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4]

theorem i₅_mul_i₅ : i₅ * i₅ = -1 := by
  simp only [i₅]; cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4]

theorem i₅_comm (x : C41) : i₅ * x = x * i₅ := by
  apply toDirac_bijective.1
  rw [map_mul, map_mul, toDirac_i₅, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- `C(1,3)` inside `C(4,1)` by `γ_μ ↦ F_μ F₄`. -/
def embed : C13 →ₐ[ℝ] C41 :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ γ, fun v => by
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_four, diag,
      QuadraticMap.weightedSumSquares_apply, q, Algebra.algebraMap_eq_smul_one]
    simp only [γ, Fin.isValue, Fin.reduceCastSucc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
    cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4]⟩

/-- Sections 3.5 and 3.6: `ε_γ` is a primitive idempotent generating a minimal left ideal. -/
theorem equivDirac_symm_single : equivDirac.symm (Matrix.single 0 0 1) = εγ := by
  rw [AlgEquiv.symm_apply_eq]; exact toDirac_εγ.symm

theorem εγ_mul_εγ : εγ * εγ = εγ := by
  apply toDirac_bijective.1
  rw [map_mul, toDirac_εγ, Matrix.single_mul_single_same, mul_one]

theorem isPrimitiveIdempotent_εγ : IsPrimitiveIdempotent εγ := by
  have := (isPrimitiveIdempotent_single (D := ℂ) (0 : Fin 4)).map equivDirac.symm.toRingEquiv
  simpa [equivDirac_symm_single] using this

theorem isMinimalLeftIdeal_εγ : IsMinimalLeftIdeal (Submodule.span C41 {εγ}) := by
  have := isMinimalLeftIdeal_map (isIdempotentElem_single (D := ℂ) (0 : Fin 4))
    (isMinimalLeftIdeal_single 0) equivDirac.symm.toRingEquiv
  simpa [equivDirac_symm_single] using this

/-- Section 3.6: `4 ε_γ = 1 + γ₀ + i γ₁₂ + i γ₀₁₂`, and three more products of the basis. -/
theorem εγ_basis :
    (4 : ℝ) • εγ = 1 + γ 0 + i₅ * (γ 1 * γ 2) + i₅ * (γ 0 * (γ 1 * γ 2)) ∧
    (4 : ℝ) • (γ 2 * γ 3 * εγ) =
      γ 2 * γ 3 + γ 0 * (γ 2 * γ 3) + i₅ * (γ 1 * γ 3) + i₅ * (γ 0 * (γ 1 * γ 3)) ∧
    (4 : ℝ) • (γ 0 * γ 3 * εγ) = γ 0 * γ 3 - γ 3 + i₅ * (γ 0 * (γ 1 * (γ 2 * γ 3))) -
      i₅ * (γ 1 * (γ 2 * γ 3)) ∧
    (4 : ℝ) • (γ 0 * γ 1 * εγ) = γ 0 * γ 1 - γ 1 - i₅ * (γ 0 * γ 2) + i₅ * γ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [εγ, i₅] <;> simp only [γ, Fin.isValue, Fin.reduceCastSucc] <;> cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4]

/-- The first column of a matrix, the Dirac spinor. -/
def col (M : Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 → ℂ := fun k => M k 0

/-- The minimal left ideal `C(4,1) ε_γ` is the space of Dirac spinors `ℂ⁴`, as modules over
`C(4,1)` acting by the Dirac matrices. -/
theorem mem_ideal_iff (Φ : C41) :
    Φ ∈ Submodule.span C41 {εγ} ↔ ∀ a b, b ≠ 0 → toDirac Φ a b = 0 := by
  rw [mem_span_singleton_idempotent εγ_mul_εγ]
  constructor
  · intro h a b hb
    rw [← h, map_mul, toDirac_εγ]
    simp [Matrix.mul_apply, Ne.symm hb]
  · intro h
    apply toDirac_bijective.1
    rw [map_mul, toDirac_εγ]
    ext a b
    by_cases hb : b = 0
    · subst hb; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, Ne.symm hb, h a b hb]

/-- The matrix whose first column is `ψ` and whose other columns are `0`. -/
def colMatrix (ψ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b => if b = 0 then ψ a else 0

theorem colMatrix_mem (ψ : Fin 4 → ℂ) : equivDirac.symm (colMatrix ψ) ∈ Submodule.span C41 {εγ} := by
  rw [mem_ideal_iff]
  intro a b hb
  change equivDirac (equivDirac.symm (colMatrix ψ)) a b = 0
  simp [colMatrix, hb]

theorem spinor_equiv : ∃ T : Submodule.span C41 {εγ} ≃ₗ[ℝ] (Fin 4 → ℂ),
    (∀ Φ, T Φ = col (toDirac Φ)) ∧ ∀ (x : C41) Φ, T (x • Φ) = toDirac x *ᵥ T Φ := by
  refine ⟨{ toFun Φ := col (toDirac Φ)
            invFun ψ := ⟨_, colMatrix_mem ψ⟩
            map_add' Φ Φ' := by ext k; simp [col]
            map_smul' r Φ := by ext k; simp [col]
            left_inv Φ := by
              apply Subtype.ext
              change equivDirac.symm _ = _
              rw [AlgEquiv.symm_apply_eq]
              have h := (mem_ideal_iff Φ).1 Φ.2
              ext a b
              by_cases hb : b = 0
              · subst hb; simp [colMatrix, col, equivDirac]
              · simp [colMatrix, equivDirac, hb, h a b hb]
            right_inv ψ := by
              ext k
              change equivDirac (equivDirac.symm (colMatrix ψ)) k 0 = ψ k
              simp [colMatrix] }, fun _ => rfl, fun x Φ => ?_⟩
  have h := (mem_ideal_iff Φ).1 Φ.2
  ext k
  simp only [col, Submodule.coe_smul, smul_eq_mul, map_mul, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

/-- The element `4 Φ_Lγ` of (3.9), with `γ₀₃` for the printed `γ₃₀`, as in the basis of section
3.6. -/
def Φγ (a b c d f g h n : ℝ) : C41 :=
  (a • 1 - b • i₅) * εγ + (c • 1 - d • i₅) * (γ 2 * γ 3) * εγ +
    (h • 1 - n • i₅) * (γ 0 * γ 3) * εγ + (f • 1 + g • i₅) * (γ 0 * γ 1) * εγ

/-- (3.11): the spinor of `4 Φ_Lγ` is `(a - i b, -d - i c, h - i n, f + i g)`. -/
theorem col_Φγ (a b c d f g h n : ℝ) :
    col (toDirac (Φγ a b c d f g h n)) = ![a - b * I, -d - c * I, h - n * I, f + g * I] := by
  simp only [Φγ, map_add, map_sub, map_mul, map_smul, map_one, toDirac_i₅, toDirac_εγ, γ,
    toDirac_e]
  funext k
  fin_cases k <;> simp [col, D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, Matrix.one_apply, Complex.ext_iff]

/-- With `γ₃₀` as printed in (3.9), the third component is `-h + i n`. -/
theorem col_Φγ_printed (a b c d f g h n : ℝ) :
    col (toDirac ((a • 1 - b • i₅) * εγ + (c • 1 - d • i₅) * (γ 2 * γ 3) * εγ +
      (h • 1 - n • i₅) * (γ 3 * γ 0) * εγ + (f • 1 + g • i₅) * (γ 0 * γ 1) * εγ)) =
      ![a - b * I, -d - c * I, -h + n * I, f + g * I] := by
  simp only [map_add, map_sub, map_mul, map_smul, map_one, toDirac_i₅, toDirac_εγ, γ, toDirac_e]
  funext k
  fin_cases k <;> simp [col, D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, Matrix.one_apply, Complex.ext_iff]

/-- The Dirac adjoint `Φ̄ = (F₄ Φ F₄)~`, whose matrix is `γ₀ Φ† γ₀`. -/
def bar (x : C41) : C41 := conj q41 (F 4 * x * F 4)

theorem F₄_mul_F₄ : F 4 * F 4 = 1 := by rw [e_mul_self]; simp

theorem bar_mul' (x y : C41) : bar (x * y) = bar y * bar x := by
  have : F 4 * (x * y) * F 4 = (F 4 * x * F 4) * (F 4 * y * F 4) := by
    simp only [mul_assoc]; rw [← mul_assoc (F 4) (F 4), F₄_mul_F₄, one_mul]
  rw [bar, this, conj_mul]; rfl

theorem bar_add (x y : C41) : bar (x + y) = bar x + bar y := by
  simp [bar, mul_add, add_mul, reverse.map_add]

theorem bar_smul (r : ℝ) (x : C41) : bar (r • x) = r • bar x := by
  simp [bar]

theorem bar_algebraMap (r : ℝ) : bar (algebraMap ℝ C41 r) = algebraMap ℝ C41 r := by
  rw [bar, ← Algebra.commutes, mul_assoc, F₄_mul_F₄, mul_one, conj_apply, AlgHom.commutes,
    reverse.commutes]

/-- The sign of `F_A` under the adjoint: `-1` for `F₄`, `1` otherwise. -/
def sgn (A : Fin 5) : ℝ := if A = 4 then -1 else 1

theorem bar_F (A : Fin 5) : bar (F A) = sgn A • F A := by
  fin_cases A <;> simp only [bar, sgn, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    norm_num <;> cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4]

theorem γ0D_mul_γ0D : γ0D * γ0D = 1 := by
  refine Matrix.ext ?_; intro a b
  fin_cases a <;> fin_cases b <;>
    simp [γ0D, Matrix.mul_apply, Matrix.diagonal]

theorem D_adj (A : Fin 5) : γ0D * (D A)ᴴ * γ0D = sgn A • D A := by
  fin_cases A <;> refine Matrix.ext ?_ <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    simp [sgn, D, γ0D, Matrix.mul_apply, Matrix.diagonal,
      Matrix.conjTranspose_apply]

theorem toDirac_bar (x : C41) : toDirac (bar x) = γ0D * (toDirac x)ᴴ * γ0D := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r =>
    rw [bar_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      γ0D_mul_γ0D]
  | add x y hx hy => rw [bar_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add, Matrix.mul_add,
      Matrix.add_mul]
  | mul_ι v x hx =>
    rw [bar_mul', map_mul, hx, map_mul, Matrix.conjTranspose_mul]
    have hv : toDirac (bar (ι (diag q41) v)) = γ0D * (toDirac (ι (diag q41) v))ᴴ * γ0D := by
      rw [ι_eq_sum, Fin.sum_univ_five]
      simp only [bar_add, bar_smul, bar_F, map_add, map_smul, toDirac_e, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, star_trivial, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, D_adj, smul_smul]
    rw [hv]
    calc γ0D * (toDirac (ι (diag q41) v))ᴴ * γ0D * (γ0D * (toDirac x)ᴴ * γ0D)
        = γ0D * (toDirac (ι (diag q41) v))ᴴ * (γ0D * γ0D) * (toDirac x)ᴴ * γ0D := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [γ0D_mul_γ0D, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Section 3.9, corrected: `Φ̄ Φ = (ψ̄ ψ) ε_γ` with `ψ̄ ψ = |ψ₁|² + |ψ₂|² - |ψ₃|² - |ψ₄|²`. -/
theorem bar_mul (Φ : C41) (hΦ : Φ ∈ Submodule.span C41 {εγ}) :
    toDirac (bar Φ * Φ) = (star (col (toDirac Φ)) ⬝ᵥ (γ0D *ᵥ col (toDirac Φ))) • Matrix.single 0 0 1 := by
  have h := (mem_ideal_iff Φ).1 hΦ
  rw [map_mul, toDirac_bar]
  ext a b
  have h0 : ∀ a k, k ≠ 0 → toDirac Φ a k = 0 := h
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, γ0D, Matrix.diagonal, Matrix.conjTranspose_apply,
      col, dotProduct, Matrix.mulVec, h0]

/-- Footnote 3 read literally: with `Φ_R = (Φ̃_L)*` as Clifford conjugation of `C(4,1)`, the product
`Φ_R Φ_L` is `0` at `Φ_L = ε_γ`, whose spinor has `ψ̄ψ = 1`, while the adjoint gives `ε_γ`. This
refutes the literal reading only, not the adjoint the `φᵢ` of section 3.9 intend. -/
theorem conj_printed : conj q41 εγ * εγ = 0 ∧ bar εγ * εγ = εγ := by
  constructor
  · simp only [εγ, i₅]; simp only [γ, Fin.isValue, Fin.reduceCastSucc]; cl_auto [q41_0, q41_1, q41_2, q41_3, q41_4]
  · apply toDirac_bijective.1
    rw [map_mul, toDirac_bar, toDirac_εγ]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, γ0D, Matrix.diagonal,
        Matrix.single_apply]

end DisCoLean.HileyCallaghan.Dirac

end
