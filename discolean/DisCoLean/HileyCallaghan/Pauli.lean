import DisCoLean.HileyCallaghan.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The Schrödinger and Pauli particles in a Clifford algebra

The algebra of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach to quantum mechanics
A: the Schrödinger and Pauli particles* (2010, [arXiv:1011.4031](https://arxiv.org/abs/1011.4031)),
sections 2.1 to 2.3, 3.1 and 4.1. The dynamics of sections 2.4 to 2.6, 3.2 to 3.4 and 4.2 onwards
need derivatives of algebra-valued fields and are not here.

The paper takes the state of a particle to be an element `Φ_L = φ_L ε` of a minimal left ideal,
for a primitive idempotent `ε`, and its *Clifford density element* `ρ_c = Φ_L Φ̃_L`, with `~`
Clifford conjugation (2.1). For the Pauli algebra `C(3,0)` it chooses `ε = (1 + e₃)/2` and says
that `ε̃ = ε`; under Clifford conjugation `ε̃ = (1 - e₃)/2`, and then `Φ_L Φ̃_L = 0` for every
`Φ_L` in the ideal (`mul_conj_eq_zero`). The paper computes with `ρ_c = φ_L ε φ̃_L` for an even
`φ_L`, which is `Φ_L Φ_L†` for the reversion `†`, which does fix `ε`; that is the density element
here (`cde`).

Equation (4.7) gives the spin vector `U e₃ Ũ = ∑ aᵢ eᵢ` with signs that hold when the second
bivector of `U` (4.1) is `e₃₁` rather than the printed `e₁₃`, while (4.9) and (4.10) hold with the
printed `e₁₃`: both are proved (`spin_vector`, `spin_vector_e31`), and (4.7) as printed is refuted
(`spin_vector_printed`).
-/

open CliffordAlgebra Matrix Complex

noncomputable section

namespace DisCoLean.HileyCallaghan

/-! ## The Schrödinger algebra `C(0,1)` (section 3.1) -/

namespace Schrodinger

/-- `C(0,1)`, the Clifford algebra of one generator `e` with `e² = -1`: Mathlib's
`CliffordAlgebraComplex.Q`. -/
abbrev C01 := CliffordAlgebra CliffordAlgebraComplex.Q

/-- The generator `e`. -/
def e : C01 := ι _ (1 : ℝ)

theorem e_mul_e : e * e = -1 := by
  rw [e, ι_sq_scalar]; simp [CliffordAlgebraComplex.Q_apply]

/-- Clifford conjugation of `C(0,1)`. -/
def conj (x : C01) : C01 := reverse (involute x)

theorem conj_e : conj e = -e := by simp [conj, e]

theorem toComplex_e : CliffordAlgebraComplex.toComplex e = I := by
  simp [e, CliffordAlgebraComplex.toComplex_ι]

theorem isIdempotentElem_iff' (x : C01) :
    IsIdempotentElem x ↔ IsIdempotentElem (CliffordAlgebraComplex.equiv x) :=
  ⟨fun h => h.map _, fun h => by
    simpa using h.map (CliffordAlgebraComplex.equiv.symm : ℂ ≃ₐ[ℝ] C01)⟩

instance : Nontrivial C01 :=
  (CliffordAlgebraComplex.equiv.symm : ℂ ≃ₐ[ℝ] C01).injective.nontrivial

/-- Section 3.1: "There is only one idempotent in `C(0,1)`, namely `ε = 1`". The idempotents are
`0` and `1`, so `1` is the only nonzero one, and it is primitive. -/
theorem isIdempotentElem_iff (x : C01) : IsIdempotentElem x ↔ x = 0 ∨ x = 1 := by
  rw [isIdempotentElem_iff', IsIdempotentElem.iff_eq_zero_or_one]
  constructor
  · rintro (h | h)
    · left; simpa using congrArg CliffordAlgebraComplex.equiv.symm h
    · right; simpa using congrArg CliffordAlgebraComplex.equiv.symm h
  · rintro (rfl | rfl) <;> simp

theorem isPrimitiveIdempotent_iff (x : C01) : IsPrimitiveIdempotent x ↔ x = 1 := by
  constructor
  · rintro ⟨hx, h0, -⟩
    exact ((isIdempotentElem_iff x).1 hx).resolve_left h0
  · rintro rfl
    exact ⟨IsIdempotentElem.one, one_ne_zero, fun f hf _ _ => (isIdempotentElem_iff f).1 hf⟩

/-- The minimal left ideal of `ε = 1` is the whole algebra. -/
theorem isMinimalLeftIdeal_top : IsMinimalLeftIdeal (⊤ : Submodule C01 C01) := by
  rw [← Ideal.span_singleton_one]
  refine (isMinimalLeftIdeal_span_iff IsIdempotentElem.one).2 ⟨one_ne_zero, fun x _ hx0 => ?_⟩
  refine ⟨CliffordAlgebraComplex.equiv.symm (CliffordAlgebraComplex.equiv x)⁻¹, ?_⟩
  apply CliffordAlgebraComplex.equiv.injective
  have : CliffordAlgebraComplex.toComplex x ≠ 0 := by
    intro h; apply hx0; simpa using congrArg (CliffordAlgebraComplex.equiv.symm : ℂ ≃ₐ[ℝ] C01) h
  simpa using inv_mul_cancel₀ this

/-- The element `Φ_L = R (g₀ + g₁ e)` of the ideal. -/
def Φ (R g₀ g₁ : ℝ) : C01 := R • (g₀ • 1 + g₁ • e)

/-- Section 3.1: `Φ̃_L = R (g₀ - g₁ e)` and `ρ_c = Φ_L Φ̃_L = R² (g₀² + g₁²)`, which is `R²` when
`U Ũ = 1`. -/
theorem conj_Φ (R g₀ g₁ : ℝ) : conj (Φ R g₀ g₁) = R • (g₀ • 1 - g₁ • e) := by
  have h : conj (Φ R g₀ g₁) = R • (g₀ • conj 1 + g₁ • conj e) := by simp [conj, Φ]
  rw [h, conj_e]; simp [conj]; module

theorem cde (R g₀ g₁ : ℝ) : Φ R g₀ g₁ * conj (Φ R g₀ g₁) = (R ^ 2 * (g₀ ^ 2 + g₁ ^ 2)) • 1 := by
  rw [conj_Φ, Φ]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    e_mul_e, smul_neg]
  module

/-- Section 3.1: the isomorphism `C(0,1) ≅ ℂ` sends `e` to `i`, `Φ_L` to the wave function
`ψ = R (g₀ + i g₁)` and `ρ_c` to `ψ* ψ`. The paper prints `2 g₀ = ψ + ψ*` and `2 e g₁ = ψ - ψ*`
for the full `ψ`; with `φ_L = R U` both need `R` on the left: `2 R g₀ = ψ + ψ*` (page 12). -/
theorem toComplex_Φ (R g₀ g₁ : ℝ) :
    CliffordAlgebraComplex.toComplex (Φ R g₀ g₁) = R * (g₀ + g₁ * I) := by
  simp [Φ, toComplex_e, Complex.ext_iff]

theorem toComplex_cde (R g₀ g₁ : ℝ) :
    CliffordAlgebraComplex.toComplex (Φ R g₀ g₁ * conj (Φ R g₀ g₁)) =
      starRingEnd ℂ (R * (g₀ + g₁ * I)) * (R * (g₀ + g₁ * I)) := by
  rw [cde, map_smul, map_one]
  apply Complex.ext <;> simp [sq] <;> ring

end Schrodinger

/-! ## The Pauli algebra `C(3,0)` (section 4.1) -/

namespace Pauli

/-- The signature of `C(3,0)`: `eᵢ² = 1`. -/
def q : Fin 3 → ℝ := fun _ => 1

@[simp] theorem q_apply (i : Fin 3) : q i = 1 := rfl

/-- `C(3,0)`, generated by `e₁, e₂, e₃` with `eᵢ eⱼ + eⱼ eᵢ = 2 δᵢⱼ`. -/
abbrev C30 := Cl q

local notation "e₁" => e q 0
local notation "e₂" => e q 1
local notation "e₃" => e q 2

/-- The pseudoscalar `e₁₂₃`, which the paper writes `i`. -/
def i₃ : C30 := e₁ * e₂ * e₃

/-- The idempotent `ε = (1 + e₃)/2` of section 4.1. -/
def ε : C30 := (1 / 2 : ℝ) • (1 + e₃)

/-- The even element `U = g₀ + g₁ e₂₃ + g₂ e₁₃ + g₃ e₁₂` of (4.1). -/
def U (g₀ g₁ g₂ g₃ : ℝ) : C30 := g₀ • 1 + g₁ • (e₂ * e₃) + g₂ • (e₁ * e₃) + g₃ • (e₁ * e₂)

/-- The spin coefficients `aᵢ` of `U e₃ Ũ = ∑ aᵢ eᵢ` for `U` as in (4.1). -/
def a (g₀ g₁ g₂ g₃ : ℝ) : Fin 3 → ℝ :=
  ![2 * (g₀ * g₂ + g₁ * g₃), 2 * (g₀ * g₁ - g₂ * g₃), g₀ ^ 2 - g₁ ^ 2 - g₂ ^ 2 + g₃ ^ 2]

/-- The coefficients (4.7) as printed. -/
def aPrinted (g₀ g₁ g₂ g₃ : ℝ) : Fin 3 → ℝ :=
  ![2 * (g₁ * g₃ - g₀ * g₂), 2 * (g₀ * g₁ + g₂ * g₃), g₀ ^ 2 - g₁ ^ 2 - g₂ ^ 2 + g₃ ^ 2]

/-- The Pauli matrices. -/
def σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- The Pauli representation `eᵢ ↦ σᵢ`. -/
def toMatrix : C30 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ σ, fun v => by
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_three, diag,
      QuadraticMap.weightedSumSquares_apply, q, σ, Algebra.algebraMap_eq_smul_one]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> (try constructor) <;> ring1⟩

theorem toMatrix_e (i : Fin 3) : toMatrix (e q i) = σ i := by
  rw [toMatrix, e, lift_ι_apply]
  simp [Fintype.linearCombination_apply_single]

/-! ### Primitive idempotent and minimal left ideal -/

/-- The monomials `1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃`. -/
def basis8 : Fin 8 → C30 := ![1, e₁, e₂, e₃, e₁ * e₂, e₁ * e₃, e₂ * e₃, e₁ * (e₂ * e₃)]

macro "span_mem" : tactic => `(tactic| first
  | exact Submodule.subset_span ⟨0, rfl⟩ | exact Submodule.subset_span ⟨1, rfl⟩
  | exact Submodule.subset_span ⟨2, rfl⟩ | exact Submodule.subset_span ⟨3, rfl⟩
  | exact Submodule.subset_span ⟨4, rfl⟩ | exact Submodule.subset_span ⟨5, rfl⟩
  | exact Submodule.subset_span ⟨6, rfl⟩ | exact Submodule.subset_span ⟨7, rfl⟩
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨3, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨4, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨5, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨6, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨7, rfl⟩))

theorem span_basis8 : Submodule.span ℝ (Set.range basis8) = ⊤ := by
  refine span_eq_top q basis8 (Submodule.subset_span ⟨0, rfl⟩) fun k i => ?_
  fin_cases k <;> fin_cases i <;>
    simp only [basis8, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;>
    (try cl_norm) <;> (try simp only [q_apply, one_smul]) <;> span_mem

theorem toMatrix_i₃ : toMatrix i₃ = I • 1 := by
  simp only [i₃, map_mul, toMatrix_e]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [σ, Matrix.mul_apply, Fin.sum_univ_two]

/-- A complex number `z` acts on `C(3,0)` as `re z + im z i`. -/
def cx (z : ℂ) (x : C30) : C30 := z.re • x + z.im • (i₃ * x)

theorem toMatrix_cx (z : ℂ) (x : C30) : toMatrix (cx z x) = z • toMatrix x := by
  simp only [cx, map_add, map_smul, map_mul, toMatrix_i₃]
  ext a b
  simp [Complex.ext_iff, sub_eq_add_neg]

theorem toMatrix_surjective : Function.Surjective toMatrix := by
  intro M
  refine ⟨cx ((M 0 0 + M 1 1) / 2) 1 + cx ((M 0 1 + M 1 0) / 2) e₁ +
    cx (I * (M 0 1 - M 1 0) / 2) e₂ + cx ((M 0 0 - M 1 1) / 2) e₃, ?_⟩
  simp only [map_add, toMatrix_cx, map_one, toMatrix_e]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [σ] <;> apply Complex.ext <;> simp <;> ring

theorem toMatrix_bijective : Function.Bijective toMatrix := by
  refine ⟨?_, toMatrix_surjective⟩
  have := injective_of_surjective_of_span basis8 span_basis8 toMatrix.toLinearMap
    toMatrix_surjective (by simp [Module.finrank_matrix, Complex.finrank_real_complex])
  exact this

/-- `C(3,0)` is the algebra of complex `2 × 2` matrices, by the Pauli matrices (footnote 7:
Porteous's `C(2)`). -/
def equivMatrix : C30 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  AlgEquiv.ofBijective toMatrix toMatrix_bijective

theorem toMatrix_ε : toMatrix ε = Matrix.single 0 0 1 := by
  simp only [ε, map_smul, map_add, map_one, toMatrix_e]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [σ]

/-- Section 4.1: `ε = (1 + e₃)/2` is a primitive idempotent of `C(3,0)`. -/
theorem equivMatrix_symm_single : equivMatrix.symm (Matrix.single 0 0 1) = ε := by
  rw [AlgEquiv.symm_apply_eq]; exact toMatrix_ε.symm

theorem isPrimitiveIdempotent_ε : IsPrimitiveIdempotent ε := by
  have := (isPrimitiveIdempotent_single (D := ℂ) (0 : Fin 2)).map equivMatrix.symm.toRingEquiv
  simpa [equivMatrix_symm_single] using this

/-- Section 4.1: `ε` generates a minimal left ideal `C(3,0) ε`. -/
theorem isMinimalLeftIdeal_ε : IsMinimalLeftIdeal (Submodule.span C30 {ε}) := by
  have := isMinimalLeftIdeal_map (isIdempotentElem_single (D := ℂ) (0 : Fin 2))
    (isMinimalLeftIdeal_single 0) equivMatrix.symm.toRingEquiv
  simpa [equivMatrix_symm_single] using this

/-! ### Conjugations and the Clifford density element -/

/-- Section 4.1 says `ε = ε̃`; under Clifford conjugation (2.1), `ε̃ = (1 - e₃)/2`. -/
theorem conj_ε : conj q ε = (1 / 2 : ℝ) • (1 - e₃) := by
  simp only [ε]; cl_auto [q_apply]

theorem ε_mul_ε : ε * ε = ε := by
  simp only [ε]; cl_auto [q_apply]

theorem ε_mul_conj_ε : ε * conj q ε = 0 := by
  rw [conj_ε]; simp only [ε]; cl_auto [q_apply]

theorem conj_ε_ne : conj q ε ≠ ε := by
  intro h
  have := congrFun (congrFun (congrArg toMatrix h) 0) 0
  rw [conj_ε] at this
  simp [ε, toMatrix_e, σ] at this
  norm_num at this

/-- With Clifford conjugation, the density element (2.2) `Φ_L Φ̃_L` of every element of the
ideal vanishes. -/
theorem mul_conj_eq_zero (Φ : C30) (hΦ : Φ ∈ Submodule.span C30 {ε}) : Φ * conj q Φ = 0 := by
  rw [← (mem_span_singleton_idempotent ε_mul_ε).1 hΦ, conj_mul, mul_assoc, ← mul_assoc ε,
    ε_mul_conj_ε, zero_mul, mul_zero]

/-- Reversion fixes `ε`, and agrees with Clifford conjugation on even elements such as `U`, where
both give the `Ũ` of (4.1). -/
theorem reverse_ε : reverse ε = ε := by
  simp only [ε]; cl_auto [q_apply]

theorem conj_U (g₀ g₁ g₂ g₃ : ℝ) :
    conj q (U g₀ g₁ g₂ g₃) = g₀ • 1 - g₁ • (e₂ * e₃) - g₂ • (e₁ * e₃) - g₃ • (e₁ * e₂) := by
  simp only [U]; cl_auto [q_apply]

theorem reverse_U (g₀ g₁ g₂ g₃ : ℝ) : reverse (U g₀ g₁ g₂ g₃) = conj q (U g₀ g₁ g₂ g₃) := by
  simp only [U]; cl_auto [q_apply]

/-- (4.1): `U Ũ = Ũ U = ∑ gᵢ²`, which is `1` under the paper's normalisation. -/
theorem U_mul_conj (g₀ g₁ g₂ g₃ : ℝ) :
    U g₀ g₁ g₂ g₃ * conj q (U g₀ g₁ g₂ g₃) = (g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2) • 1 ∧
      conj q (U g₀ g₁ g₂ g₃) * U g₀ g₁ g₂ g₃ = (g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2) • 1 := by
  rw [conj_U]
  constructor <;> (simp only [U]; cl_auto [q_apply])

/-- The pseudoscalar `i = e₁₂₃` is central and squares to `-1` (paper B, section 3.4). -/
theorem i₃_mul_i₃ : i₃ * i₃ = -1 := by
  simp only [i₃]; cl_auto [q_apply]

theorem i₃_comm_e (i : Fin 3) : i₃ * e q i = e q i * i₃ := by
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, i₃] <;>
    cl_auto [q_apply]

theorem i₃_comm (x : C30) : i₃ * x = x * i₃ := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r => exact Algebra.commutes r i₃ |>.symm
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | mul_ι v x hx =>
    rw [← mul_assoc, hx, mul_assoc, mul_assoc, ι_eq_sum, Finset.mul_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, i₃_comm_e])

/-- (4.2): for `φ_L = R U` with `U Ũ = 1`, the density element `ρ_c = Φ_L Φ_L† = φ_L ε φ̃_L` is
`ρ (1 + U e₃ Ũ)/2` with `ρ = R²`. -/
theorem cde (R g₀ g₁ g₂ g₃ : ℝ) (hg : g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 = 1) :
    (R • U g₀ g₁ g₂ g₃ * ε) * reverse (R • U g₀ g₁ g₂ g₃ * ε) =
      (R ^ 2 / 2) • (1 + U g₀ g₁ g₂ g₃ * e₃ * conj q (U g₀ g₁ g₂ g₃)) := by
  have hU := (U_mul_conj g₀ g₁ g₂ g₃).1
  rw [hg, one_smul] at hU
  rw [reverse.map_mul, reverse_ε, map_smul, reverse_U]
  calc (R • U g₀ g₁ g₂ g₃ * ε) * (ε * R • conj q (U g₀ g₁ g₂ g₃))
      = R ^ 2 • (U g₀ g₁ g₂ g₃ * (ε * ε) * conj q (U g₀ g₁ g₂ g₃)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, sq]
    _ = (R ^ 2 / 2) • (1 + U g₀ g₁ g₂ g₃ * e₃ * conj q (U g₀ g₁ g₂ g₃)) := by
        rw [ε_mul_ε, ε, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hU, smul_smul]
        ring_nf

/-- (4.7), corrected: `U e₃ Ũ = ∑ aᵢ eᵢ` with `a₁ = 2(g₀g₂ + g₁g₃)` and `a₂ = 2(g₀g₁ - g₂g₃)`. -/
theorem spin_vector (g₀ g₁ g₂ g₃ : ℝ) :
    U g₀ g₁ g₂ g₃ * e₃ * conj q (U g₀ g₁ g₂ g₃) =
      a g₀ g₁ g₂ g₃ 0 • e₁ + a g₀ g₁ g₂ g₃ 1 • e₂ + a g₀ g₁ g₂ g₃ 2 • e₃ := by
  rw [conj_U]
  simp only [U, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  cl_auto [q_apply]

/-- (4.7) as printed fails for `U` as printed in (4.1), at `g = (3/5, 0, 4/5, 0)`. -/
theorem spin_vector_printed : ¬ ∀ g₀ g₁ g₂ g₃ : ℝ, g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 = 1 →
    U g₀ g₁ g₂ g₃ * e₃ * conj q (U g₀ g₁ g₂ g₃) =
      aPrinted g₀ g₁ g₂ g₃ 0 • e₁ + aPrinted g₀ g₁ g₂ g₃ 1 • e₂ + aPrinted g₀ g₁ g₂ g₃ 2 • e₃ := by
  intro h
  have := congrFun (congrFun (congrArg toMatrix (h (3 / 5) 0 (4 / 5) 0 (by norm_num))) 0) 1
  rw [spin_vector] at this
  simp [a, aPrinted, toMatrix_e, σ, Complex.ext_iff] at this
  norm_num at this

/-- (4.7) as printed holds for `U = g₀ + g₁ e₂₃ + g₂ e₃₁ + g₃ e₁₂`. -/
theorem spin_vector_e31 (g₀ g₁ g₂ g₃ : ℝ) :
    let U' : C30 := g₀ • 1 + g₁ • (e₂ * e₃) + g₂ • (e₃ * e₁) + g₃ • (e₁ * e₂)
    U' * e₃ * conj q U' =
      aPrinted g₀ g₁ g₂ g₃ 0 • e₁ + aPrinted g₀ g₁ g₂ g₃ 1 • e₂ + aPrinted g₀ g₁ g₂ g₃ 2 • e₃ := by
  intro U'
  simp only [U', aPrinted, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  cl_auto [q_apply]

/-- (4.6), corrected: each component of the spin `s = U e₃ Ũ / 2` is the Clifford scalar
`eᵢ · s = (eᵢ s + s eᵢ)/2 = aᵢ/2`. The paper writes the anticommutator with `U e₃ Ũ` over `2`,
which gives `aᵢ`; with `U e₃ Ũ` it needs `4` to give `aᵢ/2`. Equation (4.11) reads `2s` as the
Bloch vector. -/
theorem spin_component (g₀ g₁ g₂ g₃ : ℝ) (i : Fin 3) :
    let s : C30 := (1 / 2 : ℝ) • (U g₀ g₁ g₂ g₃ * e₃ * conj q (U g₀ g₁ g₂ g₃))
    (1 / 2 : ℝ) • (e q i * s + s * e q i) = (a g₀ g₁ g₂ g₃ i / 2) • 1 := by
  intro s
  simp only [s, spin_vector]
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> cl_auto [q_apply]

/-- (4.3)–(4.4): `ε e₁₂ ε = e₁₂ ε = i ε`, so that `Ŝ = Φ_L e₁₂ Φ_L† = i ρ (1 + U e₃ Ũ)/2`. -/
theorem ε_e12_ε : ε * (e₁ * e₂) * ε = e₁ * e₂ * ε := by
  simp only [ε]; cl_auto [q_apply]

theorem e12_ε : e₁ * e₂ * ε = i₃ * ε := by
  simp only [ε, i₃]; cl_auto [q_apply]

theorem spin_element (R g₀ g₁ g₂ g₃ : ℝ) (hg : g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 = 1) :
    (R • U g₀ g₁ g₂ g₃ * ε) * (e₁ * e₂) * reverse (R • U g₀ g₁ g₂ g₃ * ε) =
      i₃ * ((R ^ 2 / 2) • (1 + U g₀ g₁ g₂ g₃ * e₃ * conj q (U g₀ g₁ g₂ g₃))) := by
  rw [← cde R g₀ g₁ g₂ g₃ hg, reverse.map_mul, reverse_ε]
  calc (R • U g₀ g₁ g₂ g₃ * ε) * (e₁ * e₂) * (ε * reverse (R • U g₀ g₁ g₂ g₃))
      = R • U g₀ g₁ g₂ g₃ * (ε * (e₁ * e₂) * ε) * reverse (R • U g₀ g₁ g₂ g₃) := by
        simp only [mul_assoc]
    _ = i₃ * ((R • U g₀ g₁ g₂ g₃ * ε) * (ε * reverse (R • U g₀ g₁ g₂ g₃))) := by
        rw [ε_e12_ε, e12_ε, ← mul_assoc (R • U g₀ g₁ g₂ g₃), ← i₃_comm (R • U g₀ g₁ g₂ g₃)]
        conv_lhs => rw [← ε_mul_ε]
        simp only [mul_assoc]

/-! ### The spinor and the density matrix (4.8)–(4.11) -/

/-- The first column of a matrix, the spinor `Ψ` of (4.8). -/
def col (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ := fun k => M k 0

/-- The minimal left ideal `C(3,0) ε` is the space of Pauli spinors `ℂ²`, as modules over
`C(3,0)` acting by the Pauli matrices: the isomorphism takes the first column. This is the left
action `g'ψ`; the paper's two-sided rotation `g Φ_L g⁻¹` (page 5) is not stated here. -/
theorem mem_ideal_iff (Φ : C30) : Φ ∈ Submodule.span C30 {ε} ↔ ∀ a, toMatrix Φ a 1 = 0 := by
  rw [mem_span_singleton_idempotent ε_mul_ε]
  constructor
  · intro h a
    rw [← h, map_mul, toMatrix_ε]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  · intro h
    apply toMatrix_bijective.1
    rw [map_mul, toMatrix_ε]
    ext a b
    fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, h]

/-- The matrix whose first column is `ψ` and whose second column is `0`. -/
def colMatrix (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => if b = 0 then ψ a else 0

theorem colMatrix_mem (ψ : Fin 2 → ℂ) : equivMatrix.symm (colMatrix ψ) ∈ Submodule.span C30 {ε} := by
  rw [mem_ideal_iff]
  intro a
  change equivMatrix (equivMatrix.symm (colMatrix ψ)) a 1 = 0
  simp [colMatrix]

theorem spinor_equiv : ∃ T : Submodule.span C30 {ε} ≃ₗ[ℝ] (Fin 2 → ℂ),
    (∀ Φ, T Φ = col (toMatrix Φ)) ∧ ∀ (x : C30) Φ, T (x • Φ) = toMatrix x *ᵥ T Φ := by
  refine ⟨{ toFun Φ := col (toMatrix Φ)
            invFun ψ := ⟨_, colMatrix_mem ψ⟩
            map_add' Φ Φ' := by ext k; simp [col]
            map_smul' r Φ := by ext k; simp [col]
            left_inv Φ := by
              apply Subtype.ext
              change equivMatrix.symm _ = _
              rw [AlgEquiv.symm_apply_eq]
              have h := (mem_ideal_iff Φ).1 Φ.2
              ext a b
              fin_cases b <;> simp [colMatrix, col, equivMatrix, h]
            right_inv ψ := by
              ext k
              change equivMatrix (equivMatrix.symm (colMatrix ψ)) k 0 = ψ k
              simp [colMatrix] }, fun _ => rfl, fun x Φ => ?_⟩
  have h := (mem_ideal_iff Φ).1 Φ.2
  ext k
  simp [col, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- (4.9): the spinor of `U ε` is `ψ₁ = g₀ + i g₃` and `ψ₂ = g₂ + i g₁`. -/
theorem col_U_ε (g₀ g₁ g₂ g₃ : ℝ) :
    col (toMatrix (U g₀ g₁ g₂ g₃ * ε)) = ![g₀ + g₃ * I, g₂ + g₁ * I] := by
  rw [map_mul, toMatrix_ε]
  simp only [U, ε, map_add, map_smul, map_mul, map_one, toMatrix_e]
  ext k
  fin_cases k <;> simp [col, σ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] <;>
    apply Complex.ext <;> simp

/-- (4.10): `aᵢ = Ψ† σᵢ Ψ`, i.e. `a₁ = ψ₁ψ₂* + ψ₂ψ₁*`, `a₂ = i(ψ₁ψ₂* - ψ₂ψ₁*)` and
`a₃ = |ψ₁|² - |ψ₂|²`. -/
theorem a_eq (g₀ g₁ g₂ g₃ : ℝ) (i : Fin 3) :
    let ψ : Fin 2 → ℂ := ![g₀ + g₃ * I, g₂ + g₁ * I]
    (a g₀ g₁ g₂ g₃ i : ℂ) = star ψ ⬝ᵥ (σ i *ᵥ ψ) := by
  intro ψ
  fin_cases i <;>
    simp [ψ, a, σ, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp [sq] <;> ring

theorem σ_conjTranspose (i : Fin 3) : (σ i)ᴴ = σ i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [σ]

/-- Reversion is the conjugate transpose of the Pauli matrices. -/
theorem toMatrix_reverse (x : C30) : toMatrix (reverse x) = (toMatrix x)ᴴ := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    ext a b
    by_cases h : a = b <;> simp [Matrix.one_apply, h, eq_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.conjTranspose_add]
  | mul_ι v x hx =>
    rw [reverse.map_mul, reverse_ι, map_mul, map_mul, hx, Matrix.conjTranspose_mul]
    congr 1
    simp only [ι_eq_sum, map_sum, map_smul, toMatrix_e, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, σ_conjTranspose, star_trivial]

/-- (4.11): the matrix of the density element, unnormalised unless the spinor is a unit vector, `Φ_L Φ_L†` of an element of the ideal is the
density matrix `Ψ Ψ†` of its spinor. -/
theorem toMatrix_cde (Φ : C30) (hΦ : Φ ∈ Submodule.span C30 {ε}) :
    toMatrix (Φ * reverse Φ) = vecMulVec (col (toMatrix Φ)) (star (col (toMatrix Φ))) := by
  have h := (mem_ideal_iff Φ).1 hΦ
  rw [map_mul, toMatrix_reverse]
  ext a b
  simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, col, h]

/-- Page 7, the unnumbered equations after (2.2): the expectation value `⟨Ψ|B|Ψ⟩` is the
ordinary complex trace `tr(B ρ_c)`. -/
theorem expectation (B Φ : C30) (hΦ : Φ ∈ Submodule.span C30 {ε}) :
    trace (toMatrix (B * (Φ * reverse Φ))) =
      star (col (toMatrix Φ)) ⬝ᵥ (toMatrix B *ᵥ col (toMatrix Φ)) := by
  rw [map_mul, toMatrix_cde Φ hΦ]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  ring

/-- Two spinors have the same density matrix exactly when they differ by a phase. -/
theorem rank_one_eq_iff (ψ ψ' : Fin 2 → ℂ) :
    vecMulVec ψ (star ψ) = vecMulVec ψ' (star ψ') ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ ψ' = u • ψ := by
  constructor
  · intro h
    have hab (a b : Fin 2) : ψ a * starRingEnd ℂ (ψ b) = ψ' a * starRingEnd ℂ (ψ' b) := by
      simpa [vecMulVec_apply] using congrFun (congrFun h a) b
    by_cases h0 : ψ = 0
    · refine ⟨1, by simp, funext fun a => ?_⟩
      have := hab a a
      rw [h0, Pi.zero_apply, zero_mul, Complex.mul_conj, eq_comm, Complex.ofReal_eq_zero,
        Complex.normSq_eq_zero] at this
      simp [this, h0]
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
      replace hk : ψ k ≠ 0 := hk
      have hkk := hab k k
      rw [Complex.mul_conj, Complex.mul_conj] at hkk
      have hk' : ψ' k ≠ 0 := by
        intro h'; apply hk
        rw [h', Complex.normSq_zero, Complex.ofReal_zero, Complex.ofReal_eq_zero,
          Complex.normSq_eq_zero] at hkk
        exact hkk
      refine ⟨ψ' k / ψ k, ?_, funext fun a => ?_⟩
      · have hn : ‖ψ' k‖ = ‖ψ k‖ := by
          have := congrArg Complex.re hkk
          simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at this
          nlinarith [norm_nonneg (ψ k), norm_nonneg (ψ' k)]
        rw [norm_div, hn, div_self (norm_ne_zero_iff.2 hk)]
      · have ha := hab a k
        have hc : starRingEnd ℂ (ψ' k) ≠ 0 := by simpa using hk'
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
        rw [← Complex.mul_conj, ← Complex.mul_conj] at hkk
        apply mul_right_cancel₀ hc
        linear_combination (-ψ k) * ha + ψ a * hkk
  · rintro ⟨u, hu, rfl⟩
    have : starRingEnd ℂ u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    ext a b
    simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def]
    linear_combination (-(ψ a * starRingEnd ℂ (ψ b))) * this

/-- Section 2.3: the density element forgets exactly the phase of the spinor. This holds at one
point, including the zero spinor; for fields it gives a phase at each point, not one global phase. -/
theorem cde_eq_iff (Φ Φ' : C30) (hΦ : Φ ∈ Submodule.span C30 {ε})
    (hΦ' : Φ' ∈ Submodule.span C30 {ε}) :
    Φ * reverse Φ = Φ' * reverse Φ' ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧ col (toMatrix Φ') = u • col (toMatrix Φ) := by
  rw [← rank_one_eq_iff, ← toMatrix_cde Φ hΦ, ← toMatrix_cde Φ' hΦ']
  exact toMatrix_bijective.1.eq_iff.symm

end Pauli

end DisCoLean.HileyCallaghan

end
