import DisCoLean.HileyCallaghan.DiracBasis

/-! # The Dirac representation of `C(4,1)`

The real algebra `C(4,1)` of `DisCoLean.HileyCallaghan.Dirac` is the algebra of complex `4 × 4`
matrices, by the Dirac matrices of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach to
quantum mechanics B* (2010, [arXiv:1011.4033](https://arxiv.org/abs/1011.4033)), (3.10). -/

open CliffordAlgebra Matrix Complex

noncomputable section

namespace DisCoLean.HileyCallaghan.Dirac

local notation "F" => e q41

/-- `γ_μ = F_μ F₄`. -/
def γ (μ : Fin 4) : C41 := F μ.castSucc * F 4

/-- `i = F₅ = F₀₁₂₃₄`. -/
def i₅ : C41 := F 0 * (F 1 * (F 2 * (F 3 * F 4)))

/-- The idempotent `ε_γ = (1 + γ₀)(1 + i γ₁₂)/4` of (3.8). -/
def εγ : C41 := (1 / 4 : ℝ) • ((1 + γ 0) * (1 + i₅ * (γ 1 * γ 2)))

/-- The images of `F₀, …, F₄` in the Dirac representation: `F_μ = -γ_μ i γ₅` and `F₄ = -i γ₅`. -/
def D : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![0, I, 0, 0; -I, 0, 0, 0; 0, 0, 0, -I; 0, 0, I, 0],
    !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1],
    !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]]

/-- The Dirac matrix `γ₀` of (3.10). -/
def γ0D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]

/-- The Dirac representation of `C(4,1)`. -/
def toDirac : C41 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ D, fun v => by
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_five, diag,
      QuadraticMap.weightedSumSquares_apply, D, q41, Algebra.algebraMap_eq_smul_one]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;> (try constructor) <;> ring1⟩

theorem toDirac_e (A : Fin 5) : toDirac (F A) = D A := by
  rw [toDirac, e, lift_ι_apply]
  simp [Fintype.linearCombination_apply_single]

/-- Compute an entry of a product of the Dirac matrices. -/
macro "dirac_entries" : tactic => `(tactic| (refine Matrix.ext ?_ <;> intro a b <;>
  fin_cases a <;> fin_cases b <;>
    simp [D, γ0D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, Matrix.one_apply,
      Complex.ext_iff] <;> norm_num))


/-- (3.10): `γ₀` goes to the Dirac `γ₀` and `i` to `i`. -/
theorem toDirac_γ₀ : toDirac (γ 0) = γ0D := by
  simp only [γ, map_mul, toDirac_e]; dirac_entries

theorem toDirac_i₅ : toDirac i₅ = I • 1 := by
  simp only [i₅, map_mul, toDirac_e]; dirac_entries

/-- A complex number `z` acts on `C(4,1)` as `re z + im z i`. -/
def cx (z : ℂ) (x : C41) : C41 := z.re • x + z.im • (i₅ * x)

theorem toDirac_cx (z : ℂ) (x : C41) : toDirac (cx z x) = z • toDirac x := by
  simp only [cx, map_add, map_smul, map_mul, toDirac_i₅]
  ext a b
  simp [Complex.ext_iff, sub_eq_add_neg]

/-- The elements whose Dirac matrices are the matrix units `E_ab`. -/
def unit : Fin 4 → Fin 4 → C41
  | 0, 0 => (1 / 4 : ℝ) • ((1) - (F 3) + (F 0 * F 4) + (F 0 * (F 3 * F 4)))
  | 0, 1 => (1 / 4 : ℝ) • (-(F 1) - (F 1 * F 3) + (F 0 * (F 1 * F 4)) - (F 0 * (F 1 * (F 3 * F 4))))
  | 0, 2 => (1 / 4 : ℝ) • (-(F 0) - (F 4) - (F 0 * F 3) + (F 3 * F 4))
  | 0, 3 => (1 / 4 : ℝ) • (-(F 0 * F 1) + (F 1 * F 4) + (F 0 * (F 1 * F 3)) + (F 1 * (F 3 * F 4)))
  | 1, 0 => (1 / 4 : ℝ) • (-(F 1) + (F 1 * F 3) + (F 0 * (F 1 * F 4)) + (F 0 * (F 1 * (F 3 * F 4))))
  | 1, 1 => (1 / 4 : ℝ) • ((1) + (F 3) + (F 0 * F 4) - (F 0 * (F 3 * F 4)))
  | 1, 2 => (1 / 4 : ℝ) • (-(F 0 * F 1) + (F 1 * F 4) - (F 0 * (F 1 * F 3)) - (F 1 * (F 3 * F 4)))
  | 1, 3 => (1 / 4 : ℝ) • (-(F 0) - (F 4) + (F 0 * F 3) - (F 3 * F 4))
  | 2, 0 => (1 / 4 : ℝ) • ((F 0) - (F 4) - (F 0 * F 3) - (F 3 * F 4))
  | 2, 1 => (1 / 4 : ℝ) • (-(F 0 * F 1) - (F 1 * F 4) - (F 0 * (F 1 * F 3)) + (F 1 * (F 3 * F 4)))
  | 2, 2 => (1 / 4 : ℝ) • ((1) + (F 3) - (F 0 * F 4) + (F 0 * (F 3 * F 4)))
  | 2, 3 => (1 / 4 : ℝ) • ((F 1) - (F 1 * F 3) + (F 0 * (F 1 * F 4)) + (F 0 * (F 1 * (F 3 * F 4))))
  | 3, 0 => (1 / 4 : ℝ) • (-(F 0 * F 1) - (F 1 * F 4) + (F 0 * (F 1 * F 3)) - (F 1 * (F 3 * F 4)))
  | 3, 1 => (1 / 4 : ℝ) • ((F 0) - (F 4) + (F 0 * F 3) + (F 3 * F 4))
  | 3, 2 => (1 / 4 : ℝ) • ((F 1) + (F 1 * F 3) + (F 0 * (F 1 * F 4)) - (F 0 * (F 1 * (F 3 * F 4))))
  | 3, 3 => (1 / 4 : ℝ) • ((1) - (F 3) - (F 0 * F 4) - (F 0 * (F 3 * F 4)))


set_option maxHeartbeats 4000000 in
theorem toDirac_unit (a b : Fin 4) : toDirac (unit a b) = Matrix.single a b 1 := by
  fin_cases a <;> fin_cases b <;>
    simp only [unit, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_smul, map_add,
      map_sub, map_neg, map_mul, map_one, toDirac_e] <;> dirac_entries

theorem toDirac_surjective : Function.Surjective toDirac := by
  intro M
  refine ⟨∑ a, ∑ b, cx (M a b) (unit a b), ?_⟩
  simp only [map_sum, toDirac_cx, toDirac_unit]
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  simp [Matrix.smul_single]

theorem toDirac_bijective : Function.Bijective toDirac :=
  ⟨injective_of_surjective_of_span basis32 span_basis32 toDirac.toLinearMap toDirac_surjective
    (by simp [Module.finrank_matrix, Complex.finrank_real_complex]), toDirac_surjective⟩

/-- `C(4,1)` is the algebra of complex `4 × 4` matrices. -/
def equivDirac : C41 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ := AlgEquiv.ofBijective toDirac toDirac_bijective

theorem toDirac_εγ : toDirac εγ = Matrix.single 0 0 1 := by
  simp only [εγ, map_smul, map_add, map_mul, map_one, toDirac_i₅, γ, toDirac_e]; dirac_entries

end DisCoLean.HileyCallaghan.Dirac

end
