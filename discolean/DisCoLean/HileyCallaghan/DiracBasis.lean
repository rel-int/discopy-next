import DisCoLean.HileyCallaghan.Pauli

/-! # The monomial bases of `C(1,3)` and `C(4,1)`

The algebras of `DisCoLean.HileyCallaghan.Dirac`, with the products of generators that span them. -/

open CliffordAlgebra

namespace DisCoLean.HileyCallaghan.Dirac

/-- The metric `(1, -1, -1, -1)`. -/
def q : Fin 4 → ℝ := ![1, -1, -1, -1]

@[simp] theorem q_0 : q 0 = 1 := rfl
@[simp] theorem q_1 : q 1 = -1 := rfl
@[simp] theorem q_2 : q 2 = -1 := rfl
@[simp] theorem q_3 : q 3 = -1 := rfl

/-- `C(1,3)` over the reals. -/
abbrev C13 := Cl q

/-- The sixteen monomials of `C(1,3)`. -/
def basis16 : Fin 16 → C13 := ![(1), (e q 0), (e q 1), (e q 2), (e q 3), (e q 0 * e q 1), (e q 0 * e q 2), (e q 0 * e q 3), (e q 1 * e q 2), (e q 1 * e q 3), (e q 2 * e q 3), (e q 0 * (e q 1 * e q 2)), (e q 0 * (e q 1 * e q 3)), (e q 0 * (e q 2 * e q 3)), (e q 1 * (e q 2 * e q 3)), (e q 0 * (e q 1 * (e q 2 * e q 3)))]

macro "span_mem16" : tactic => `(tactic| first
  | exact Submodule.subset_span ⟨0, rfl⟩
  | exact Submodule.subset_span ⟨1, rfl⟩
  | exact Submodule.subset_span ⟨2, rfl⟩
  | exact Submodule.subset_span ⟨3, rfl⟩
  | exact Submodule.subset_span ⟨4, rfl⟩
  | exact Submodule.subset_span ⟨5, rfl⟩
  | exact Submodule.subset_span ⟨6, rfl⟩
  | exact Submodule.subset_span ⟨7, rfl⟩
  | exact Submodule.subset_span ⟨8, rfl⟩
  | exact Submodule.subset_span ⟨9, rfl⟩
  | exact Submodule.subset_span ⟨10, rfl⟩
  | exact Submodule.subset_span ⟨11, rfl⟩
  | exact Submodule.subset_span ⟨12, rfl⟩
  | exact Submodule.subset_span ⟨13, rfl⟩
  | exact Submodule.subset_span ⟨14, rfl⟩
  | exact Submodule.subset_span ⟨15, rfl⟩
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨3, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨4, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨5, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨6, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨7, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨8, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨9, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨10, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨11, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨12, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨13, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨14, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨15, rfl⟩))

set_option maxHeartbeats 4000000 in
theorem span_basis16 : Submodule.span ℝ (Set.range basis16) = ⊤ := by
  refine span_eq_top q basis16 (Submodule.subset_span ⟨0, rfl⟩) fun k i => ?_
  fin_cases k <;> fin_cases i <;>
    simp only [basis16, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;>
    (try cl_norm) <;> (try simp only [q_0, q_1, q_2, q_3, one_smul, neg_smul, neg_neg]) <;>
    span_mem16

/-- The metric `(-1, 1, 1, 1, 1)` of `C(4,1)`. -/
def q41 : Fin 5 → ℝ := ![-1, 1, 1, 1, 1]

abbrev C41 := Cl q41

/-- The thirty-two monomials of `C(4,1)`. -/
def basis32 : Fin 32 → C41 := ![(1), (e q41 0), (e q41 1), (e q41 2), (e q41 3), (e q41 4), (e q41 0 * e q41 1), (e q41 0 * e q41 2), (e q41 0 * e q41 3), (e q41 0 * e q41 4), (e q41 1 * e q41 2), (e q41 1 * e q41 3), (e q41 1 * e q41 4), (e q41 2 * e q41 3), (e q41 2 * e q41 4), (e q41 3 * e q41 4), (e q41 0 * (e q41 1 * e q41 2)), (e q41 0 * (e q41 1 * e q41 3)), (e q41 0 * (e q41 1 * e q41 4)), (e q41 0 * (e q41 2 * e q41 3)), (e q41 0 * (e q41 2 * e q41 4)), (e q41 0 * (e q41 3 * e q41 4)), (e q41 1 * (e q41 2 * e q41 3)), (e q41 1 * (e q41 2 * e q41 4)), (e q41 1 * (e q41 3 * e q41 4)), (e q41 2 * (e q41 3 * e q41 4)), (e q41 0 * (e q41 1 * (e q41 2 * e q41 3))), (e q41 0 * (e q41 1 * (e q41 2 * e q41 4))), (e q41 0 * (e q41 1 * (e q41 3 * e q41 4))), (e q41 0 * (e q41 2 * (e q41 3 * e q41 4))), (e q41 1 * (e q41 2 * (e q41 3 * e q41 4))), (e q41 0 * (e q41 1 * (e q41 2 * (e q41 3 * e q41 4))))]

macro "span_mem32" : tactic => `(tactic| first
  | exact Submodule.subset_span ⟨0, rfl⟩
  | exact Submodule.subset_span ⟨1, rfl⟩
  | exact Submodule.subset_span ⟨2, rfl⟩
  | exact Submodule.subset_span ⟨3, rfl⟩
  | exact Submodule.subset_span ⟨4, rfl⟩
  | exact Submodule.subset_span ⟨5, rfl⟩
  | exact Submodule.subset_span ⟨6, rfl⟩
  | exact Submodule.subset_span ⟨7, rfl⟩
  | exact Submodule.subset_span ⟨8, rfl⟩
  | exact Submodule.subset_span ⟨9, rfl⟩
  | exact Submodule.subset_span ⟨10, rfl⟩
  | exact Submodule.subset_span ⟨11, rfl⟩
  | exact Submodule.subset_span ⟨12, rfl⟩
  | exact Submodule.subset_span ⟨13, rfl⟩
  | exact Submodule.subset_span ⟨14, rfl⟩
  | exact Submodule.subset_span ⟨15, rfl⟩
  | exact Submodule.subset_span ⟨16, rfl⟩
  | exact Submodule.subset_span ⟨17, rfl⟩
  | exact Submodule.subset_span ⟨18, rfl⟩
  | exact Submodule.subset_span ⟨19, rfl⟩
  | exact Submodule.subset_span ⟨20, rfl⟩
  | exact Submodule.subset_span ⟨21, rfl⟩
  | exact Submodule.subset_span ⟨22, rfl⟩
  | exact Submodule.subset_span ⟨23, rfl⟩
  | exact Submodule.subset_span ⟨24, rfl⟩
  | exact Submodule.subset_span ⟨25, rfl⟩
  | exact Submodule.subset_span ⟨26, rfl⟩
  | exact Submodule.subset_span ⟨27, rfl⟩
  | exact Submodule.subset_span ⟨28, rfl⟩
  | exact Submodule.subset_span ⟨29, rfl⟩
  | exact Submodule.subset_span ⟨30, rfl⟩
  | exact Submodule.subset_span ⟨31, rfl⟩
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨3, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨4, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨5, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨6, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨7, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨8, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨9, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨10, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨11, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨12, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨13, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨14, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨15, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨16, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨17, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨18, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨19, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨20, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨21, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨22, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨23, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨24, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨25, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨26, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨27, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨28, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨29, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨30, rfl⟩)
  | exact Submodule.neg_mem _ (Submodule.subset_span ⟨31, rfl⟩))

@[simp] theorem q41_0 : q41 0 = -1 := rfl
@[simp] theorem q41_1 : q41 1 = 1 := rfl
@[simp] theorem q41_2 : q41 2 = 1 := rfl
@[simp] theorem q41_3 : q41 3 = 1 := rfl
@[simp] theorem q41_4 : q41 4 = 1 := rfl

set_option maxHeartbeats 8000000 in
theorem span_basis32 : Submodule.span ℝ (Set.range basis32) = ⊤ := by
  refine span_eq_top q41 basis32 (Submodule.subset_span ⟨0, rfl⟩) fun k i => ?_
  fin_cases k <;> fin_cases i <;>
    simp only [basis32, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;>
    (try cl_norm) <;>
    (try simp only [q41_0, q41_1, q41_2, q41_3, q41_4, one_smul, neg_smul, neg_neg]) <;>
    span_mem32

end DisCoLean.HileyCallaghan.Dirac
