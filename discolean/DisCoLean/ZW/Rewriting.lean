import DisCoLean.ZW.Calculus
import DisCoLean.ZW.NormalForm

/-!
# Rewriting ZW diagrams towards their normal form

The algebra of the controlled states of `DisCoLean/ZW/NormalForm.lean`, proved
from the rules: the building blocks of the argument that every diagram rewrites
to its normal form (arXiv:1709.08086, Section 5.2). A work in progress towards
the axioms of `ZWCompletenessDraft.lean`.
-/

namespace DisCoLean.ZW

universe u

open Diagram Eqv

variable {R : Type u} [CommRing R]

namespace Diagram

/-- The pairwise merge of one wire is the multiplication `m`. -/
theorem merge_one : (merge 1 : Diagram R 2 1) ≈ m := by
  unfold Diagram.merge Diagram.swaps
  calc (((id 1 ⊗ id 1) ⊗ id 0) ⨾ (m ⊗ merge 0) : Diagram R 2 1)
      ≈ id 2 ⨾ m := by
        apply Eqv.comp
        · exact (Eqv.rule (.tensor_unit _)).trans (by zw_tid)
        · exact Eqv.rule (.tensor_unit _)
    _ ≈ m := idComp _

/-- The sum of two controlled states on one wire is `w`, the two states, then
the multiplication `m`. -/
theorem plus_one (a b : Diagram R 1 1) : plus a b ≈ w ⨾ (a ⊗ b) ⨾ m := by
  show w ⨾ (a ⊗ b) ⨾ merge 1 ≈ w ⨾ (a ⊗ b) ⨾ m
  exact compLeft _ merge_one

end Diagram

end DisCoLean.ZW
