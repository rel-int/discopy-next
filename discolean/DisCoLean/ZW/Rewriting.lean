import DisCoLean.ZW.Hom

/-!
# Rewriting ZW diagrams towards their normal form

The algebra of the controlled states of `DisCoLean/ZW/NormalForm.lean`, proved
from the rules: the building blocks of the argument that every diagram rewrites
to its normal form (arXiv:1709.08086, Section 5.2). A work in progress towards
the axioms of `ZWCompletenessDraft.lean`.

The proofs rewrite in the category of `DisCoLean/ZW/Hom.lean`, where an
equation of the calculus is an equality; the namespace `Diagram` restates a
result on diagrams with `≈`.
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

namespace Hom

open CategoryTheory

variable {i j k l : ℕ}

/-- `w` is cocommutative for the swap. -/
@[reassoc] theorem w_swap : (w : Hom R 1 2) ≫ swap = w := by
  simpa only [zw_mk] using sound (Diagram.w_swap (R := R))
/-- A swap moves from one side of a cap to the other. -/
@[reassoc] theorem cap_reroute :
    ((idn 1 ⊠ swap) ≫ (cap ⊠ idn 1) : Hom R 3 1) = (swap ⊠ idn 1) ≫ (idn 1 ⊠ cap) := by
  simpa only [zw_mk] using sound (Diagram.cap_reroute (R := R))

/-- Two caps side by side close in either order. -/
theorem caps_slide : ((idn 2 ⊠ cap) ≫ cap : Hom R 4 0) = (cap ⊠ idn 2) ≫ cap := by
  rw [effect_right, effect_left]

/-- Two nested caps join the same wires with their two right inputs swapped
as with their two left inputs swapped. -/
theorem caps_swap :
    ((idn 2 ⊠ swap) ≫ ((idn 1 ⊠ cap) ⊠ idn 1) ≫ cap : Hom R 4 0)
    = (swap ⊠ idn 2) ≫ ((idn 1 ⊠ cap) ⊠ idn 1) ≫ cap := by
  conv_lhs =>
    rw [id2, tensor_assoc, tensor_assoc, whiskerLeft_comp_assoc, cap_reroute,
      ← whiskerLeft_comp_assoc, tensor_assoc' (idn 1) (idn 1) cap, ← id2, caps_slide,
      id2, tensor_assoc' cap, tensor_assoc' (idn 1) swap, whiskerRight_comp_assoc, cap_reroute,
      ← whiskerRight_comp_assoc, tensor_assoc swap, ← id2]

/-- `caps_swap` beside a wire: the two caps that close `m`. -/
theorem tail_swap :
    ((idn 3 ⊠ swap) ≫ ((idn 2 ⊠ cap) ⊠ idn 1) ≫ (idn 1 ⊠ cap) : Hom R 5 1)
    = ((idn 1 ⊠ swap) ⊠ idn 2) ≫ ((idn 2 ⊠ cap) ⊠ idn 1) ≫ (idn 1 ⊠ cap) := by
  have hT : (((idn 2 ⊠ cap) ⊠ idn 1) : Hom R 5 3) = idn 1 ⊠ ((idn 1 ⊠ cap) ⊠ idn 1) := by
    rw [id2, tensor_assoc (idn 1) (idn 1) cap, tensor_assoc (idn 1)]
  rw [hT, id3, tensor_assoc (idn 1) (idn 2) swap, tensor_assoc (idn 1) swap (idn 2),
    whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, caps_swap]

/-- The multiplication `m` is commutative. -/
@[reassoc] theorem m_swap : (swap ≫ m : Hom R 2 1) = m := by
  have hw : (((idn 1 ⊠ w) ⊠ idn 2) ≫ ((idn 1 ⊠ swap) ⊠ idn 2) : Hom R 4 5)
      = (idn 1 ⊠ w) ⊠ idn 2 := by
    rw [whiskerRight_comp, whiskerLeft_comp, w_swap]
  have hc : ((idn 2 ⊠ swap) ≫ ((idn 1 ⊠ w) ⊠ idn 2) : Hom R 4 5)
      = ((idn 1 ⊠ w) ⊠ idn 2) ≫ (idn 3 ⊠ swap) := by
    rw [right_left, left_right]
  rw [m_def, state_left_assoc, reassoc_of% hc, tail_swap, reassoc_of% hw]

/-- The swap is natural in two boxes on one wire each. -/
@[reassoc] theorem swap_nat (a b : Hom R 1 1) : (a ⊠ b) ≫ swap = swap ≫ (b ⊠ a) := by
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  simpa only [zw_mk] using sound (Diagram.swap_nat a b)

/-- The pairwise merge of one wire is `m`. -/
theorem merge_one : (merge 1 : Hom R 2 1) = m := by
  simpa only [zw_mk] using sound (Diagram.merge_one (R := R))

/-- The sum of two controlled states on one wire is commutative. -/
theorem plus_comm_one (a b : Hom R 1 1) : plus a b = plus b a := by
  unfold plus
  rw [merge_one]
  conv_lhs => rw [← w_swap_assoc, ← swap_nat_assoc, m_swap]

end Hom

/-- The multiplication `m` is commutative, in the calculus. -/
theorem Diagram.m_swap : (Diagram.swap ⨾ Diagram.m : Diagram R 2 1) ≈ Diagram.m :=
  Hom.exact Hom.m_swap

end DisCoLean.ZW
