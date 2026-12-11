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

/-- Two nested caps: the cap of two wires. -/
def cap2 : Hom R 4 0 := ((idn 1 ⊠ cap) ⊠ idn 1) ≫ cap

/-- `m` is `w` with its input bent up, on the two nested caps. -/
theorem m_eq : (m : Hom R 2 1) = ((cup ≫ (idn 1 ⊠ w)) ⊠ idn 2) ≫ (idn 1 ⊠ cap2) := by
  rw [cap2, m_def, whiskerRight_comp_assoc, id2, tensor_assoc (idn 1) (idn 1) cap,
    tensor_assoc (idn 1), whiskerLeft_comp]

/-- `w` bent up then down again is `w`. -/
theorem w_bend : ((idn 1 ⊠ (cup ≫ (idn 1 ⊠ w))) ≫ (cap ⊠ idn 2) : Hom R 1 2) = w := by
  rw [← whiskerLeft_comp_assoc, tensor_assoc' (idn 1) (idn 1) w, ← id2, effect_slide_left cap w,
    adj_assoc]

/-- `m` is the transpose of `w`. -/
theorem m_cap : ((idn 1 ⊠ m) ≫ cap : Hom R 3 0) = (w ⊠ idn 2) ≫ cap2 := by
  rw [m_eq, ← whiskerLeft_comp_assoc, tensor_assoc' (idn 1) (idn 1) cap2, ← id2,
    effect_right, ← effect_left cap cap2, tensor_assoc' (idn 1) _ (idn 2), id4,
    tensor_assoc' cap (idn 2) (idn 2), whiskerRight_comp_assoc, w_bend]

/-- Bending the output of a diagram down then up again gives it back. -/
theorem unbend (f : Hom R i 1) :
    tensor cup (idn i) (Nat.zero_add i).symm rfl
      ≫ tensor (idn 1) ((idn 1 ⊠ f) ≫ cap) (by omega) rfl = f := by
  have e1 : tensor (idn 1) ((idn 1 ⊠ f) ≫ cap) (by omega : 2 + i = 1 + (1 + i)) (rfl : 1 = 1 + 0)
      = tensor (idn 2) f rfl (rfl : 2 + 1 = 2 + 1) ≫ (idn 1 ⊠ cap) := by
    rw [id2, tensor_assoc (idn 1) (idn 1) f, tensor_comp, Category.id_comp]
  have e2 : tensor cup f (Nat.zero_add i).symm (rfl : 2 + 1 = 2 + 1) = f ≫ (cup ⊠ idn 1) := by
    conv_rhs => arg 1; rw [← unit_tensor f (Nat.zero_add i).symm (Nat.zero_add 1).symm]
    rw [tensor_comp, Category.id_comp, Category.comp_id]
  rw [e1, tensor_comp_assoc, Category.comp_id, Category.id_comp, e2, Category.assoc, adjR,
    Category.comp_id]

/-- Two diagrams with one output are equal when they are once a cap is put on
their output. -/
theorem cap_cancel {f g : Hom R i 1} (h : (idn 1 ⊠ f) ≫ cap = (idn 1 ⊠ g) ≫ cap) : f = g := by
  rw [← unbend f, ← unbend g, h]

/-- A cup under two nested caps is a cap. -/
theorem cup_cap2 : ((idn 2 ⊠ cup) ≫ cap2 : Hom R 2 0) = cap := by
  rw [cap2, id2, tensor_assoc (idn 1) (idn 1) cup, tensor_assoc (idn 1) cap (idn 1),
    whiskerLeft_comp_assoc, adj, ← id2, Category.id_comp]

/-- The unit of `m` is the transpose of the counit of `w`. -/
theorem unitW_cap : ((idn 1 ⊠ unitW) ≫ cap : Hom R 1 0) = discardW := by
  rw [unitW_def, ← whiskerLeft_comp_assoc, m_cap, exchange_assoc w cup, tensor_unit, cup_cap2,
    discardW_def]

/-- The left unit law of `m`. -/
theorem unit_m : ((unitW ⊠ idn 1) ≫ m : Hom R 1 1) = idn 1 := by
  apply cap_cancel
  rw [← whiskerLeft_comp_assoc, m_cap, exchange_assoc w, cap2, id2,
    tensor_assoc (idn 1) (idn 1) (unitW ⊠ idn 1), tensor_assoc' (idn 1) unitW (idn 1),
    tensor_assoc (idn 1) cap (idn 1), whiskerLeft_comp_assoc, whiskerRight_comp, unitW_cap,
    tensor_assoc' (idn 1) discardW (idn 1), whiskerRight_comp_assoc, unCoWR]

/-- A state on one wire slides through a swap. -/
@[reassoc] theorem state_swap (s : Hom R 0 1) : (s ⊠ idn 1) ≫ swap = idn 1 ⊠ s := by
  have h := swap_natural s
  rwa [swaps_one, swaps_zero, Category.id_comp] at h

/-- An effect on one wire slides through a swap. -/
@[reassoc] theorem swap_effect (e : Hom R 1 0) : swap ≫ (e ⊠ idn 1) = idn 1 ⊠ e := by
  have h := swap_natural e
  rw [swaps_one, swaps_zero, Category.comp_id] at h
  rw [h, ← Category.assoc, swapSwap, Category.id_comp]

/-- The right unit law of `m`. -/
theorem m_unit : ((idn 1 ⊠ unitW) ≫ m : Hom R 1 1) = idn 1 := by
  rw [← state_swap, Category.assoc, m_swap, unit_m]

/-- `w` is coassociative. -/
theorem w_coassoc : ((w : Hom R 1 2) ≫ (w ⊠ idn 1)) = w ≫ (idn 1 ⊠ w) := by
  have hL : (((idn 1 ⊠ swap) ⊠ idn 1) ≫ ((idn 1 ⊠ discardW) ⊠ idn 2) : Hom R 4 3)
      = idn 2 ⊠ (discardW ⊠ idn 1) := by
    rw [id2, tensor_assoc' (idn 1 ⊠ discardW) (idn 1) (idn 1), tensor_assoc (idn 1) discardW (idn 1),
      whiskerRight_comp, whiskerLeft_comp, swap_effect, tensor_assoc' (idn 1) (idn 1) discardW,
      tensor_assoc (idn 1 ⊠ idn 1) discardW (idn 1)]
  have h := congrArg (· ≫ ((idn 1 ⊠ discardW) ⊠ idn 2)) (natWW (R := R))
  simp only [Category.assoc] at h
  rw [hL, tensor_comp, tensor_comp, Category.comp_id, unCoWL, unCoWR] at h
  exact h

/-- Three nested caps: the cap of three wires. -/
def cap3 : Hom R 6 0 := ((idn 1 ⊠ cap2) ⊠ idn 1) ≫ cap

/-- Three nested caps, the innermost first. -/
theorem cap3_eq : (cap3 : Hom R 6 0) = ((idn 2 ⊠ cap) ⊠ idn 2) ≫ cap2 := by
  conv_lhs => rw [cap3, cap2, ← whiskerLeft_comp, ← whiskerRight_comp_assoc,
    tensor_assoc' (idn 1) (idn 1 ⊠ cap) (idn 1), tensor_assoc' (idn 1) (idn 1) cap, ← id2,
    tensor_assoc (idn 2 ⊠ cap) (idn 1) (idn 1), ← id2]
  rw [cap2]

/-- A product on the second input of `m`, transposed. -/
theorem m_cap_left :
    ((idn 2 ⊠ (m ⊠ idn 1)) ≫ cap2 : Hom R 5 0) = ((idn 1 ⊠ w) ⊠ idn 3) ≫ cap3 := by
  rw [cap2, id2, tensor_assoc (idn 1) (idn 1) (m ⊠ idn 1), tensor_assoc' (idn 1) m (idn 1),
    tensor_assoc (idn 1) cap (idn 1), whiskerLeft_comp_assoc, whiskerRight_comp, m_cap,
    ← whiskerRight_comp, ← whiskerLeft_comp_assoc, tensor_assoc' (idn 1) cap2 (idn 1),
    tensor_assoc w (idn 2) (idn 1), ← id3', tensor_assoc' (idn 1) w (idn 3), cap3]

/-- A product on the first input of `m`, transposed. -/
theorem m_cap_right :
    ((idn 2 ⊠ (idn 1 ⊠ m)) ≫ cap2 : Hom R 5 0) = ((w ⊠ idn 1) ⊠ idn 3) ≫ cap3 := by
  have h : (((idn 1 ⊠ cap) ⊠ idn 2) ≫ (w ⊠ idn 2) : Hom R 5 4)
      = ((w ⊠ idn 1) ⊠ idn 3) ≫ ((idn 2 ⊠ cap) ⊠ idn 2) := by
    rw [whiskerRight_comp, ← effect_slide_right cap w, ← whiskerRight_comp,
      tensor_assoc w (idn 2) (idn 2), ← id4, tensor_assoc w (idn 1) (idn 3), ← id4']
  rw [cap3_eq, ← reassoc_of% h]
  conv_lhs => rw [cap2, tensor_assoc' (idn 2) (idn 1) m, ← id3', right_left_assoc (idn 1 ⊠ cap) m,
    ← left_right_assoc (idn 1 ⊠ cap) m, m_cap]

/-- `m` is associative. -/
theorem m_assoc : ((m ⊠ idn 1) ≫ m : Hom R 3 1) = (idn 1 ⊠ m) ≫ m := by
  apply cap_cancel
  conv_lhs => rw [← whiskerLeft_comp_assoc, m_cap, exchange_assoc w, m_cap_left,
    whiskerRight_comp_assoc]
  conv_rhs => rw [← whiskerLeft_comp_assoc, m_cap, exchange_assoc w, m_cap_right,
    whiskerRight_comp_assoc]
  rw [w_coassoc]

end Hom

/-- The multiplication `m` is commutative, in the calculus. -/
theorem Diagram.m_swap : (Diagram.swap ⨾ Diagram.m : Diagram R 2 1) ≈ Diagram.m :=
  Hom.exact Hom.m_swap

end DisCoLean.ZW
