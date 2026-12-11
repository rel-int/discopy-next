import DisCoLean.ZW.Cap

/-!
# The crossing on a controlled state

Towards the closure of the states in normal form under the crossing. A wire
slides over a cap, a cup and `w` through crossings (`cross_cap`, `cup_cross`,
`cross_w`). A crossing between a copy of a leg of a `w` and its other leg is a
swap (`w_c_cross`): `unx` with a copy discarded. A crossing between the two
copies of a wire is a curl (`c_cross`), Proposition 5.17 of arXiv:1709.08086,
by `ant^n_x` and `unx`.
-/

namespace DisCoLean.ZW

universe u

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace Hom

variable {i j k l p q i' j' N K I J : ℕ}

/-- A wire slides over a cap through a crossing on either side. -/
theorem cross_cap :
    ((cross ⊠ idn 1) ≫ (idn 1 ⊠ cap) : Hom R 3 1) = (idn 1 ⊠ cross) ≫ (cap ⊠ idn 1) := by
  rw [← natEpsX, ← Category.assoc, whiskerLeft_comp, rei2, tensor_id, Category.id_comp]

/-- A wire slides under a cup through a crossing on either side. -/
theorem cup_cross :
    ((idn 1 ⊠ cup) ≫ (cross ⊠ idn 1) : Hom R 1 3) = (cup ⊠ idn 1) ≫ (idn 1 ⊠ cross) := by
  rw [← natEtaX]
  simp only [Category.assoc]
  rw [whiskerRight_comp, rei2, tensor_id, Category.comp_id]

/-- `w` on the second wire slides through a crossing: the mirror image of
`nat^w_x`. -/
theorem cross_w :
    (cross ≫ (w ⊠ idn 1) : Hom R 2 3) = (idn 1 ⊠ w) ≫ (cross ⊠ idn 1) ≫ (idn 1 ⊠ cross) := by
  have h := congrArg (· ≫ (cross ⊠ idn 1) ≫ (idn 1 ⊠ cross)) (natWX (R := R))
  simp only [Category.assoc] at h
  rw [whiskerRight_comp_assoc, rei2, tensor_id, Category.id_comp, whiskerLeft_comp, rei2,
    tensor_id, Category.comp_id] at h
  rw [h, ← Category.assoc, rei2, Category.id_comp]

/-- The shape of `unx` with the last copy discarded. -/
theorem unx_discard (Q : Hom R 2 2) :
    ((c ⊠ c) ≫ ((idn 1 ⊠ Q) ⊠ idn 1) ≫ (idn 3 ⊠ discardZ) : Hom R 2 3)
      = (c ⊠ idn 1) ≫ (idn 1 ⊠ Q) := by
  rw [effect_slide_right discardZ (idn 1 ⊠ Q), ← Category.assoc, id3',
    tensor_assoc (idn 2) (idn 1) discardZ, tensor_comp, Category.comp_id, unCoZR]

/-- A crossing between a copy of a leg of a `w` and its other leg is a swap. -/
theorem w_c_cross :
    (w ≫ (c ⊠ idn 1) ≫ (idn 1 ⊠ cross) : Hom R 1 3) = w ≫ (c ⊠ idn 1) ≫ (idn 1 ⊠ swap) := by
  rw [← unx_discard cross, ← unx_discard swap]
  have h := congrArg (· ≫ (idn 3 ⊠ discardZ)) (unx (R := R))
  simpa only [Category.assoc] using h

/-- A copy with its second output negated is `w₂` with a leg copied, bent. -/
theorem c_not_comp (Q : Hom R 2 2) :
    (c ≫ (idn 1 ⊠ not) ≫ Q : Hom R 1 2)
      = (idn 1 ⊠ (one ≫ w ≫ (c ⊠ idn 1) ≫ (idn 1 ⊠ Q))) ≫ (cap ⊠ idn 2) := by
  have hz : (z3 ≫ (idn 2 ⊠ not) : Hom R 0 3) = one ≫ w ≫ (c ⊠ idn 1) := by
    rw [← cup_c', Category.assoc, left_right, ← Category.assoc one, one_w, ← cup_not,
      Category.assoc, right_left]
  have e : (z3 ≫ (idn 1 ⊠ ((idn 1 ⊠ not) ≫ Q)) : Hom R 0 3)
      = one ≫ w ≫ (c ⊠ idn 1) ≫ (idn 1 ⊠ Q) := by
    rw [← whiskerLeft_comp, tensor_assoc' (idn 1) (idn 1) not, tensor_id, ← Category.assoc, hz]
    simp only [Category.assoc]
  have e2 : (idn 2 ⊠ ((idn 1 ⊠ not) ≫ Q) : Hom R 4 4)
      = idn 1 ⊠ (idn 1 ⊠ ((idn 1 ⊠ not) ≫ Q)) := by
    rw [tensor_assoc' (idn 1) (idn 1) ((idn 1 ⊠ not) ≫ Q), tensor_id]
  conv_lhs =>
    rw [c_def, Category.assoc, ← effect_slide_left cap ((idn 1 ⊠ not) ≫ Q), ← Category.assoc, e2,
      whiskerLeft_comp, e]

/-- A crossing after a copy with its second output negated is a swap. -/
theorem c_not_cross :
    (c ≫ (idn 1 ⊠ not) ≫ cross : Hom R 1 2) = c ≫ (idn 1 ⊠ not) ≫ swap := by
  rw [c_not_comp cross, c_not_comp swap, w_c_cross]

/-- A crossing between the two copies of a wire is a curl, Proposition 5.17 of
arXiv:1709.08086. -/
@[reassoc] theorem c_cross : (c ≫ cross : Hom R 1 2) = curl ≫ c := by
  have h1 : (c : Hom R 1 2) = not ≫ c ≫ (not ⊠ not) := by
    rw [natNC, ← Category.assoc, inv, Category.id_comp]
  have h2 : ((not ⊠ not) ≫ cross : Hom R 2 2) = (idn 1 ⊠ not) ≫ cross ≫ (curl ⊠ not) := by
    rw [← antNX, ← Category.assoc, right_left]
  have h3 : ((idn 1 ⊠ not) ≫ (not ⊠ curl) : Hom R 2 2) = (not ⊠ not) ≫ (idn 1 ⊠ curl) := by
    rw [tensor_comp, tensor_comp, Category.id_comp, Category.comp_id]
  calc (c ≫ cross : Hom R 1 2)
      = not ≫ c ≫ (not ⊠ not) ≫ cross := by
        conv_lhs => rw [h1]
        simp only [Category.assoc]
    _ = not ≫ (c ≫ (idn 1 ⊠ not) ≫ cross) ≫ (curl ⊠ not) := by
        rw [h2]
        simp only [Category.assoc]
    _ = not ≫ (c ≫ (idn 1 ⊠ not) ≫ swap) ≫ (curl ⊠ not) := by rw [c_not_cross]
    _ = not ≫ c ≫ (not ⊠ not) ≫ (idn 1 ⊠ curl) ≫ swap := by
        simp only [Category.assoc]
        rw [← swap_nat not curl, ← Category.assoc (idn 1 ⊠ not), h3]
        simp only [Category.assoc]
    _ = c ≫ (idn 1 ⊠ curl) ≫ swap := by
        rw [natNC_assoc, ← Category.assoc, inv, Category.id_comp]
    _ = curl ≫ c := by rw [swap_nat, c_swap_assoc, ph]

end Hom

end DisCoLean.ZW
