import DisCoLean.ZW.Closure

/-!
# Controlled states are additive on the legs of `w`

The closure of the normal forms under the generators that are states (the cup
and the nodes `w₂`, `w₃`, `z₃`) is the tensor of two controlled states under
one control, `c ≫ (x ⊠ y)`. Pushing `y` into the two branches of the first node
of `x` duplicates it: one copy on each leg of a `w`, merged. So what the tensor
needs is that a controlled state is `Additive`: on the legs of `w`, each with a
copy (`dbl`), the merge of two copies of `y` is `y` on a copy of the input,
`copyW` being the case of a wire.

So far: the mirror image of `copyW` (`copyW'`), the base case
(`additive_zero`) and the `|0⟩` branch (`Additive.zeroCons`). The copy branch
and the sum are not proved yet.
-/

namespace DisCoLean.ZW

universe u

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace Hom

variable {i j k l p q i' j' N K I J : ℕ}

/-- The legs of `w`, then a copy of each: `|0⟩ ↦ |00⟩|00⟩` and
`|1⟩ ↦ |01⟩|01⟩ + |10⟩|10⟩`. -/
def dbl : Hom R 1 4 := w ≫ (c ⊠ c) ≫ ((idn 1 ⊠ swap) ⊠ idn 1)

/-- A morphism from one wire is additive on the legs of `w`: the merge of two
copies of it, one on a copy of each leg, is the morphism on a copy of the
input. -/
def Additive {n : ℕ} (y : Hom R 1 n) : Prop :=
  dbl ≫ tensor (idn 2) (pair y y) rfl rfl = c ≫ (w ⊠ y)

/-- A controlled state on no wire is additive: a label is a comonoid
homomorphism for `w`. -/
theorem additive_zero (r : R) : Additive (label r ≫ discardZ : Hom R 1 0) := by
  have hc : (c ≫ (idn 1 ⊠ (label r ≫ discardZ)) : Hom R 1 1) = label r := by
    rw [← whiskerLeft_comp, ← Category.assoc, phR', Category.assoc, unCoZR, Category.comp_id]
  unfold Additive dbl pair
  rw [merge_zero, Category.comp_id]
  simp only [Category.assoc]
  rw [swap_mid_effects, tensor_comp, hc, natRC, ← effect_right (label r ≫ discardZ) w,
    ← Category.assoc, hc]

/-- `|0⟩` beside a morphism is the morphism then `|0⟩` beside its outputs. -/
theorem cons_unit {n k : ℕ} (f : Hom R k n) (hk : k = 0 + k) :
    f ≫ tensor unitW (idn n) (Nat.zero_add n).symm (Nat.add_comm n 1)
      = tensor unitW f hk (Nat.add_comm n 1) := by
  conv_lhs => arg 1; rw [← unit_tensor f hk (Nat.zero_add n).symm]
  rw [tensor_comp, Category.id_comp, Category.comp_id]

/-- The `|0⟩` branch of an additive morphism is additive. -/
theorem Additive.zeroCons {n : ℕ} {a : Hom R 1 n} (h : Additive a) : Additive (zeroCons a) := by
  unfold Additive at h ⊢
  have e : (w ⊠ (a ≫ tensor unitW (idn n) (Nat.zero_add n).symm (Nat.add_comm n 1)))
      = (w ⊠ a) ≫ (idn 2 ⊠ tensor unitW (idn n) (Nat.zero_add n).symm (Nat.add_comm n 1)) := by
    rw [tensor_comp, Category.comp_id]
  rw [pair_zeroCons]
  unfold Hom.zeroCons
  rw [← cons_unit (pair a a), ← cons_unit a, tensor_idn_comp, e, ← Category.assoc,
    ← Category.assoc, h]

/-- The copies of two wires, then the block swap: the swap of each pair of
copies, then the copies. -/
theorem braid22 : ((idn 1 ⊠ swap) ⊠ idn 1 : Hom R 4 4) ≫ braid 2 2
    = (swap ⊠ swap) ≫ ((idn 1 ⊠ swap) ⊠ idn 1) := by
  have h1 : (swaps 2 ⊠ idn 1 : Hom R 4 4)
      = ((idn 1 ⊠ swap) ⊠ idn 1) ≫ (swap ⊠ idn 2) := by
    rw [swaps_two, ← whiskerRight_comp, id2, tensor_assoc' swap (idn 1) (idn 1)]
  have h2 : (tensor (idn 1) (swaps 2) rfl rfl : Hom R 4 4)
      = (idn 2 ⊠ swap) ≫ ((idn 1 ⊠ swap) ⊠ idn 1) := by
    rw [swaps_two, ← whiskerLeft_comp, id2, tensor_assoc (idn 1) (idn 1) swap,
      tensor_assoc (idn 1) swap (idn 1)]
  rw [braid_two, h1, h2]
  simp only [Category.assoc]
  rw [← Category.assoc, whiskerRight_comp, whiskerLeft_comp, swapSwap, tensor_id, tensor_id,
    Category.id_comp, ← Category.assoc, left_right]

/-- The mirror image of `copyW`: a copy then `w` on its first output is `w` then
a copy of each leg, the second copies multiplied. -/
theorem copyW' : (dbl ≫ (idn 2 ⊠ m) : Hom R 1 3) = c ≫ (w ⊠ idn 1) := by
  have h1 : (c ≫ (w ⊠ idn 1) : Hom R 1 3) = c ≫ (idn 1 ⊠ w) ≫ (swap ⊠ idn 1) ≫ (idn 1 ⊠ swap) := by
    have e := swap_natural (w : Hom R 1 2)
    rw [swaps_one] at e
    conv_rhs => rw [← c_swap, Category.assoc, ← Category.assoc swap, ← e]
    simp only [Category.assoc]
    rw [swaps_two_inv, Category.comp_id]
  have h3 : ((m ⊠ idn 2) ≫ (swap ⊠ idn 1) ≫ (idn 1 ⊠ swap) : Hom R 4 3)
      = braid 2 2 ≫ (idn 2 ⊠ m) := by
    have e := tensor_swaps (idn 2 : Hom R 2 2) (m : Hom R 2 1)
    have e' := congrArg (braid 2 2 ≫ ·) e
    beta_reduce at e'
    have bb := braid_braid (R := R) 2 2
    rw [reassoc_of% bb] at e'
    rw [← e']
    simp only [Category.assoc]
    rw [swaps_two_inv, Category.comp_id]
  have h2 := copyW (R := R)
  unfold dbl
  rw [h1, ← reassoc_of% h2]
  simp only [Category.assoc]
  conv_rhs => rw [h3, reassoc_of% (braid22 (R := R)), ← Category.assoc (c ⊠ c), tensor_comp,
    c_swap]

end Hom

end DisCoLean.ZW
