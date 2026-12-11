import DisCoLean.ZW.Rules

/-!
# Derived rules of the ZW calculus

Equalities the rules of `DisCoLean/ZW/Rules.lean` prove, towards the
rewriting of a diagram to its normal form, arXiv:1709.08086, Section 5.2: so
far, that `w` is cocommutative for the swap, which the thesis reads off the
symmetry of `w₃` in a sentence after Definition 5.7.
-/

namespace DisCoLean.ZW

universe u

open Diagram

variable {R : Type u} [CommRing R] {n m : ℕ}

instance : Trans (Eqv : Diagram R n m → Diagram R n m → Prop) Eqv Eqv := ⟨Eqv.trans⟩

namespace Diagram

/-- The counits of `w` on the outer two of four wires, bracketed for a swap
of the inner two or for two copies of `w`. -/
theorem counits_assoc : ((discardW ⊗ id 2) ⊗ discardW : Diagram R 4 2) ≈
    (discardW ⊗ id 1) ⊗ (id 1 ⊗ discardW) :=
  calc ((discardW ⊗ id 2) ⊗ discardW : Diagram R 4 2)
      ≈ (discardW ⊗ (id 1 ⊗ id 1)) ⊗ discardW :=
        .tensor rfl rfl (.tensor rfl rfl (.refl _) (.symm (.rule (.tensor_id rfl)))) (.refl _)
    _ ≈ ((discardW ⊗ id 1) ⊗ id 1) ⊗ discardW :=
        .tensor rfl rfl (.symm (.rule (.tensor_assoc _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)))
          (.refl _)
    _ ≈ (discardW ⊗ id 1) ⊗ (id 1 ⊗ discardW) :=
        .rule (.tensor_assoc _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)

/-- Two copies of `w` with their outer legs deleted are two wires. -/
theorem w_w_counits :
    ((w ⊗ w) ⨾ ((discardW ⊗ id 1) ⊗ (id 1 ⊗ discardW)) : Diagram R 2 2) ≈ id 2 :=
  calc ((w ⊗ w) ⨾ ((discardW ⊗ id 1) ⊗ (id 1 ⊗ discardW)) : Diagram R 2 2)
      ≈ (w ⨾ (discardW ⊗ id 1)) ⊗ (w ⨾ (id 1 ⊗ discardW)) :=
        .rule (.tensor_comp _ _ _ _ rfl rfl rfl)
    _ ≈ id 1 ⊗ id 1 := .tensor rfl rfl (.rule (.ax .unCoWL)) (.rule (.ax .unCoWR))
    _ ≈ id 2 := .rule (.tensor_id rfl)

/-- A swap of the inner two of four wires slides through the counits of the
outer two. -/
theorem swap_counits :
    ((id 1 ⊗ swap ⊗ id 1) ⨾ ((discardW ⊗ id 2) ⊗ discardW) : Diagram R 4 2) ≈
      ((discardW ⊗ id 2) ⊗ discardW) ⨾ swap :=
  calc ((id 1 ⊗ swap ⊗ id 1) ⨾ ((discardW ⊗ id 2) ⊗ discardW) : Diagram R 4 2)
      ≈ ((id 1 ⨾ discardW) ⊗ (swap ⨾ id 2)) ⊗ (id 1 ⨾ discardW) :=
        (Eqv.rule (.tensor_comp _ _ _ _ rfl rfl rfl)).trans
          (.tensor rfl rfl (.rule (.tensor_comp _ _ _ _ rfl rfl rfl)) (.refl _))
    _ ≈ (discardW ⊗ swap) ⊗ discardW :=
        .tensor rfl rfl (.tensor rfl rfl (.rule (.id_comp _)) (.rule (.comp_id _)))
          (.rule (.id_comp _))
    _ ≈ ((discardW ⨾ id 0) ⊗ (id 2 ⨾ swap)) ⊗ (discardW ⨾ id 0) :=
        .symm (.tensor rfl rfl (.tensor rfl rfl (.rule (.comp_id _)) (.rule (.id_comp _)))
          (.rule (.comp_id _)))
    _ ≈ ((discardW ⊗ id 2) ⊗ discardW) ⨾ ((id 0 ⊗ swap) ⊗ id 0) :=
        .symm ((Eqv.rule (.tensor_comp _ _ _ _ rfl rfl rfl)).trans
          (.tensor rfl rfl (.rule (.tensor_comp _ _ _ _ rfl rfl rfl)) (.refl _)))
    _ ≈ ((discardW ⊗ id 2) ⊗ discardW) ⨾ swap :=
        .comp (.refl _) ((Eqv.rule (.tensor_unit _)).trans (.rule (.unit_tensor _ rfl rfl)))

/-- `w` is cocommutative for the swap: delete the outer legs of both sides
of `nat^w_w`. -/
theorem w_swap : (w : Diagram R 1 2) ⨾ swap ≈ w := by
  have hR : (w : Diagram R 1 2) ⨾ (w ⊗ w) ⨾ ((discardW ⊗ id 2) ⊗ discardW) ≈ w :=
    calc (w : Diagram R 1 2) ⨾ (w ⊗ w) ⨾ ((discardW ⊗ id 2) ⊗ discardW)
        ≈ w ⨾ ((w ⊗ w) ⨾ ((discardW ⊗ id 1) ⊗ (id 1 ⊗ discardW))) :=
          (Eqv.rule (.comp_assoc _ _ _)).trans (.comp (.refl _) (.comp (.refl _) counits_assoc))
      _ ≈ w ⨾ id 2 := .comp (.refl _) w_w_counits
      _ ≈ w := .rule (.comp_id _)
  calc (w : Diagram R 1 2) ⨾ swap
      ≈ (w ⨾ (w ⊗ w) ⨾ ((discardW ⊗ id 2) ⊗ discardW)) ⨾ swap := .comp hR.symm (.refl _)
    _ ≈ w ⨾ (w ⊗ w) ⨾ (((discardW ⊗ id 2) ⊗ discardW) ⨾ swap) := .rule (.comp_assoc _ _ _)
    _ ≈ w ⨾ (w ⊗ w) ⨾ ((id 1 ⊗ swap ⊗ id 1) ⨾ ((discardW ⊗ id 2) ⊗ discardW)) :=
        .comp (.refl _) swap_counits.symm
    _ ≈ (w ⨾ (w ⊗ w) ⨾ (id 1 ⊗ swap ⊗ id 1)) ⨾ ((discardW ⊗ id 2) ⊗ discardW) :=
        .symm (.rule (.comp_assoc _ _ _))
    _ ≈ (w ⨾ (w ⊗ w)) ⨾ ((discardW ⊗ id 2) ⊗ discardW) := .comp (.rule (.ax .natWW)) (.refl _)
    _ ≈ w := hR

end Diagram

end DisCoLean.ZW
