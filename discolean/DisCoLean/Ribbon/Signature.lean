import DisCoLean.Pivotal.Signature
import DisCoLean.Balanced.Signature

/-!
# Signatures of ribbon diagrams

`discopy.ribbon` has the generators of `discopy.pivotal` and those of
`discopy.balanced`: cups, caps, braids and twists, on pivotal wires.
-/

namespace DisCoLean.Ribbon

open Pivotal (Wire)

/-- The objects and the boxes that generate a free ribbon category: a wire
is an object with a flag for its adjoint. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid (Wire Ob)
  cod : Box → FreeMonoid (Wire Ob)

/-- The monoidal signature of the level: its wires, its boxes, its cups, its
caps, its braids and its twists. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := Wire S.Ob
  Box := S.Box ⊕ Rigid.Structural (Wire S.Ob) ⊕ Braided.Structural (Wire S.Ob) ⊕
    Balanced.Structural (Wire S.Ob)
  dom := Sum.elim S.dom (Sum.elim (Rigid.Structural.dom Wire.r)
    (Sum.elim Braided.Structural.dom Balanced.Structural.dom))
  cod := Sum.elim S.cod (Sum.elim (Rigid.Structural.cod Wire.r)
    (Sum.elim Braided.Structural.cod Balanced.Structural.cod))

instance (S : Signature) [DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob :=
  inferInstanceAs (DecidableEq (S.Ob × Bool))

instance (S : Signature) : Pivotal.Structure S.toMonoidal where
  r := Pivotal.Wire.r
  cup x := .box (.inr (.inl (.Cup x)))
  cap x := .box (.inr (.inl (.Cap x)))
  typing_cup x := .box (S := S.toMonoidal) (.inr (.inl (.Cup x)))
  typing_cap x := .box (S := S.toMonoidal) (.inr (.inl (.Cap x)))
  r_r := Pivotal.Wire.r_r

instance (S : Signature) : Balanced.Structure S.toMonoidal where
  braid x y := .box (.inr (.inr (.inl (.Braid x y false))))
  braid_inverse x y := .box (.inr (.inr (.inl (.Braid x y true))))
  typing_braid x y := .box (S := S.toMonoidal) (.inr (.inr (.inl (.Braid x y false))))
  typing_braid_inverse x y := .box (S := S.toMonoidal) (.inr (.inr (.inl (.Braid x y true))))
  twist x := .box (.inr (.inr (.inr (.Twist x false))))
  twist_inverse x := .box (.inr (.inr (.inr (.Twist x true))))
  typing_twist x := .box (S := S.toMonoidal) (.inr (.inr (.inr (.Twist x false))))
  typing_twist_inverse x := .box (S := S.toMonoidal) (.inr (.inr (.inr (.Twist x true))))

end DisCoLean.Ribbon
