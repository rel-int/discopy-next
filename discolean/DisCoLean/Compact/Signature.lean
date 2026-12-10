import DisCoLean.Pivotal.Signature
import DisCoLean.Symmetric.Signature

/-!
# Signatures of compact diagrams

`discopy.compact` has the generators of `discopy.pivotal` and that of
`discopy.symmetric`: cups, caps and swaps, on pivotal wires. Its braid is its
swap and its twist the identity, as `abc.CompactCategory` overrides them.
-/

namespace DisCoLean.Compact

open Pivotal (Wire)
open FreeMonoid (of)

/-- The objects and the boxes that generate a free compact category: a wire
is an object with a flag for its adjoint. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid (Wire Ob)
  cod : Box → FreeMonoid (Wire Ob)

/-- The monoidal signature of the level: its wires, its boxes, its cups, its
caps and its swaps. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := Wire S.Ob
  Box := S.Box ⊕ Rigid.Structural (Wire S.Ob) ⊕ Symmetric.Structural (Wire S.Ob)
  dom := Sum.elim S.dom (Sum.elim (Rigid.Structural.dom Wire.r) Symmetric.Structural.dom)
  cod := Sum.elim S.cod (Sum.elim (Rigid.Structural.cod Wire.r) Symmetric.Structural.cod)

instance (S : Signature) [DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob :=
  inferInstanceAs (DecidableEq (S.Ob × Bool))

instance (S : Signature) : Pivotal.Structure S.toMonoidal where
  r := Pivotal.Wire.r
  cup x := .box (.inr (.inl (.Cup x)))
  cap x := .box (.inr (.inl (.Cap x)))
  typing_cup x := .box (S := S.toMonoidal) (.inr (.inl (.Cup x)))
  typing_cap x := .box (S := S.toMonoidal) (.inr (.inl (.Cap x)))
  r_r := Pivotal.Wire.r_r

/-- `SymmetricCategory.braid`, `braid_inverse` and `twist`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal where
  braid x y := .box (.inr (.inr (.Swap x y)))
  braid_inverse x y := .box (.inr (.inr (.Swap y x)))
  typing_braid x y := .box (S := S.toMonoidal) (.inr (.inr (.Swap x y)))
  typing_braid_inverse x y := .box (S := S.toMonoidal) (.inr (.inr (.Swap y x)))
  twist x := .id (of x)
  twist_inverse x := .id (of x)
  typing_twist x := .id (of x)
  typing_twist_inverse x := .id (of x)

end DisCoLean.Compact
