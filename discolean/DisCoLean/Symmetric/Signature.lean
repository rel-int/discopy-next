import DisCoLean.Balanced.Signature

/-!
# Signatures of symmetric diagrams

`discopy.symmetric` has one generator beyond its boxes, `Swap`: the braid of
two wires is their swap, its inverse the swap the other way and the twist the
identity, as `abc.SymmetricCategory` overrides them.
-/

namespace DisCoLean.Symmetric

open Monoidal (Free)
open FreeMonoid (of)

/-- The boundaries of the generators `symmetric` adds. -/
inductive Structural (Ob : Type)
  /-- `symmetric.Swap(left, right)`. -/
  | Swap (left right : Ob)

namespace Structural

  variable {Ob : Type}

  def dom : Structural Ob → FreeMonoid Ob
    | Swap left right => of left * of right

  def cod : Structural Ob → FreeMonoid Ob
    | Swap left right => of right * of left

end Structural

/-- The wires and the boxes that generate a free symmetric category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: its boxes and its swaps. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Structural S.Ob
  dom := Sum.elim S.dom Structural.dom
  cod := Sum.elim S.cod Structural.cod

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- `SymmetricCategory.braid`, `braid_inverse` and `twist`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal where
  braid x y := .box (.inr (.Swap x y))
  braid_inverse x y := .box (.inr (.Swap y x))
  typing_braid x y := .box (S := S.toMonoidal) (.inr (.Swap x y))
  typing_braid_inverse x y := .box (S := S.toMonoidal) (.inr (.Swap y x))
  twist x := .id (of x)
  twist_inverse x := .id (of x)
  typing_twist x := .id (of x)
  typing_twist_inverse x := .id (of x)

end DisCoLean.Symmetric
