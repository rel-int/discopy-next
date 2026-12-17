import DisCoLean.CopyDiscard.Signature
import DisCoLean.Mergenoise.Signature

/-!
# Signatures of biproduct diagrams

`discopy.biproduct` has the generators of `discopy.copydiscard` and those of
`discopy.mergenoise`: swaps, copies and merges, which its `Matrix` boxes
gather.
-/

namespace DisCoLean.Biproduct

open Monoidal (Free)

/-- The wires and the boxes that generate a free biproduct category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: its boxes, its swaps, its copies and
its merges. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Symmetric.Structural S.Ob ⊕ CopyDiscard.Structural S.Ob ⊕
    Mergenoise.Structural S.Ob
  dom := Sum.elim S.dom (Sum.elim Symmetric.Structural.dom
    (Sum.elim CopyDiscard.Structural.dom Mergenoise.Structural.dom))
  cod := Sum.elim S.cod (Sum.elim Symmetric.Structural.cod
    (Sum.elim CopyDiscard.Structural.cod Mergenoise.Structural.cod))

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  Symmetric.balanced fun x y => Free.Hom.box (S := S.toMonoidal) (.inr (.inl (.Swap x y)))

/-- The copies of `copydiscard`. -/
instance (S : Signature) : CopyDiscard.Structure S.toMonoidal where
  copy x n := Free.Hom.box (S := S.toMonoidal) (.inr (.inr (.inl (.Copy x n))))

/-- The merges of `mergenoise`. -/
instance (S : Signature) : Mergenoise.Structure S.toMonoidal where
  merge x n := Free.Hom.box (S := S.toMonoidal) (.inr (.inr (.inr (.Merge x n))))

end DisCoLean.Biproduct
