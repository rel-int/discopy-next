import DisCoLean.Symmetric.Signature

/-!
# Signatures of merge-noise diagrams

`discopy.mergenoise` adds to `discopy.symmetric` the generator `Merge(x, n)`,
the merge of `n` copies of a wire, `Noise(x)` being the case `n = 0`: the
dual of `discopy.copydiscard`. A level below that merges says where its
merges are with a `Structure`.
-/

namespace DisCoLean.Mergenoise

open Monoidal (Free)
open FreeMonoid (of ofList)

/-- The merges of a monoidal signature: `ComarkovCategory.multiplication`,
the merge of `n` copies of a wire. -/
class Structure (S : Monoidal.Signature) where
  /-- `Diagram.merge(x, n)`. -/
  merge (x : S.Ob) (n : ℕ) : Free.Hom S (ofList (List.replicate n x)) (of x)

/-- The boundaries of the generators `mergenoise` adds. -/
inductive Structural (Ob : Type)
  /-- `mergenoise.Merge(x, n)`. -/
  | Merge (x : Ob) (n : ℕ)

namespace Structural

  variable {Ob : Type}

  def dom : Structural Ob → FreeMonoid Ob
    | Merge x n => ofList (List.replicate n x)

  def cod : Structural Ob → FreeMonoid Ob
    | Merge x _ => of x

end Structural

/-- The wires and the boxes that generate a free merge-noise category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: its boxes, its swaps and its merges. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Symmetric.Structural S.Ob ⊕ Structural S.Ob
  dom := Sum.elim S.dom (Sum.elim Symmetric.Structural.dom Structural.dom)
  cod := Sum.elim S.cod (Sum.elim Symmetric.Structural.cod Structural.cod)

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  Symmetric.balanced fun x y => Free.Hom.box (S := S.toMonoidal) (.inr (.inl (.Swap x y)))

/-- `Diagram.merge(x, n)`. -/
instance (S : Signature) : Structure S.toMonoidal where
  merge x n := Free.Hom.box (S := S.toMonoidal) (.inr (.inr (.Merge x n)))

end DisCoLean.Mergenoise
