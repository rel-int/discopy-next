import DisCoLean.Symmetric.Signature

/-!
# Signatures of copy-discard diagrams

`discopy.copydiscard` adds to `discopy.symmetric` the generator `Copy(x, n)`,
the `n` copies of a wire, `Discard(x)` being the case `n = 0`. A level below
that copies and discards says where its copies are with a `Structure`.
-/

namespace DisCoLean.CopyDiscard

open Monoidal (Free)
open FreeMonoid (of ofList)

/-- The copies of a monoidal signature: `MarkovCategory.comultiplication`,
the `n` copies of a wire. -/
class Structure (S : Monoidal.Signature) where
  /-- `Diagram.copy(x, n)`. -/
  copy (x : S.Ob) (n : ℕ) : Free.Hom S (of x) (ofList (List.replicate n x))

/-- The boundaries of the generators `copydiscard` adds. -/
inductive Structural (Ob : Type)
  /-- `copydiscard.Copy(x, n)`. -/
  | Copy (x : Ob) (n : ℕ)

namespace Structural

  variable {Ob : Type}

  def dom : Structural Ob → FreeMonoid Ob
    | Copy x _ => of x

  def cod : Structural Ob → FreeMonoid Ob
    | Copy x n => ofList (List.replicate n x)

end Structural

/-- The wires and the boxes that generate a free copy-discard category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: its boxes, its swaps and its copies. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Symmetric.Structural S.Ob ⊕ Structural S.Ob
  dom := Sum.elim S.dom (Sum.elim Symmetric.Structural.dom Structural.dom)
  cod := Sum.elim S.cod (Sum.elim Symmetric.Structural.cod Structural.cod)

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  Symmetric.balanced fun x y => Free.Hom.box (S := S.toMonoidal) (.inr (.inl (.Swap x y)))

/-- `Diagram.copy(x, n)`. -/
instance (S : Signature) : Structure S.toMonoidal where
  copy x n := Free.Hom.box (S := S.toMonoidal) (.inr (.inr (.Copy x n)))

end DisCoLean.CopyDiscard
