import DisCoLean.Monoidal.Free

/-!
# Signatures of braided diagrams

`discopy.braided` adds the generator `Braid` to `discopy.monoidal`: the braid
of two wires and its dagger. A level below that has braids says where they
are in its signature with a `Structure`, e.g. `symmetric`, whose braid is its
swap, and inherits what `braided` says of them.
-/

namespace DisCoLean.Braided

open Monoidal (Free)
open FreeMonoid (of)

/-- The braids of a monoidal signature: a typed term for the braid of two
wires and one for its inverse, with the boundaries the rules `braiding` and
`inverse_braiding` of `abc.BraidedCategory` give them. -/
class Structure (S : Monoidal.Signature) where
  braid (x y : S.Ob) : Free.Hom S (of x * of y) (of y * of x)
  braid_inverse (x y : S.Ob) : Free.Hom S (of y * of x) (of x * of y)

/-- The boundaries of the generators `braided` adds. -/
inductive Structural (Ob : Type)
  /-- `braided.Braid(left, right, is_dagger)`. -/
  | Braid (left right : Ob) (is_dagger : Bool)

namespace Structural

  variable {Ob : Type}

  def dom : Structural Ob → FreeMonoid Ob
    | Braid left right false => of left * of right
    | Braid left right true => of right * of left

  def cod : Structural Ob → FreeMonoid Ob
    | Braid left right false => of right * of left
    | Braid left right true => of left * of right

end Structural

/-- The wires and the boxes that generate a free braided category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: its boxes and its braids. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Structural S.Ob
  dom := Sum.elim S.dom Structural.dom
  cod := Sum.elim S.cod Structural.cod

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

instance (S : Signature) : Structure S.toMonoidal where
  braid x y := Free.Hom.box (S := S.toMonoidal) (.inr (.Braid x y false))
  braid_inverse x y := Free.Hom.box (S := S.toMonoidal) (.inr (.Braid x y true))

end DisCoLean.Braided
