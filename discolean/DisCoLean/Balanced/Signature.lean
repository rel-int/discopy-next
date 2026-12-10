import DisCoLean.Braided.Signature

/-!
# Signatures of balanced diagrams

`discopy.balanced` adds the generator `Twist` to `discopy.braided`: the twist
of a wire and its dagger.
-/

namespace DisCoLean.Balanced

open Monoidal (Free)
open FreeMonoid (of)

/-- The braids and the twists of a monoidal signature: a term for the twist
of a wire and one for its inverse, typed as the rules `twisting` and
`inverse_twisting` of `abc.BalancedCategory` type them. -/
class Structure (S : Monoidal.Signature) extends Braided.Structure S where
  twist : S.Ob → Free S
  twist_inverse : S.Ob → Free S
  typing_twist (x : S.Ob) : (twist x).Typing (of x) (of x)
  typing_twist_inverse (x : S.Ob) : (twist_inverse x).Typing (of x) (of x)

/-- The boundaries of the generators `balanced` adds. -/
inductive Structural (Ob : Type)
  /-- `balanced.Twist(dom, is_dagger)`. -/
  | Twist (dom : Ob) (is_dagger : Bool)

namespace Structural

  variable {Ob : Type}

  def dom : Structural Ob → FreeMonoid Ob
    | Twist x _ => of x

  def cod : Structural Ob → FreeMonoid Ob
    | Twist x _ => of x

end Structural

/-- The wires and the boxes that generate a free balanced category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: its boxes, its braids and its twists. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Braided.Structural S.Ob ⊕ Structural S.Ob
  dom := Sum.elim S.dom (Sum.elim Braided.Structural.dom Structural.dom)
  cod := Sum.elim S.cod (Sum.elim Braided.Structural.cod Structural.cod)

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

instance (S : Signature) : Structure S.toMonoidal where
  braid x y := .box (.inr (.inl (.Braid x y false)))
  braid_inverse x y := .box (.inr (.inl (.Braid x y true)))
  typing_braid x y := .box (S := S.toMonoidal) (.inr (.inl (.Braid x y false)))
  typing_braid_inverse x y := .box (S := S.toMonoidal) (.inr (.inl (.Braid x y true)))
  twist x := .box (.inr (.inr (.Twist x false)))
  twist_inverse x := .box (.inr (.inr (.Twist x true)))
  typing_twist x := .box (S := S.toMonoidal) (.inr (.inr (.Twist x false)))
  typing_twist_inverse x := .box (S := S.toMonoidal) (.inr (.inr (.Twist x true)))

end DisCoLean.Balanced
