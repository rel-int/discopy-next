import DisCoLean.Balanced.Signature
import DisCoLean.Braided.Free

/-!
# The free balanced category, as theory

`abc.BalancedCategory` adds to `abc.BraidedCategory` the twist of a wire, its
inverse and their axioms. The twist of a type is defined from that of a wire
by the axioms `balanced_twist` and `twist_unit`, which hold by construction.
-/

namespace DisCoLean.Balanced

open Monoidal (Free Ty)
open FreeMonoid (of ofList)

variable {S : Monoidal.Signature} [Structure S]

/-- `Diagram.twist` of a type, an endomorphism, by the axioms `twist_unit`
and `balanced_twist`. -/
def twist : (X : List S.Ob) → Free.Hom S (ofList X) (ofList X)
  | [] => Free.Hom.id 1
  | x :: X => (Braided.braid_left x X).comp
      (((twist X).tensor (Structure.twist x)).comp (Braided.braid X (of x)))

/-- A constructor for each axiom of `abc.BalancedCategory`, between two typed
terms of the same boundary, and one for those it inherits. A twist has an
inverse, its dagger. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | braided {A B : Ty S} {t u : Free.Hom S A B} : Braided.Ax t u → Ax t u
  /-- The twist then its dagger. -/
  | twist_then_inverse (x : S.Ob) :
      Ax ((Structure.twist x).comp (Structure.twist_inverse x)) (Free.Hom.id (of x))
  /-- The dagger of the twist then the twist. -/
  | inverse_then_twist (x : S.Ob) :
      Ax ((Structure.twist_inverse x).comp (Structure.twist x)) (Free.Hom.id (of x))
  /-- The axiom `twist_naturality`. -/
  | twist_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax (A := A) (B := B) (f.comp (twist (FreeMonoid.toList B)))
        ((twist (FreeMonoid.toList A)).comp f)

/-- The free balanced category: the terms of `abc.MonoidalCategory` on the
boxes, the braids and the twists, up to its axioms and those of
`abc.BalancedCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Balanced
