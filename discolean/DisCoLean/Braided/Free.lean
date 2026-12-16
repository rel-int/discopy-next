import DisCoLean.Braided.Signature
import DisCoLean.Spacial.Free

/-!
# The free braided category, as theory

`abc.BraidedCategory` adds to `abc.SpacialCategory` the braid of two wires,
its inverse and three axioms. The braid of two types is defined from that of
two wires by the hexagon axioms, which hold by construction.
-/

namespace DisCoLean.Braided

open Monoidal (Free Ty)
open FreeMonoid (of ofList)

variable {S : Monoidal.Signature} [Structure S]

/-- `Diagram.braid` of a wire and a type, by the axiom `hexagon_left`. -/
def braid_left (x : S.Ob) : (Y : List S.Ob) → Free.Hom S (of x * ofList Y) (ofList Y * of x)
  | [] => Free.Hom.id (of x)
  | y :: Y =>
    (((Structure.braid x y).tensor (Free.Hom.id (ofList Y))).comp
      (((Free.Hom.id (of y)).tensor (braid_left x Y)).cast (mul_assoc _ _ _).symm rfl)).cast
      (mul_assoc _ _ _) (mul_assoc _ _ _).symm

/-- `Diagram.braid` of two types, from their tensor to their tensor in the
other order, by the axiom `hexagon_right`. -/
def braid : (X : List S.Ob) → (Y : Ty S) → Free.Hom S (ofList X * Y) (Y * ofList X)
  | [], Y => (Free.Hom.id Y).cast (one_mul Y).symm (mul_one Y).symm
  | x :: X, Y =>
    (((Free.Hom.id (of x)).tensor (braid X Y)).comp
      (((braid_left x (FreeMonoid.toList Y)).tensor (Free.Hom.id (ofList X))).cast
        (mul_assoc _ _ _) rfl)).cast (mul_assoc _ _ _).symm (mul_assoc _ _ _)

/-- A constructor for each axiom of `abc.BraidedCategory`, between two typed
terms of the same boundary, and one for those it inherits. The hexagons
define the braid of two types. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | spacial {A B : Ty S} {t u : Free.Hom S A B} : Spacial.Ax t u → Ax t u
  /-- The axiom `braid_then_inverse`. -/
  | braid_then_inverse (x y : S.Ob) :
      Ax ((Structure.braid x y).comp (Structure.braid_inverse x y)) (Free.Hom.id (of x * of y))
  /-- The axiom `inverse_then_braid`. -/
  | inverse_then_braid (x y : S.Ob) :
      Ax ((Structure.braid_inverse x y).comp (Structure.braid x y)) (Free.Hom.id (of y * of x))
  /-- The axiom `braid_naturality`. -/
  | braid_naturality {A B C D : Ty S} (f : Free.Hom S A B) (g : Free.Hom S C D) :
      Ax (A := A * C) (B := D * B) ((f.tensor g).comp (braid (FreeMonoid.toList B) D))
        ((braid (FreeMonoid.toList A) C).comp (g.tensor f))

/-- The free braided category: the terms of `abc.MonoidalCategory` on the
boxes and the braids, up to its axioms and those of `abc.BraidedCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Braided
