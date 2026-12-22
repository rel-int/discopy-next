import DisCoLean.Mergenoise.Signature
import DisCoLean.Symmetric.Free

/-!
# The free merge-noise category, as theory

`abc.ComarkovCategory` adds to `abc.SymmetricCategory` a supply of
commutative monoids, `merge(x, n)` and its unit `noise(x)`, the dual of
`abc.MarkovCategory`. Its axioms are stated on the merges of a wire; the
merge and the noise of a type are defined from those of its wires by the
axiom `merge_coherence` and its unit, which hold by construction.
-/

namespace DisCoLean.Mergenoise

open Monoidal (Free Ty)
open FreeMonoid (of ofList)

variable {S : Monoidal.Signature} [Balanced.Structure S] [Structure S]

/-- `Diagram.noise` of a type: the noise of its wires. -/
def noise : (X : List S.Ob) → Free.Hom S 1 (ofList X)
  | [] => Free.Hom.id 1
  | x :: X => (Structure.merge x 0).tensor (noise X)

/-- `Diagram.merge` of a type, by the axiom `merge_coherence`: the inner
copies swapped, then the merges of its wires. -/
def merge : (X : List S.Ob) → Free.Hom S (ofList X * ofList X) (ofList X)
  | [] => Free.Hom.id 1
  | x :: X => ((((Free.Hom.id (of x)).tensor (Braided.braid X (of x))).tensor
        (Free.Hom.id (ofList X))).cast (by simp [mul_assoc]) (by simp [mul_assoc])).comp
      ((Structure.merge x 2).tensor (merge X))

/-- A constructor for each axiom of `abc.ComarkovCategory`, between two typed
terms of the same boundary, on the merges of a wire, and one for those it
inherits. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | symmetric {A B : Ty S} {t u : Free.Hom S A B} : Symmetric.Ax t u → Ax t u
  /-- The axiom `merge_unitality`, noise on the left. -/
  | merge_unitality_left (x : S.Ob) :
      Ax (((Structure.merge x 0).tensor (Free.Hom.id (of x))).comp (Structure.merge x 2))
        (Free.Hom.id (of x))
  /-- The axiom `merge_unitality`, noise on the right. -/
  | merge_unitality_right (x : S.Ob) :
      Ax (((Free.Hom.id (of x)).tensor (Structure.merge x 0)).comp (Structure.merge x 2))
        (Free.Hom.id (of x))
  /-- The axiom `merge_associativity`, the left two merged first. -/
  | merge_associativity_left (x : S.Ob) :
      Ax (((Structure.merge x 2).tensor (Free.Hom.id (of x))).comp (Structure.merge x 2))
        (Structure.merge x 3)
  /-- The axiom `merge_associativity`, the right two merged first. -/
  | merge_associativity_right (x : S.Ob) :
      Ax (((Free.Hom.id (of x)).tensor (Structure.merge x 2)).comp (Structure.merge x 2))
        (Structure.merge x 3)
  /-- The axiom `merge_commutativity`. -/
  | merge_commutativity (x : S.Ob) :
      Ax ((Braided.Structure.braid x x).comp (Structure.merge x 2)) (Structure.merge x 2)

/-- The free merge-noise category: the terms of `abc.MonoidalCategory` on the
boxes, the swaps and the merges, up to its axioms and those of
`abc.ComarkovCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Mergenoise
