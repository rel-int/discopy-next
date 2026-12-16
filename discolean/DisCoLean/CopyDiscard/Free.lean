import DisCoLean.CopyDiscard.Signature
import DisCoLean.Symmetric.Free

/-!
# The free copy-discard category, as theory

`abc.MarkovCategory` adds to `abc.SymmetricCategory` a supply of commutative
comonoids, `copy(x, n)` and its counit `discard(x)`. Its axioms are stated on
the copies of a wire; the copy and the discard of a type are defined from
those of its wires by the axioms `copy_coherence` and `discard_coherence`,
which hold by construction.
-/

namespace DisCoLean.CopyDiscard

open Monoidal (Free Ty)
open FreeMonoid (of ofList)

variable {S : Monoidal.Signature} [Balanced.Structure S] [Structure S]

/-- `Diagram.discard` of a type, by the axiom `discard_coherence`. -/
def discard : (X : List S.Ob) → Free.Hom S (ofList X) 1
  | [] => Free.Hom.id 1
  | x :: X => (Structure.copy x 0).tensor (discard X)

/-- `Diagram.copy` of a type, by the axiom `copy_coherence`: the copies of
its wires, then the inner copies swapped. -/
def copy : (X : List S.Ob) → Free.Hom S (ofList X) (ofList X * ofList X)
  | [] => Free.Hom.id 1
  | x :: X => ((Structure.copy x 2).tensor (copy X)).comp
      ((((Free.Hom.id (of x)).tensor (Braided.braid_left x X)).tensor
        (Free.Hom.id (ofList X))).cast (by simp [mul_assoc]) (by simp [mul_assoc]))

/-- A constructor for each axiom of `abc.MarkovCategory`, between two typed
terms of the same boundary, on the copies of a wire, and one for those it
inherits. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | symmetric {A B : Ty S} {t u : Free.Hom S A B} : Symmetric.Ax t u → Ax t u
  /-- The axiom `copy_counitality`, the left copy discarded. -/
  | copy_counitality_left (x : S.Ob) :
      Ax ((Structure.copy x 2).comp ((Structure.copy x 0).tensor (Free.Hom.id (of x))))
        (Free.Hom.id (of x))
  /-- The axiom `copy_counitality`, the right copy discarded. -/
  | copy_counitality_right (x : S.Ob) :
      Ax ((Structure.copy x 2).comp ((Free.Hom.id (of x)).tensor (Structure.copy x 0)))
        (Free.Hom.id (of x))
  /-- The axiom `copy_coassociativity`, the left copy copied. -/
  | copy_coassociativity_left (x : S.Ob) :
      Ax ((Structure.copy x 2).comp ((Structure.copy x 2).tensor (Free.Hom.id (of x))))
        (Structure.copy x 3)
  /-- The axiom `copy_coassociativity`, the right copy copied. -/
  | copy_coassociativity_right (x : S.Ob) :
      Ax ((Structure.copy x 2).comp ((Free.Hom.id (of x)).tensor (Structure.copy x 2)))
        (Structure.copy x 3)
  /-- The axiom `copy_cocommutativity`. -/
  | copy_cocommutativity (x : S.Ob) :
      Ax ((Structure.copy x 2).comp (Braided.Structure.braid x x)) (Structure.copy x 2)

/-- The free copy-discard category: the terms of `abc.MonoidalCategory` on
the boxes, the swaps and the copies, up to its axioms and those of
`abc.MarkovCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.CopyDiscard
