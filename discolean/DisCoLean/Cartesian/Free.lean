import DisCoLean.Cartesian.Signature
import DisCoLean.Markov.Free

/-!
# The free cartesian category, as theory

`cartesian.Diagram` is a Markov diagram whose copies are natural too: its
axiom `copying`, copying the output of a box is applying it to two copies.
-/

namespace DisCoLean.Cartesian

open Monoidal (Free Ty)
open CopyDiscard (copy)

variable {S : Monoidal.Signature} [Balanced.Structure S] [CopyDiscard.Structure S]

/-- The axioms of `abc.MarkovCategory`, `discard_naturality` and `copying`. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | markov {A B : Ty S} {t u : Free.Hom S A B} : Markov.Ax t u → Ax t u
  /-- The axiom `copying` of `abc.CartesianCategory`. -/
  | copying {A B : Ty S} (f : Free.Hom S A B) :
      Ax (f.comp (copy (FreeMonoid.toList B))) ((copy (FreeMonoid.toList A)).comp (f.tensor f))

/-- The free cartesian category: the terms of `abc.MonoidalCategory` on the
boxes, the swaps and the copies, up to the axioms of `abc.CartesianCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Cartesian
