import DisCoLean.Markov.Signature
import DisCoLean.CopyDiscard.Free

/-!
# The free Markov category, as theory

`markov.Diagram` is a copy-discard diagram whose discards are natural: its
axiom `discard_naturality`, discarding the output of a term is discarding
its input.
-/

namespace DisCoLean.Markov

open Monoidal (Free Ty)
open CopyDiscard (discard)

variable {S : Monoidal.Signature} [Balanced.Structure S] [CopyDiscard.Structure S]

/-- The axioms of `abc.MarkovCategory`, and `discard_naturality`. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | copydiscard {A B : Ty S} {t u : Free.Hom S A B} : CopyDiscard.Ax t u → Ax t u
  /-- The axiom `discard_naturality`. -/
  | discard_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax (f.comp (discard (FreeMonoid.toList B))) (discard (FreeMonoid.toList A))

/-- The free Markov category: the terms of `abc.MonoidalCategory` on the
boxes, the swaps and the copies, up to the axioms of `abc.MarkovCategory`
and `discard_naturality`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Markov
