import DisCoLean.Cocartesian.Signature
import DisCoLean.Comarkov.Free

/-!
# The free cocartesian category, as theory

`cocartesian.Diagram` is a comarkov diagram whose merges are natural too:
its axiom `merge_naturality`, merging the inputs of a box is applying it to
each and merging.
-/

namespace DisCoLean.Cocartesian

open Monoidal (Free Ty)
open Mergenoise (merge)

variable {S : Monoidal.Signature} [Balanced.Structure S] [Mergenoise.Structure S]

/-- The axioms of `abc.ComarkovCategory`, `noise_naturality` and
`merge_naturality`. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | comarkov {A B : Ty S} {t u : Free.Hom S A B} : Comarkov.Ax t u → Ax t u
  /-- The axiom `merge_naturality` of `abc.CocartesianCategory`. -/
  | merge_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax ((merge (FreeMonoid.toList A)).comp f) ((f.tensor f).comp (merge (FreeMonoid.toList B)))

/-- The free cocartesian category: the terms of `abc.MonoidalCategory` on the
boxes, the swaps and the merges, up to the axioms of
`abc.CocartesianCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Cocartesian
