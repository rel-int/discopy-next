import DisCoLean.Comarkov.Signature
import DisCoLean.Mergenoise.Free

/-!
# The free comarkov category, as theory

`comarkov.Diagram` is a merge-noise diagram whose noise is natural: its
axiom `noise_naturality`, a box fed only noise gives noise.
-/

namespace DisCoLean.Comarkov

open Monoidal (Free Ty)
open Mergenoise (noise)

variable {S : Monoidal.Signature} [Balanced.Structure S] [Mergenoise.Structure S]

/-- The axioms of `abc.ComarkovCategory`, and `noise_naturality`. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | mergenoise {A B : Ty S} {t u : Free.Hom S A B} : Mergenoise.Ax t u → Ax t u
  /-- The axiom `noise_naturality`. -/
  | noise_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax ((noise (FreeMonoid.toList A)).comp f) (noise (FreeMonoid.toList B))

/-- The free comarkov category: the terms of `abc.MonoidalCategory` on the
boxes, the swaps and the merges, up to the axioms of `abc.ComarkovCategory`
and `noise_naturality`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Comarkov
