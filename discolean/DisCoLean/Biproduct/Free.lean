import DisCoLean.Biproduct.Signature
import DisCoLean.CopyDiscard.Free
import DisCoLean.Mergenoise.Free

/-!
# The free biproduct category, as theory

`abc.BiproductCategory` is cartesian and cocartesian: the axioms of
`abc.MarkovCategory` and of `abc.ComarkovCategory`, copy, discard, merge and
noise natural, and the four laws of a bialgebra between the copies and the
merges of a wire.
-/

namespace DisCoLean.Biproduct

open Monoidal (Free Ty)
open FreeMonoid (of toList)
open CopyDiscard (copy discard)
open Mergenoise (merge noise)

variable {S : Monoidal.Signature} [Balanced.Structure S] [CopyDiscard.Structure S]
  [Mergenoise.Structure S]

/-- A constructor for each axiom of `abc.BiproductCategory`, between two
typed terms of the same boundary, and one for each level it inherits. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | copydiscard {A B : Ty S} {t u : Free.Hom S A B} : CopyDiscard.Ax t u → Ax t u
  | mergenoise {A B : Ty S} {t u : Free.Hom S A B} : Mergenoise.Ax t u → Ax t u
  /-- The axiom `copy_naturality`. -/
  | copy_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax (f.comp (copy (toList B))) ((copy (toList A)).comp (f.tensor f))
  /-- The axiom `discard_naturality`. -/
  | discard_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax (f.comp (discard (toList B))) (discard (toList A))
  /-- The axiom `merge_naturality`. -/
  | merge_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax ((merge (toList A)).comp f) ((f.tensor f).comp (merge (toList B)))
  /-- The axiom `noise_naturality`. -/
  | noise_naturality {A B : Ty S} (f : Free.Hom S A B) :
      Ax ((noise (toList A)).comp f) (noise (toList B))
  /-- The axiom `bialgebra`. -/
  | bialgebra (x : S.Ob) :
      Ax ((Mergenoise.Structure.merge x 2).comp (CopyDiscard.Structure.copy x 2))
        (((CopyDiscard.Structure.copy x 2).tensor (CopyDiscard.Structure.copy x 2)).comp
          ((((Free.Hom.id (of x)).tensor (Braided.Structure.braid x x)).tensor
            (Free.Hom.id (of x))).comp
              ((Mergenoise.Structure.merge x 2).tensor (Mergenoise.Structure.merge x 2))))
  /-- The axiom `copy_noise`. -/
  | copy_noise (x : S.Ob) :
      Ax ((Mergenoise.Structure.merge x 0).comp (CopyDiscard.Structure.copy x 2))
        ((Mergenoise.Structure.merge x 0).tensor (Mergenoise.Structure.merge x 0))
  /-- The axiom `discard_merge`. -/
  | discard_merge (x : S.Ob) :
      Ax ((Mergenoise.Structure.merge x 2).comp (CopyDiscard.Structure.copy x 0))
        ((CopyDiscard.Structure.copy x 0).tensor (CopyDiscard.Structure.copy x 0))
  /-- The axiom `discard_noise`. -/
  | discard_noise (x : S.Ob) :
      Ax ((Mergenoise.Structure.merge x 0).comp (CopyDiscard.Structure.copy x 0)) (Free.Hom.id 1)

/-- The free biproduct category: the terms of `abc.MonoidalCategory` on the
boxes, the swaps, the copies and the merges, up to the axioms of
`abc.BiproductCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Biproduct
