import DisCoLean.Compact.Signature
import DisCoLean.Ribbon.Free

/-!
# The free compact category, as theory

`abc.CompactCategory` is `abc.RibbonCategory` where the braid is the swap and
the twist the identity, with the first Reidemeister move for the caps and for
the cups.
-/

namespace DisCoLean.Compact

open Monoidal (Free Ty)
open FreeMonoid (of)

variable {S : Monoidal.Signature} [Pivotal.Structure S] [Balanced.Structure S]

/-- A constructor for each axiom of `abc.CompactCategory`, between two typed
terms of the same boundary, and one for those it inherits. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | ribbon {A B : Ty S} {t u : Free.Hom S A B} : Ribbon.Ax t u → Ax t u
  /-- The axiom `reidemeister_1_cap`. -/
  | reidemeister_1_cap (x : S.Ob) :
      Ax ((Pivotal.cap x).comp (Braided.Structure.braid x (Rigid.Structure.r x))) (Rigid.cap_r x)
  /-- The axiom `reidemeister_1_cup`. -/
  | reidemeister_1_cup (x : S.Ob) :
      Ax ((Braided.Structure.braid x (Rigid.Structure.r x)).comp (Pivotal.cup_r x))
        (Rigid.Structure.cup x)

/-- The free compact category: the terms of `abc.MonoidalCategory` on the
boxes, the cups, the caps and the swaps, up to its axioms and those of
`abc.CompactCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Compact
