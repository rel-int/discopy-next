import DisCoLean.Ribbon.Signature
import DisCoLean.Pivotal.Free
import DisCoLean.Balanced.Free

/-!
# The free ribbon category, as theory

`abc.RibbonCategory` is `abc.PivotalCategory` and `abc.BalancedTracedCategory`
together: it adds to their axioms `yanking`, the twist of a wire being the
trace of its braid with itself on either side, where the trace is defined
from the cups and the caps by the axiom `trace_duals`.
-/

namespace DisCoLean.Ribbon

open Monoidal (Free Ty)
open FreeMonoid (of)

variable {S : Monoidal.Signature} [Pivotal.Structure S] [Balanced.Structure S]

/-- `braid(x, x).trace(mem=x)`, by the axiom `trace_duals`. -/
def trace_braid (x : S.Ob) : Free.Hom S (of x) (of x) :=
  (((Free.Hom.id (of x)).tensor (Pivotal.cap x)).comp
    ((((Braided.Structure.braid x x).tensor (Free.Hom.id (of (Rigid.Structure.r x)))).cast
        (mul_assoc _ _ _) (mul_assoc _ _ _)).comp
      ((Free.Hom.id (of x)).tensor (Rigid.Structure.cup x)))).cast (mul_one _) (mul_one _)

/-- `braid(x, x).trace(mem=x, left=True)`. -/
def trace_braid_left (x : S.Ob) : Free.Hom S (of x) (of x) :=
  (((Rigid.cap_r x).tensor (Free.Hom.id (of x))).comp
    ((((Free.Hom.id (of (Rigid.Structure.r x))).tensor (Braided.Structure.braid x x)).cast
        (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm).comp
      ((Pivotal.cup_r x).tensor (Free.Hom.id (of x))))).cast (one_mul _) (one_mul _)

/-- A constructor for each side of the axiom `yanking` of
`abc.BalancedTracedCategory`, between two typed terms of the same boundary,
and one for the axioms of each parent of `abc.RibbonCategory`. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | pivotal {A B : Ty S} {t u : Free.Hom S A B} : Pivotal.Ax t u → Ax t u
  | balanced {A B : Ty S} {t u : Free.Hom S A B} : Balanced.Ax t u → Ax t u
  /-- The axiom `yanking`, on the left. -/
  | yanking_left (x : S.Ob) : Ax (trace_braid_left x) (Balanced.Structure.twist x)
  /-- The axiom `yanking`, on the right. -/
  | yanking_right (x : S.Ob) : Ax (trace_braid x) (Balanced.Structure.twist x)

/-- The free ribbon category: the terms of `abc.MonoidalCategory` on the
boxes, the cups, the caps, the braids and the twists, up to its axioms and
those of `abc.RibbonCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Ribbon
