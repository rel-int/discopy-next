import DisCoLean.Pivotal.Signature
import DisCoLean.Rigid.Free

/-!
# The free pivotal category, as theory

`abc.PivotalCategory` adds to `abc.RigidCategory` that the left and the right
adjoint of a wire coincide, which its `Structure` says, and that so do the
two transposes of a morphism. Its trace is defined from the cups and the caps
by the axiom `trace_duals`.
-/

namespace DisCoLean.Pivotal

open Monoidal (Free Ty)
open FreeMonoid (of)

variable {S : Monoidal.Signature} [Structure S]

/-- `X.l == X.r`: the axiom `self_dual`, on types. -/
theorem l_eq_r (X : Ty S) : Rigid.l X = Rigid.r X := by
  have h : (⇑(Rigid.Structure.r (S := S)).symm : S.Ob → S.Ob) = ⇑(Rigid.Structure.r (S := S)) :=
    funext symm_apply
  unfold Rigid.l Rigid.r
  rw [h]

/-- `caps(x, x.r)`: the cap of a wire, whose left adjoint is its right one. -/
def cap (x : S.Ob) : Free.Hom S 1 (of x * of (Rigid.Structure.r x)) :=
  (Rigid.Structure.cap x).cast rfl (by rw [symm_apply])

/-- `cups(x.r, x)`: the cup of the adjoint of a wire, whose adjoint is the
wire. -/
def cup_r (x : S.Ob) : Free.Hom S (of (Rigid.Structure.r x) * of x) 1 :=
  (Rigid.Structure.cup (Rigid.Structure.r x)).cast (by rw [Structure.r_r]) rfl

/-- A constructor for each axiom of `abc.PivotalCategory`, between two typed
terms of the same boundary, and one for those it inherits. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | rigid {A B : Ty S} {t u : Free.Hom S A B} : Rigid.Ax t u → Ax t u
  /-- The axiom `pivotality`: the two transposes have the same boundary by
  the axiom `self_dual`. -/
  | pivotality {A B : Ty S} (f : Free.Hom S A B) :
      Ax ((Rigid.transpose_left f).cast (l_eq_r B) (l_eq_r A)) (Rigid.transpose f)

/-- The free pivotal category: the terms of `abc.MonoidalCategory` on the
boxes, the cups and the caps, up to its axioms and those of
`abc.PivotalCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Pivotal
