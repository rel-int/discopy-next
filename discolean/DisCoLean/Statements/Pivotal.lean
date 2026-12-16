import DisCoLean.Pivotal

/-!
# The free pivotal category and its diagrams

`Pivotal.Free` is the free pivotal category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.PivotalCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Pivotal
open _root_.DisCoLean.Pivotal CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Pivotal.Signature)

/-- The axiom `self_dual`: the left and the right adjoint of a type coincide.
Rules out: a pivotal wire with a winding number beyond its parity. -/
theorem self_dual (X : Ty S.toMonoidal) : Rigid.l X = Rigid.r X := l_eq_r X

/-- The axiom `pivotality`: the two transposes of a term coincide.
Rules out: a pivotal category that is only rigid. -/
theorem pivotality {A B : Ty S.toMonoidal} (f : Monoidal.Free.Hom S.toMonoidal A B) :
    Monoidal.Free.Rel (Rigid.transpose_left f).val (Rigid.transpose f).val :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.pivotality f)
  h

end DisCoLean.Statements.Pivotal
