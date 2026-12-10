import DisCoLean.Pivotal

/-!
# The free pivotal category and its diagrams

`Pivotal.Free` is the free pivotal category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.PivotalCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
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
theorem pivotality {f : Free S} {A B : Ty S.toMonoidal} (hf : f.Typing A B) :
    Monoidal.Free.Rel (S := S.toMonoidal) (Rigid.transpose_left f A B) (Rigid.transpose f A B) :=
  .ax (Ax.pivotality hf)

/-- **Coherence of `discopy.pivotal`**: evaluating a term as a diagram is an
equivalence of categories, from the free pivotal category to diagrams up to
interchange and the axioms of `abc.PivotalCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Pivotal.free S

end DisCoLean.Statements.Pivotal
