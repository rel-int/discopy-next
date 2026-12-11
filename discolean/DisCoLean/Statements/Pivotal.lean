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
theorem pivotality {A B : Ty S.toMonoidal} (f : Monoidal.Free.Hom S.toMonoidal A B) :
    Monoidal.Free.Rel (Rigid.transpose_left f).val (Rigid.transpose f).val :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.pivotality f)
  h

/-- **Coherence of `discopy.pivotal`**: evaluating a term as a diagram is an
equivalence of categories, from the free pivotal category to diagrams up to
interchange and the axioms of `abc.PivotalCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Pivotal.free S

/-- **Coherence of `discopy.pivotal`, against formal objects**: the free
pivotal category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Pivotal.coherence S

end DisCoLean.Statements.Pivotal
