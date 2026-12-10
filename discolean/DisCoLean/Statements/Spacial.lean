import DisCoLean.Spacial

/-!
# The free spacial category and its diagrams

`Spacial.Free` is the free spacial category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.SpacialCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Spacial
open _root_.DisCoLean.Spacial CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Spacial.Signature)

/-- The axiom `scalar_sliding`: a scalar on the left of a term is the scalar
on its right.
Rules out: a relation on terms that keeps a scalar on its side. -/
theorem scalar_sliding {scalar f : Free S} {A B : Ty S.toMonoidal} (hs : scalar.Typing 1 1)
    (hf : f.Typing A B) :
    Monoidal.Free.Rel (S := S.toMonoidal) (.tensor scalar f) (.tensor f scalar) :=
  .ax (Ax.scalar_sliding hs hf)

/-- **Coherence of `discopy.spacial`**: evaluating a term as a diagram is an
equivalence of categories, from the free spacial category to diagrams up to
interchange and the axioms of `abc.SpacialCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Spacial.free S

end DisCoLean.Statements.Spacial
