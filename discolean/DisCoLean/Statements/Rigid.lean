import DisCoLean.Rigid

/-!
# The free rigid category and its diagrams

`Rigid.Free` is the free rigid category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.RigidCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Rigid
open _root_.DisCoLean.Rigid CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Rigid.Signature)

/-- The axiom `snake_equations`, on a wire and on the right.
Rules out: a cup and a cap that do not cancel. -/
theorem snake_right (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (.tensor (.id (of x)) (Structure.cap (Structure.r x)).val)
        (.tensor (Structure.cup x).val (.id (of x)))) (.id (of x)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.snake_right x)
  h

/-- The axiom `snake_equations`, on a wire and on the left. -/
theorem snake_left (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (.tensor (Structure.cap x).val (.id (of x)))
        (.tensor (.id (of x)) (Structure.cup (Structure.r.symm x)).val)) (.id (of x)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.snake_left x)
  h

/-- A wire is the left adjoint of its right adjoint, and a type too.
Rules out: adjoints of a type that do not reverse its wires. -/
theorem l_r (X : Ty S.toMonoidal) : l (r X) = X ∧ r (l X) = X :=
  ⟨_root_.DisCoLean.Rigid.l_r X, _root_.DisCoLean.Rigid.r_l X⟩

/-- **Coherence of `discopy.rigid`**: evaluating a term as a diagram is an
equivalence of categories, from the free rigid category to diagrams up to
interchange and the axioms of `abc.RigidCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Rigid.free S

/-- **Coherence of `discopy.rigid`, against formal objects**: the free
rigid category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Rigid.coherence S

end DisCoLean.Statements.Rigid
