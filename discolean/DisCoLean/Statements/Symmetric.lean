import DisCoLean.Symmetric

/-!
# The free symmetric category and its diagrams

`Symmetric.Free` is the free symmetric category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.SymmetricCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Symmetric
open _root_.DisCoLean.Symmetric CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Symmetric.Signature)

/-- The axiom `swap_inverse`, on wires: a swap then the swap back is the
identity.
Rules out: a symmetric category whose swap is only a braid. -/
theorem swap_inverse (x y : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (.box (.inr (.Swap x y))) (.box (.inr (.Swap y x)))) (.id (of x * of y)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal)
    (Ax.balanced (.braided (.braid_then_inverse x y)))
  h

/-- **Coherence of `discopy.symmetric`**: evaluating a term as a diagram is an
equivalence of categories, from the free symmetric category to diagrams up to
interchange and the axioms of `abc.SymmetricCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Symmetric.free S

/-- **Coherence of `discopy.symmetric`, against formal objects**: the free
symmetric category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Symmetric.coherence S

end DisCoLean.Statements.Symmetric
