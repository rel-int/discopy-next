import DisCoLean.Compact

/-!
# The free compact category and its diagrams

`Compact.Free` is the free compact category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.CompactCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Compact
open _root_.DisCoLean.Compact CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Compact.Signature)

/-- The axiom `reidemeister_1_cap`: a cap then a swap is the cap of the
adjoint.
Rules out: a compact category whose caps do not commute with its swaps. -/
theorem reidemeister_1_cap (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (Rigid.Structure.cap x).val (.box (.inr (.inr (.Swap x (Rigid.Structure.r x))))))
      (Rigid.Structure.cap (Rigid.Structure.r x)).val :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.reidemeister_1_cap x)
  h

/-- The twist of a compact category is the identity, so that `yanking` says
the trace of a swap is the identity.
Rules out: a compact category with a twist of its own. -/
theorem yanking (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal) (Ribbon.trace_braid x).val (.id (of x)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.ribbon (.yanking_right x))
  h

/-- **Coherence of `discopy.compact`**: evaluating a term as a diagram is an
equivalence of categories, from the free compact category to diagrams up to
interchange and the axioms of `abc.CompactCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Compact.free S

/-- **Coherence of `discopy.compact`, against formal objects**: the free
compact category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Compact.coherence S

end DisCoLean.Statements.Compact
