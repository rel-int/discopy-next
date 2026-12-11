import DisCoLean.Ribbon

/-!
# The free ribbon category and its diagrams

`Ribbon.Free` is the free ribbon category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.RibbonCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Ribbon
open _root_.DisCoLean.Ribbon CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Ribbon.Signature)

/-- The axiom `yanking`: the twist of a wire is the trace of its braid with
itself, on either side.
Rules out: a twist unrelated to the braid, as in a balanced category with
duals that is not tortile. -/
theorem yanking (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal) (trace_braid_left x).val
        (Balanced.Structure.twist x).val ∧
      Monoidal.Free.Rel (S := S.toMonoidal) (trace_braid x).val
        (Balanced.Structure.twist x).val :=
  ⟨.ax (Ax.yanking_left x), .ax (Ax.yanking_right x)⟩

/-- **Coherence of `discopy.ribbon`**: evaluating a term as a diagram is an
equivalence of categories, from the free ribbon category to diagrams up to
interchange and the axioms of `abc.RibbonCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Ribbon.free S

/-- **Coherence of `discopy.ribbon`, against formal objects**: the free
ribbon category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Ribbon.coherence S

end DisCoLean.Statements.Ribbon
