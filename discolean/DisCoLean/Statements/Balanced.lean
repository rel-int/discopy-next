import DisCoLean.Balanced

/-!
# The free balanced category and its diagrams

`Balanced.Free` is the free balanced category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.BalancedCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Balanced
open _root_.DisCoLean.Balanced CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Balanced.Signature)

/-- The axiom `twist_naturality`.
Rules out: a twist of types that is not natural. -/
theorem twist_naturality {f : Free S} {A B : Ty S.toMonoidal} (hf : f.Typing A B) :
    Monoidal.Free.Rel (S := S.toMonoidal) (.comp f (twist (FreeMonoid.toList B)))
      (.comp (twist (FreeMonoid.toList A)) f) :=
  .ax (Ax.twist_naturality hf)

/-- The axiom `balanced_twist` holds by construction: the twist of a wire and
a type is their braid, their twists and their braid back.
Rules out: a twist of types that forgets the braids. -/
theorem balanced_twist (x : S.toMonoidal.Ob) (X : List S.toMonoidal.Ob) :
    twist (S := S.toMonoidal) (x :: X) = .comp (Braided.braid_left x X)
      (.comp (.tensor (twist X) (Balanced.Structure.twist x)) (Braided.braid X (of x))) :=
  rfl

/-- **Coherence of `discopy.balanced`**: evaluating a term as a diagram is an
equivalence of categories, from the free balanced category to diagrams up to
interchange and the axioms of `abc.BalancedCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Balanced.free S

/-- **Coherence of `discopy.balanced`, against formal objects**: the free
balanced category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Balanced.coherence S

end DisCoLean.Statements.Balanced
