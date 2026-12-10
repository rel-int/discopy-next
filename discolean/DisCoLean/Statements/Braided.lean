import DisCoLean.Braided

/-!
# The free braided category and its diagrams

`Braided.Free` is the free braided category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.BraidedCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two.
-/

namespace DisCoLean.Statements.Braided
open _root_.DisCoLean.Braided CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Braided.Signature)

/-- The axiom `braid_then_inverse`.
Rules out: a braid with no inverse. -/
theorem braid_then_inverse (x y : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (Structure.braid x y) (Structure.braid_inverse x y)) (.id (of x * of y)) :=
  .ax (Ax.braid_then_inverse x y)

/-- The axiom `braid_naturality`: two terms side by side then the braid of
their codomains is the braid of their domains then the terms in the other
order.
Rules out: a braid of types that is not natural, e.g. one built from the
wires in the wrong order. -/
theorem braid_naturality {f g : Free S} {A B C D : Ty S.toMonoidal} (hf : f.Typing A B)
    (hg : g.Typing C D) :
    Monoidal.Free.Rel (S := S.toMonoidal) (.comp (.tensor f g) (braid (FreeMonoid.toList B) D))
      (.comp (braid (FreeMonoid.toList A) C) (.tensor g f)) :=
  .ax (Ax.braid_naturality hf hg)

/-- **Coherence of `discopy.braided`**: evaluating a term as a diagram is an
equivalence of categories, from the free braided category to diagrams up to
interchange and the axioms of `abc.BraidedCategory`, i.e. full, faithful and
essentially surjective.
Rules out: a diagram that is no term, and two terms with related diagrams
that the axioms do not relate. -/
theorem free [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Braided.free S

/-- **Coherence of `discopy.braided`, against formal objects**: the free
braided category in the style of Mathlib, i.e. the free monoidal category on
the generators of the level with formal objects, up to its axioms in any
context, is equivalent to diagrams up to interchange and those axioms.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with related diagrams that the axioms do not relate. -/
theorem coherence [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  _root_.DisCoLean.Braided.coherence S

end DisCoLean.Statements.Braided
