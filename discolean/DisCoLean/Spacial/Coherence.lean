import DisCoLean.Spacial.Free
import DisCoLean.Monoidal.Formal

/-!
# Coherence: spacial diagrams are the free spacial category

The diagrams of `discopy.spacial` are monoidal diagrams. Python compares them
on the nose, where a scalar does not slide, and up to `scalar_sliding` on
their maps (`discopy.cmap.CMap`); here the axiom is a step of the diagrams, so
that coherence is that of `Monoidal.free`, proved once for every level whose
plumbing is its types.
-/

namespace DisCoLean.Spacial

open CategoryTheory

/-- `spacial.Diagram`: a monoidal diagram on the generators of the level. -/
abbrev Diagram (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal)

/-- Evaluate a term as a diagram: the functor that is the identity on boxes. -/
abbrev eval (S : Signature) [DecidableEq S.Ob] : ExtrinsicFunctor (Free S) (Diagram S) :=
  Monoidal.eval S.toMonoidal

/-- **Coherence for `discopy.spacial`**: evaluating a term as a diagram is an
equivalence of categories, from the free spacial category to diagrams up to
interchange and the axioms of `abc.SpacialCategory`. -/
theorem free (S : Signature) [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  Monoidal.free S.toMonoidal

/-- Both sides are monoidal categories of Mathlib. -/
example (S : Signature) : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
example (S : Signature) [DecidableEq S.Ob] : MonoidalCategory (Extrinsic.Cat (Diagram S)) :=
  inferInstance

/-- The free spacial category in the style of Mathlib: the free monoidal
category on the generators of the level, with formal objects, up to its
axioms in any context. -/
abbrev Formal (S : Signature) : Type := Monoidal.Formal S.toMonoidal

/-- **Coherence for `discopy.spacial`, against formal objects**: the free
spacial category in the style of Mathlib is equivalent to diagrams up to
interchange and the axioms of the level, by `Monoidal.Formal.coherence`,
proved once for every level whose plumbing is its types. -/
theorem coherence (S : Signature) [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  Monoidal.Formal.coherence S.toMonoidal

end DisCoLean.Spacial
