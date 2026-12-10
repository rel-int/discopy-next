import DisCoLean.Ribbon.Free
import DisCoLean.Monoidal.Coherence

/-!
# Coherence: ribbon diagrams are the free ribbon category

Cups, caps, braids and twists are boxes of the diagrams of this file, and the
axioms of `abc.RibbonCategory` are steps between them: coherence is that of
`Monoidal.free`, proved once for every level whose plumbing is its types.
Python stores the cups, the caps and the braids of a layer as plumbing,
`ribbon.Tangle` and `ribbon.BraidWord`. That plumbing is not written here
yet: these are the diagrams whose cups, caps, braids and twists are boxes.
-/

namespace DisCoLean.Ribbon

open CategoryTheory

/-- Evaluate a term as a monoidal diagram on the generators of the level: the
functor that is the identity on boxes. -/
abbrev eval (S : Signature) [DecidableEq S.Ob] :
    ExtrinsicFunctor (Free S) (Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal)) :=
  Monoidal.eval S.toMonoidal

/-- **Coherence for `discopy.ribbon`**: evaluating a term as a diagram is an
equivalence of categories, from the free ribbon category to diagrams up to
interchange and the axioms of `abc.RibbonCategory`. -/
theorem free (S : Signature) [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  Monoidal.free S.toMonoidal

/-- Both sides are monoidal categories of Mathlib. -/
example (S : Signature) : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
example (S : Signature) [DecidableEq S.Ob] : MonoidalCategory
    (Extrinsic.Cat (Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal))) := inferInstance

end DisCoLean.Ribbon
