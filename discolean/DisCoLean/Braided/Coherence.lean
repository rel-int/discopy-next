import DisCoLean.Braided.Free
import DisCoLean.Monoidal.Coherence

/-!
# Coherence: braided diagrams are the free braided category

A braid is a box of the diagrams of this file, and the axioms of
`abc.BraidedCategory` are steps between them: coherence is that of
`Monoidal.free`, proved once for every level whose plumbing is its types.
Python stores a braid as plumbing, `braided.BraidWord`, in its Garside normal
form, which absorbs the axioms of the braid group. That plumbing is not
written here yet: these are the diagrams whose braids are boxes.
-/

namespace DisCoLean.Braided

open CategoryTheory

/-- Evaluate a term as a monoidal diagram on the generators of the level: the
functor that is the identity on boxes. -/
abbrev eval (S : Signature) [DecidableEq S.Ob] :
    ExtrinsicFunctor (Free S) (Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal)) :=
  Monoidal.eval S.toMonoidal

/-- **Coherence for `discopy.braided`**: evaluating a term as a diagram is an
equivalence of categories, from the free braided category to diagrams up to
interchange and the axioms of `abc.BraidedCategory`. -/
theorem free (S : Signature) [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  Monoidal.free S.toMonoidal

/-- Both sides are monoidal categories of Mathlib. -/
example (S : Signature) : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
example (S : Signature) [DecidableEq S.Ob] : MonoidalCategory
    (Extrinsic.Cat (Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal))) := inferInstance

end DisCoLean.Braided
