import DisCoLean.Rigid.Free
import DisCoLean.Monoidal.Formal

/-!
# Coherence: rigid diagrams are the free rigid category

A cup and a cap are boxes of the diagrams of `discopy.rigid`, and its plumbing
is its types: coherence is that of `Monoidal.free`, proved once for every
level whose plumbing is its types, the snake equations being steps of the
diagrams.
-/

namespace DisCoLean.Rigid

open CategoryTheory

/-- `rigid.Diagram`: a monoidal diagram on the generators of the level. -/
abbrev Diagram (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal)

/-- Evaluate a term as a diagram: the functor that is the identity on boxes. -/
abbrev eval (S : Signature) [DecidableEq S.Ob] : ExtrinsicFunctor (Free S) (Diagram S) :=
  Monoidal.eval S.toMonoidal

/-- **Coherence for `discopy.rigid`**: evaluating a term as a diagram is an
equivalence of categories, from the free rigid category to diagrams up to
interchange and the axioms of `abc.RigidCategory`. -/
theorem free (S : Signature) [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  Monoidal.free S.toMonoidal

/-- Both sides are monoidal categories of Mathlib. -/
example (S : Signature) : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
example (S : Signature) [DecidableEq S.Ob] : MonoidalCategory (Extrinsic.Cat (Diagram S)) :=
  inferInstance

/-- The free rigid category in the style of Mathlib: the free monoidal
category on the generators of the level, with formal objects, up to its
axioms in any context. -/
abbrev Formal (S : Signature) : Type := Monoidal.Formal S.toMonoidal

/-- **Coherence for `discopy.rigid`, against formal objects**: the free
rigid category in the style of Mathlib is equivalent to diagrams up to
interchange and the axioms of the level, by `Monoidal.Formal.coherence`,
proved once for every level whose plumbing is its types. -/
theorem coherence (S : Signature) [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  Monoidal.Formal.coherence S.toMonoidal

end DisCoLean.Rigid
