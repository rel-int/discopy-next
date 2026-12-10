import DisCoLean.Compact.Free
import DisCoLean.Monoidal.Formal

/-!
# Coherence: compact diagrams are the free compact category

Cups, caps and swaps are boxes of the diagrams of this file, and the axioms
of `abc.CompactCategory` are steps between them: coherence is that of
`Monoidal.free`, proved once for every level whose plumbing is its types.
Python stores the cups, the caps and the swaps of a layer as plumbing,
`compact.Brauer` and `compact.Permutation`. That plumbing is not written here
yet: these are the diagrams whose cups, caps and swaps are boxes.
-/

namespace DisCoLean.Compact

open CategoryTheory

/-- Evaluate a term as a monoidal diagram on the generators of the level: the
functor that is the identity on boxes. -/
abbrev eval (S : Signature) [DecidableEq S.Ob] :
    ExtrinsicFunctor (Free S) (Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal)) :=
  Monoidal.eval S.toMonoidal

/-- **Coherence for `discopy.compact`**: evaluating a term as a diagram is an
equivalence of categories, from the free compact category to diagrams up to
interchange and the axioms of `abc.CompactCategory`. -/
theorem free (S : Signature) [DecidableEq S.Ob] : (eval S).toFunctor.IsEquivalence :=
  Monoidal.free S.toMonoidal

/-- Both sides are monoidal categories of Mathlib. -/
example (S : Signature) : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
example (S : Signature) [DecidableEq S.Ob] : MonoidalCategory
    (Extrinsic.Cat (Monoidal.Diagram S.toMonoidal (Monoidal.Ty S.toMonoidal))) := inferInstance

/-- The free compact category in the style of Mathlib: the free monoidal
category on the generators of the level, with formal objects, up to its
axioms in any context. -/
abbrev Formal (S : Signature) : Type := Monoidal.Formal S.toMonoidal

/-- **Coherence for `discopy.compact`, against formal objects**: the free
compact category in the style of Mathlib is equivalent to diagrams up to
interchange and the axioms of the level, by `Monoidal.Formal.coherence`,
proved once for every level whose plumbing is its types. -/
theorem coherence (S : Signature) [DecidableEq S.Ob] :
    (Monoidal.Formal.eval S.toMonoidal).IsEquivalence :=
  Monoidal.Formal.coherence S.toMonoidal

end DisCoLean.Compact
