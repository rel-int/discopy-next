import DisCoLean.Doctrine.Coherent

/-!
# The free category of Mathlib

The free category of a module in the style of Mathlib, e.g. `Paths` for
`cat` and the free monoidal category on generators up to the axioms of the
level from `monoidal` on: its objects are formal, its morphisms a quotient.
It is equivalent to the diagrams up to the relation, which is how the
diagrams of Python meet the categories of Mathlib.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **The free category of Mathlib** of a module, and the functor to its
diagrams that sends a box to itself, an equivalence of categories. -/
class Formal (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T]
    [Diagrams σ T] where
  /-- The free category of the module in the style of Mathlib. -/
  Free (S : σ) : Type
  /-- It is a category of Mathlib. -/
  category (S : σ) : Category.{0} (Free S)
  /-- The functor that sends a box to itself. -/
  eval (S : σ) [Signature.Hashable S] :
    @CategoryTheory.Functor (Free S) (category S) (Cat (Diagrams.Diagram S)) _
  /-- **Coherence, against Mathlib**: it is an equivalence of categories. -/
  isEquivalence (S : σ) [Signature.Hashable S] :
    @CategoryTheory.Functor.IsEquivalence _ (category S) _ _ (eval S)

end DisCoLean.Doctrine
