import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Checker

/-!
# The generators of a free category

`cat.Ob` and `cat.Box(name, dom, cod)`: a signature is objects and boxes, each
box with its domain and its codomain.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

/-- The objects and the boxes that generate a free category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → Ob
  cod : Box → Ob

/-- The generators of a level whose objects are built from others by `W`,
e.g. the delayed objects of `feedback.cat.Ob`, for a level admitted as a
whole, see `Doctrine.Module`. -/
structure Signature.Over (W : Type → Type) where
  Ob : Type
  Box : Type
  dom : Box → W Ob
  cod : Box → W Ob

variable {S : Signature}

/-- A box goes from its domain to its codomain. -/
instance : ExtrinsicQuiver S.Ob S.Box := ⟨fun b X Y => S.dom b = X ∧ S.cod b = Y⟩

/-- A box always checks. -/
instance : Checker S.Box where
  dom := S.dom
  cod := S.cod
  check _ := true
  typing_iff := ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

end DisCoLean.Cat
