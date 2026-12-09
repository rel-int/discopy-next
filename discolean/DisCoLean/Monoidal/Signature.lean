import Mathlib.Algebra.FreeMonoid.Basic

/-!
# The generators of a free monoidal category

`monoidal.Ty` is the free monoid on the wires, with `@` as product and `Ty()`
as unit, and a `monoidal.Box(name, dom, cod)` goes from a type to a type.
-/

namespace DisCoLean.Monoidal

/-- The wires and the boxes that generate a free monoidal category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- `monoidal.Ty`: a list of wires. -/
abbrev Ty (S : Signature) := FreeMonoid S.Ob

instance {S : Signature} [DecidableEq S.Ob] : DecidableEq (Ty S) :=
  inferInstanceAs (DecidableEq (List S.Ob))

end DisCoLean.Monoidal
