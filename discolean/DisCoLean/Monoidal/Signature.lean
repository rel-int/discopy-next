import Mathlib.Algebra.FreeMonoid.Basic

/-!
# The generators of a free monoidal category

`monoidal.Ty` is the free monoid on the wires, with `@` as product and `Ty()`
as unit, and a `monoidal.Box(name, dom, cod)` goes from a type to a type.

A bubble, a `monoidal.Box` with `args`, is a box of second order: it takes an
arrow from `argDom` to `argCod`, its arg, to one from `bubbleDom` to
`bubbleCod`, e.g. the currying of `closed.Curry`, the trace of
`traced.Trace`, the feedback of `feedback.Feedback` or the bang of
`linear.Bang`, each a unary `@rule` of `discopy.abc`. A signature has none
unless it says so.
-/

namespace DisCoLean.Monoidal

/-- The wires, the boxes and the bubbles that generate a free monoidal
category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob
  /-- The bubbles, none by default. -/
  Bubble : Type := Empty
  /-- The domain of the arg of a bubble. -/
  argDom : Bubble → FreeMonoid Ob := fun _ => 1
  /-- The codomain of the arg of a bubble. -/
  argCod : Bubble → FreeMonoid Ob := fun _ => 1
  /-- The domain of a bubble. -/
  bubbleDom : Bubble → FreeMonoid Ob := fun _ => 1
  /-- The codomain of a bubble. -/
  bubbleCod : Bubble → FreeMonoid Ob := fun _ => 1

/-- The generators of a level whose wires are built from objects by `W`,
e.g. the closed types of `closed.Ty`, for a level admitted as a whole, see
`Doctrine.Module`. -/
structure Signature.Over (W : Type → Type) where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid (W Ob)
  cod : Box → FreeMonoid (W Ob)

/-- `monoidal.Ty`: a list of wires. -/
abbrev Ty (S : Signature) := FreeMonoid S.Ob

instance {S : Signature} [DecidableEq S.Ob] : DecidableEq (Ty S) :=
  inferInstanceAs (DecidableEq (List S.Ob))

end DisCoLean.Monoidal
