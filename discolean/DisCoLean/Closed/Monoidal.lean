import DisCoLean.Doctrine
import DisCoLean.Monoidal.Signature

/-!
# `discopy.closed.monoidal`

`closed.Ty` adds to the wires of `monoidal` their exponentials `Over` and
`Under`, and `closed.Diagram` adds to its boxes `Eval` and the bubble
`Curry`. `Monoidal.Free` has no bubble, so the doctrine is admitted as a
whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Closed.Monoidal

/-- `closed.Wire`: an object, or an exponential of two types. -/
inductive Wire (Ob : Type)
  | ob (x : Ob)
  /-- `closed.Over(base, exponent)`, i.e. `base << exponent`. -/
  | over (base exponent : List (Wire Ob))
  /-- `closed.Under(base, exponent)`, i.e. `exponent >> base`. -/
  | under (base exponent : List (Wire Ob))

/-- The doctrine of `closed.monoidal`: admitted until `Monoidal.Free` has the
bubble `Curry`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal := sorry

end DisCoLean.Closed.Monoidal
