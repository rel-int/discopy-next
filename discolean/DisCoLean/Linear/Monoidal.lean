import DisCoLean.Linear.Cat
import DisCoLean.Monoidal.Signature

/-!
# `discopy.linear.monoidal`

`linear.Ty` adds to the wires of `monoidal` the bang of a type, `BangOb`,
and `linear.Diagram` adds to its boxes `Dereliction`, `Digging`,
`Contraction`, `Weakening`, `Exchange`, `Laxator` and the bubble `Bang`.
`Monoidal.Free` has no bubble, so the doctrine is admitted as a whole, see
`Doctrine.Module`.
-/

namespace DisCoLean.Linear.Monoidal

/-- `linear.Wire`: an object, or the bang of a type. -/
inductive Wire (Ob : Type)
  | ob (x : Ob)
  /-- `linear.BangOb(arg)`. -/
  | bang (arg : List (Wire Ob))

/-- The doctrine of `linear.monoidal`: admitted until `Monoidal.Free` has the
bubble `Bang`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal := sorry

end DisCoLean.Linear.Monoidal
