import DisCoLean.Doctrine
import DisCoLean.Cat.Signature

/-!
# `discopy.linear.cat`

`linear.cat.Ob` adds to the objects of `cat` their bang `BangOb`, and
`linear.cat.Arrow` adds to its arrows `Dereliction`, `Digging` and the
bubble `Bang`. `Cat.Free` has no bubble, so the doctrine is admitted as a
whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Linear.Cat

/-- `linear.cat.Ob`: an object, or the bang of one. -/
inductive Ob (X : Type)
  | ob (x : X)
  /-- `linear.cat.BangOb(arg)`. -/
  | bang (arg : Ob X)

/-- The doctrine of `linear.cat`: admitted until `Cat.Free` has the bubble
`Bang`. -/
def module : Doctrine.Module (DisCoLean.Cat.Signature.Over Ob) Doctrine.Theory.category := sorry

end DisCoLean.Linear.Cat
