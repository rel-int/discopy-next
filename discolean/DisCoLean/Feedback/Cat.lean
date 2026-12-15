import DisCoLean.Doctrine
import DisCoLean.Cat.Signature

/-!
# `discopy.feedback.cat`

`feedback.cat.Ob` is an object with a time step, the number of times it has
been delayed, and `feedback.cat.Arrow` adds to the arrows of `cat` their
delay and the boxes `Wait`. `Cat.Free` has no delay, so the doctrine is
admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Cat

/-- `feedback.cat.Ob(name, time_step)`. -/
abbrev Ob (X : Type) := X × ℕ

/-- The doctrine of `feedback.cat`: admitted until `Cat.Free` has the delay of
an arrow. -/
def module : Doctrine.Module (DisCoLean.Cat.Signature.Over Ob) Doctrine.Theory.category := sorry

end DisCoLean.Feedback.Cat

namespace DisCoLean.Feedback

/-- `feedback.Wire(name, time_step)`: a wire of `feedback` is an object of
`feedback.cat`. -/
abbrev Wire := Cat.Ob

end DisCoLean.Feedback
