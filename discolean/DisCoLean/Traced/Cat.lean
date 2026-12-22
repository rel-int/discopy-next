import DisCoLean.Feedback.Cat

/-!
# `discopy.traced.cat`

Its free category extends that of `feedback.cat`, where the delay is the
identity: `feedback.cat` is admitted as a whole, and so is its doctrine, see
`Doctrine.Module`.
-/

namespace DisCoLean.Traced.Cat

/-- The doctrine of `traced.cat`: admitted with that of `feedback.cat`. -/
def module : Doctrine.Module (DisCoLean.Cat.Signature.Over id) Doctrine.Theory.category := sorry

end DisCoLean.Traced.Cat
