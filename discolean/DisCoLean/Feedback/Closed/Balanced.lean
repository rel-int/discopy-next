import DisCoLean.Closed.Monoidal
import DisCoLean.Feedback.Cat

/-!
# `discopy.feedback.closed.balanced`

Its free category extends those of `feedback.closed.monoidal`,
`feedback.balanced`. It has the bubbles `Curry` and `Feedback`, which
`Monoidal.Free` has not, so the doctrine is admitted as a whole,
see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Closed.Balanced

/-- The doctrine of `feedback.closed.balanced`: admitted until `Monoidal.Free`
has the bubbles `Curry` and `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over (Closed.Monoidal.Wire ∘ Feedback.Wire))
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Closed.Balanced
