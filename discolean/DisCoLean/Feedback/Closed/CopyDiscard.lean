import DisCoLean.Closed.Monoidal
import DisCoLean.Feedback.Cat

/-!
# `discopy.feedback.closed.copydiscard`

Its free category extends those of `closed.copydiscard`,
`feedback.copydiscard`, `feedback.closed.symmetric`. It has the bubbles `Curry`
and `Feedback`, which `Monoidal.Free` has not, so the doctrine is admitted as a
whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Closed.CopyDiscard

/-- The doctrine of `feedback.closed.copydiscard`: admitted until
`Monoidal.Free` has the bubbles `Curry` and `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over (Closed.Monoidal.Wire ∘ Feedback.Wire))
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Closed.CopyDiscard
