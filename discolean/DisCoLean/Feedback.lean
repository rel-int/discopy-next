import DisCoLean.Feedback.Balanced
import DisCoLean.Monoidal.Signature
import DisCoLean.Feedback.Biproduct
import DisCoLean.Feedback.Cat
import DisCoLean.Feedback.Category
import DisCoLean.Feedback.Closed.Balanced
import DisCoLean.Feedback.Closed.CopyDiscard
import DisCoLean.Feedback.Closed.Monoidal
import DisCoLean.Feedback.Closed.Symmetric
import DisCoLean.Feedback.Comarkov
import DisCoLean.Feedback.Compact
import DisCoLean.Feedback.CopyDiscard
import DisCoLean.Feedback.Free
import DisCoLean.Feedback.Full
import DisCoLean.Feedback.Functor
import DisCoLean.Feedback.Interaction
import DisCoLean.Feedback.Spacial
import DisCoLean.Feedback.Symmetric
import DisCoLean.Feedback.Term

/-!
# `discopy.feedback`

`feedback.Wire` is a wire with a time step, and `feedback.Diagram` adds to
the boxes of `monoidal` their delay and the bubble `Feedback`, which
`Monoidal.Free` has not, so the doctrine is admitted as a whole, see
`Doctrine.Module`. The files of `Feedback/` but those of its submodules are
the proofs of a model of feedback, `StrictFeedback`, not migrated yet.
-/

namespace DisCoLean.Feedback

/-- The doctrine of `feedback`: admitted until `Monoidal.Free` has the bubble
`Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback
