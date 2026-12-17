import DisCoLean.Feedback.Cat
import DisCoLean.Monoidal.Signature

/-!
# `discopy.feedback.symmetric`

Its free category extends those of `symmetric`, `feedback.balanced`. It has the
bubble `Feedback`, which `Monoidal.Free` has not, so the doctrine is admitted
as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Symmetric

/-- The doctrine of `feedback.symmetric`: admitted until `Monoidal.Free` has
the bubble `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Feedback.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Symmetric
