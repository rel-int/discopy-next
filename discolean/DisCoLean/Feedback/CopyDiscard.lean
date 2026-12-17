import DisCoLean.Feedback.Cat
import DisCoLean.Monoidal.Signature

/-!
# `discopy.feedback.copydiscard`

Its free category extends those of `copydiscard`, `feedback.symmetric`. It has
the bubble `Feedback`, which `Monoidal.Free` has not, so the doctrine is
admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.CopyDiscard

/-- The doctrine of `feedback.copydiscard`: admitted until `Monoidal.Free` has
the bubble `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Feedback.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.CopyDiscard
