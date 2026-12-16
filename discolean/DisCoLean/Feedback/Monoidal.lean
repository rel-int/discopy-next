import DisCoLean.Feedback.Cat
import DisCoLean.Monoidal.Signature
import DisCoLean.Doctrine

/-!
# `discopy.feedback.monoidal`

The free feedback category over `monoidal`. It has the bubble `Feedback`, which
`Monoidal.Free` has not, so the doctrine is admitted as a whole, see
`Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Monoidal

/-- The doctrine of `feedback.monoidal`: admitted until `Monoidal.Free` has the bubble
`Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Feedback.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Monoidal
