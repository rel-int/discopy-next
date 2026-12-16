import DisCoLean.Feedback.Cat
import DisCoLean.Monoidal.Signature

/-!
# `discopy.feedback.biproduct`

Its free category extends those of `biproduct`, `feedback.copydiscard`,
`feedback.comarkov`. It has the bubble `Feedback`, which `Monoidal.Free` has
not, so the doctrine is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Biproduct

/-- The doctrine of `feedback.biproduct`: admitted until `Monoidal.Free` has
the bubble `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Feedback.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Biproduct
