import DisCoLean.Monoidal.Signature
import DisCoLean.Doctrine

/-!
# `discopy.traced.biproduct`

Its free category extends those of `feedback.biproduct`, `traced.copydiscard`,
`traced.comarkov`. It has the bubble `Feedback`, here a trace, which
`Monoidal.Free` has not, so the doctrine is admitted as a whole,
see `Doctrine.Module`.
-/

namespace DisCoLean.Traced.Biproduct

/-- The doctrine of `traced.biproduct`: admitted until `Monoidal.Free` has the
bubble `Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over id) Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.Biproduct
