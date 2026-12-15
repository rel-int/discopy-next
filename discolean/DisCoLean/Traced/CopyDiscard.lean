import DisCoLean.Monoidal.Signature
import DisCoLean.Doctrine

/-!
# `discopy.traced.copydiscard`

Its free category extends those of `feedback.copydiscard`, `traced.symmetric`.
It has the bubble `Feedback`, here a trace, which `Monoidal.Free` has not, so
the doctrine is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Traced.CopyDiscard

/-- The doctrine of `traced.copydiscard`: admitted until `Monoidal.Free` has
the bubble `Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over id) Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.CopyDiscard
