import DisCoLean.Monoidal.Signature
import DisCoLean.Doctrine

/-!
# `discopy.traced.symmetric`

Its free category extends those of `feedback.symmetric`, `traced.balanced`. It
has the bubble `Feedback`, here a trace, which `Monoidal.Free` has not, so the
doctrine is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Traced.Symmetric

/-- The doctrine of `traced.symmetric`: admitted until `Monoidal.Free` has the
bubble `Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over id) Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.Symmetric
