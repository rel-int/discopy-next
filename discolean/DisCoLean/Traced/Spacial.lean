import DisCoLean.Monoidal.Signature
import DisCoLean.Doctrine

/-!
# `discopy.traced.spacial`

Its free category extends those of `feedback.spacial`, `traced`. It has the
bubble `Feedback`, here a trace, which `Monoidal.Free` has not, so the doctrine
is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Traced.Spacial

/-- The doctrine of `traced.spacial`: admitted until `Monoidal.Free` has the
bubble `Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over id) Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.Spacial
