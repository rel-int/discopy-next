import DisCoLean.Monoidal.Signature
import DisCoLean.Doctrine

/-!
# `discopy.traced.monoidal`

The free traced category over `monoidal`. It has the bubble `Feedback`, which
`Monoidal.Free` has not, so the doctrine is admitted as a whole, see
`Doctrine.Module`.
-/

namespace DisCoLean.Traced.Monoidal

/-- The doctrine of `traced.monoidal`: admitted until `Monoidal.Free` has the bubble
`Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over id) Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.Monoidal
