import DisCoLean.Closed.Monoidal

/-!
# `discopy.traced.closed.symmetric`

Its free category extends those of `feedback.closed.symmetric`,
`traced.closed.balanced`, `traced.symmetric`. It has the bubbles `Curry` and
`Feedback`, here a trace, which `Monoidal.Free` has not, so the doctrine is
admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Traced.Closed.Symmetric

/-- The doctrine of `traced.closed.symmetric`: admitted until `Monoidal.Free`
has the bubbles `Curry` and `Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over Closed.Monoidal.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.Closed.Symmetric
