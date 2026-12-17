import DisCoLean.Closed.Monoidal

/-!
# `discopy.traced.closed.copydiscard`

Its free category extends those of `feedback.closed.copydiscard`,
`traced.copydiscard`, `traced.closed.symmetric`. It has the bubbles `Curry` and
`Feedback`, here a trace, which `Monoidal.Free` has not, so the doctrine is
admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Traced.Closed.CopyDiscard

/-- The doctrine of `traced.closed.copydiscard`: admitted until `Monoidal.Free`
has the bubbles `Curry` and `Feedback`, here a trace. -/
def module : Doctrine.Module (Monoidal.Signature.Over Closed.Monoidal.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Traced.Closed.CopyDiscard
