import DisCoLean.Dataflow.Symmetric

/-!
# `discopy.dataflow.copydiscard`

Its free category extends those of `feedback.copydiscard`,
`dataflow.symmetric`. It has the bubble `Feedback`, which `Monoidal.Free` has
not, so the doctrine is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Dataflow.CopyDiscard

/-- The doctrine of `dataflow.copydiscard`: admitted until `Monoidal.Free` has
the bubble `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Dataflow.Symmetric.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Dataflow.CopyDiscard
