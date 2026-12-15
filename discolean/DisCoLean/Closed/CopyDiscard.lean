import DisCoLean.Closed.Monoidal

/-!
# `discopy.closed.copydiscard`

Its free category extends those of `copydiscard`, `closed.symmetric`. It has
the bubble `Curry`, which `Monoidal.Free` has not, so the doctrine is admitted
as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Closed.CopyDiscard

/-- The doctrine of `closed.copydiscard`: admitted until `Monoidal.Free` has
the bubble `Curry`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Closed.Monoidal.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Closed.CopyDiscard
