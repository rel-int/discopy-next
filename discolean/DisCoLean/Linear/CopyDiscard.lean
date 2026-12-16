import DisCoLean.Linear.Monoidal

/-!
# `discopy.linear.copydiscard`

Its free category extends those of `copydiscard`, `linear.symmetric`. It has
the bubble `Bang`, which `Monoidal.Free` has not, so the doctrine is admitted
as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Linear.CopyDiscard

/-- The doctrine of `linear.copydiscard`: admitted until `Monoidal.Free` has
the bubble `Bang`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Linear.Monoidal.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Linear.CopyDiscard
