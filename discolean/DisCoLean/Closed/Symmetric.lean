import DisCoLean.Closed.Monoidal

/-!
# `discopy.closed.symmetric`

Its free category extends those of `closed.monoidal`, `symmetric`. It has the
bubble `Curry`, which `Monoidal.Free` has not, so the doctrine is admitted as a
whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Closed.Symmetric

/-- The doctrine of `closed.symmetric`: admitted until `Monoidal.Free` has the
bubble `Curry`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Closed.Monoidal.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Closed.Symmetric
