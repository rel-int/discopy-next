import DisCoLean.Feedback.Cat
import DisCoLean.Monoidal.Signature

/-!
# `discopy.feedback.comarkov`

Its free category extends those of `comarkov`, `feedback.symmetric`. It has the
bubble `Feedback`, which `Monoidal.Free` has not, so the doctrine is admitted
as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Comarkov

/-- The doctrine of `feedback.comarkov`: admitted until `Monoidal.Free` has the
bubble `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Feedback.Wire)
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Comarkov
