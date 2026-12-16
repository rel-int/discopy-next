import DisCoLean.Closed.Monoidal
import DisCoLean.Feedback.Cat

/-!
# `discopy.feedback.closed.monoidal`

Its free category extends those of `closed.monoidal`, `feedback`. It has the
bubbles `Curry` and `Feedback`, which `Monoidal.Free` has not, so the doctrine
is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Feedback.Closed.Monoidal

/-- The doctrine of `feedback.closed.monoidal`: admitted until `Monoidal.Free`
has the bubbles `Curry` and `Feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over (Closed.Monoidal.Wire ∘ Feedback.Wire))
    Doctrine.Theory.monoidal := sorry

end DisCoLean.Feedback.Closed.Monoidal
