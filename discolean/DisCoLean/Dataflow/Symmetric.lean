import DisCoLean.Feedback.Cat
import DisCoLean.Monoidal.Signature

/-!
# `discopy.dataflow.symmetric`

`dataflow.Wire` adds to the wires of `feedback` the head and the tail of a
wire, and `dataflow.Diagram` adds to the boxes of `feedback.symmetric`
`Head`, `Tail` and `FollowedBy`. `Monoidal.Free` has no feedback, so the
doctrine is admitted as a whole, see `Doctrine.Module`.
-/

namespace DisCoLean.Dataflow.Symmetric

/-- `dataflow.Wire`: a wire of `feedback`, or the head or the tail of an
object, with a time step. -/
inductive Wire (Ob : Type)
  | ob (x : Feedback.Wire Ob)
  /-- `dataflow.HeadOb(arg, time_step)`. -/
  | head (arg : Ob) (time_step : ℕ)
  /-- `dataflow.TailOb(arg, time_step)`. -/
  | tail (arg : Ob) (time_step : ℕ)

/-- The doctrine of `dataflow.symmetric`: admitted until `Monoidal.Free` has
the feedback of `feedback`. -/
def module : Doctrine.Module (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal := sorry

end DisCoLean.Dataflow.Symmetric
