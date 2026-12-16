import DisCoLean.Traced.Monoidal
import DisCoLean.Traced.Balanced
import DisCoLean.Traced.Biproduct
import DisCoLean.Traced.Cat
import DisCoLean.Traced.Closed.Balanced
import DisCoLean.Traced.Closed.CopyDiscard
import DisCoLean.Traced.Closed.Monoidal
import DisCoLean.Traced.Closed.Symmetric
import DisCoLean.Traced.Comarkov
import DisCoLean.Traced.CopyDiscard
import DisCoLean.Traced.Spacial
import DisCoLean.Traced.Symmetric

/-!
# `discopy.traced`

Its free category extends that of `feedback`, where the delay is the
identity and the feedback a trace. It has the bubble `Feedback`, which
`Monoidal.Free` has not, so the doctrine is admitted as a whole, see
`Doctrine.Module`.
-/

