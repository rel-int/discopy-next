import DisCoLean.CopyDiscard.Signature

/-!
# Signatures of Markov diagrams

`discopy.markov` has the generators of `discopy.copydiscard`: what it adds
is an axiom, that discarding is natural.
-/

namespace DisCoLean.Markov

/-- The wires and the boxes that generate a free Markov category: those of a
copy-discard one. -/
structure Signature extends CopyDiscard.Signature

/-- The monoidal signature of the level: that of `copydiscard`. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature := S.toSignature.toMonoidal

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  inferInstanceAs (Balanced.Structure S.toSignature.toMonoidal)

/-- The copies of `copydiscard`. -/
instance (S : Signature) : CopyDiscard.Structure S.toMonoidal :=
  inferInstanceAs (CopyDiscard.Structure S.toSignature.toMonoidal)

end DisCoLean.Markov
