import DisCoLean.Markov.Signature

/-!
# Signatures of cartesian diagrams

`discopy.cartesian` has the generators of `discopy.markov`: what it adds
is an axiom, that copying is natural.
-/

namespace DisCoLean.Cartesian

/-- The wires and the boxes that generate a free cartesian category: those of a
Markov one. -/
structure Signature extends toMarkov : Markov.Signature

/-- The monoidal signature of the level: that of `markov`. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature := S.toMarkov.toMonoidal

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  inferInstanceAs (Balanced.Structure S.toMarkov.toMonoidal)

/-- The copies of `copydiscard`. -/
instance (S : Signature) : CopyDiscard.Structure S.toMonoidal :=
  inferInstanceAs (CopyDiscard.Structure S.toMarkov.toMonoidal)

end DisCoLean.Cartesian
