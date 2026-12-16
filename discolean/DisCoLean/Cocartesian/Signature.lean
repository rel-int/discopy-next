import DisCoLean.Comarkov.Signature

/-!
# Signatures of cocartesian diagrams

`discopy.cocartesian` has the generators of `discopy.comarkov`: what it adds
is an axiom, that merging is natural.
-/

namespace DisCoLean.Cocartesian

/-- The wires and the boxes that generate a free cocartesian category: those of a
comarkov one. -/
structure Signature extends toComarkov : Comarkov.Signature

/-- The monoidal signature of the level: that of `comarkov`. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature := S.toComarkov.toMonoidal

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  inferInstanceAs (Balanced.Structure S.toComarkov.toMonoidal)

/-- The merges of `mergenoise`. -/
instance (S : Signature) : Mergenoise.Structure S.toMonoidal :=
  inferInstanceAs (Mergenoise.Structure S.toComarkov.toMonoidal)

end DisCoLean.Cocartesian
