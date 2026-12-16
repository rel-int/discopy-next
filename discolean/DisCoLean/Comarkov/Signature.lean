import DisCoLean.Mergenoise.Signature

/-!
# Signatures of comarkov diagrams

`discopy.comarkov` has the generators of `discopy.mergenoise`: what it adds
is an axiom, that noise is natural.
-/

namespace DisCoLean.Comarkov

/-- The wires and the boxes that generate a free comarkov category: those of a
mergenoise one. -/
structure Signature extends Mergenoise.Signature

/-- The monoidal signature of the level: that of `mergenoise`. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature := S.toSignature.toMonoidal

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

/-- The swaps of `symmetric`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  inferInstanceAs (Balanced.Structure S.toSignature.toMonoidal)

/-- The merges of `mergenoise`. -/
instance (S : Signature) : Mergenoise.Structure S.toMonoidal :=
  inferInstanceAs (Mergenoise.Structure S.toSignature.toMonoidal)

end DisCoLean.Comarkov
