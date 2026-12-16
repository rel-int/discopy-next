import DisCoLean.Monoidal.Free

/-!
# Signatures of spacial diagrams

`discopy.spacial` adds no generator to `discopy.monoidal`: its diagrams are
monoidal diagrams, compared up to one more axiom.
-/

namespace DisCoLean.Spacial

/-- The wires and the boxes that generate a free spacial category. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid Ob
  cod : Box → FreeMonoid Ob

/-- The monoidal signature of the level: `spacial` adds no generator. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box
  dom := S.dom
  cod := S.cod

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob := h

end DisCoLean.Spacial
