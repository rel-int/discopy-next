import DisCoLean.Balanced

/-!
# The free balanced category and its diagrams

`Balanced.Free` is the free balanced category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.BalancedCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Balanced
open _root_.DisCoLean.Balanced CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Balanced.Signature)

/-- The axiom `twist_naturality`.
Rules out: a twist of types that is not natural. -/
theorem twist_naturality {A B : Ty S.toMonoidal} (f : Monoidal.Free.Hom S.toMonoidal A B) :
    Monoidal.Free.Rel (f.comp (twist (FreeMonoid.toList B))).val
      ((twist (FreeMonoid.toList A)).comp f).val :=
  .ax (Ax.twist_naturality f)

/-- The axiom `balanced_twist` holds by construction: the twist of a wire and
a type is their braid, their twists and their braid back.
Rules out: a twist of types that forgets the braids. -/
theorem balanced_twist (x : S.toMonoidal.Ob) (X : List S.toMonoidal.Ob) :
    twist (S := S.toMonoidal) (x :: X) = (Braided.braid_left x X).comp
      (((twist X).tensor (Balanced.Structure.twist x)).comp (Braided.braid X (of x))) :=
  rfl

end DisCoLean.Statements.Balanced
