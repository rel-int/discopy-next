import DisCoLean.Symmetric

/-!
# The free symmetric category and its diagrams

`Symmetric.Free` is the free symmetric category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.SymmetricCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Symmetric
open _root_.DisCoLean.Symmetric CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Symmetric.Signature)

/-- The axiom `swap_inverse`, on wires: a swap then the swap back is the
identity.
Rules out: a symmetric category whose swap is only a braid. -/
theorem swap_inverse (x y : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (.box (.inr (.Swap x y))) (.box (.inr (.Swap y x)))) (.id (of x * of y)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal)
    (Ax.balanced (.braided (.braid_then_inverse x y)))
  h

end DisCoLean.Statements.Symmetric
