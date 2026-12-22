import DisCoLean.Compact

/-!
# The free compact category and its diagrams

`Compact.Free` is the free compact category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.CompactCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Compact
open _root_.DisCoLean.Compact CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Compact.Signature)

/-- The axiom `reidemeister_1_cap`: a cap then a swap is the cap of the
adjoint.
Rules out: a compact category whose caps do not commute with its swaps. -/
theorem reidemeister_1_cap (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (Rigid.Structure.cap x).val (.box (.inr (.inr (.Swap x (Rigid.Structure.r x))))))
      (Rigid.Structure.cap (Rigid.Structure.r x)).val :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.reidemeister_1_cap x)
  h

/-- The twist of a compact category is the identity, so that `yanking` says
the trace of a swap is the identity.
Rules out: a compact category with a twist of its own. -/
theorem yanking (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal) (Ribbon.trace_braid x).val (.id (of x)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.ribbon (.yanking_right x))
  h

end DisCoLean.Statements.Compact
