import DisCoLean.Ribbon

/-!
# The free ribbon category and its diagrams

`Ribbon.Free` is the free ribbon category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.RibbonCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Ribbon
open _root_.DisCoLean.Ribbon CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Ribbon.Signature)

/-- The axiom `yanking`: the twist of a wire is the trace of its braid with
itself, on either side.
Rules out: a twist unrelated to the braid, as in a balanced category with
duals that is not tortile. -/
theorem yanking (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal) (trace_braid_left x).val
        (Balanced.Structure.twist x).val ∧
      Monoidal.Free.Rel (S := S.toMonoidal) (trace_braid x).val
        (Balanced.Structure.twist x).val :=
  ⟨.ax (Ax.yanking_left x), .ax (Ax.yanking_right x)⟩

end DisCoLean.Statements.Ribbon
