import DisCoLean.Symmetric.Signature
import DisCoLean.Balanced.Free

/-!
# The free symmetric category, as theory

`abc.SymmetricCategory` is `abc.BalancedCategory` where the braid is the swap,
its inverse the swap the other way and the twist the identity: its axiom
`swap_inverse` is then `braid_then_inverse`, and it has no other of its own
but those of its permutations, which `permutation` defines from the swaps.
-/

namespace DisCoLean.Symmetric

open Monoidal (Free Ty)

/-- The axioms of `abc.SymmetricCategory`: those of `abc.BalancedCategory` on
the swaps. -/
inductive Ax {S : Monoidal.Signature} [Balanced.Structure S] : Free S → Free S → Prop
  | balanced {t u : Free S} : Balanced.Ax t u → Ax t u

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {S : Monoidal.Signature} [Balanced.Structure S] {t u : Free S} (h : Ax t u) :
    ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | balanced h => exact h.typing

/-- The free symmetric category: the terms of `abc.MonoidalCategory` on the
boxes and the swaps, up to its axioms and those of `abc.SymmetricCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Symmetric
