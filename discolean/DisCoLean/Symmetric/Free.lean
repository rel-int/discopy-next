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
inductive Ax {S : Monoidal.Signature} [Balanced.Structure S] :
    ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | balanced {A B : Ty S} {t u : Free.Hom S A B} : Balanced.Ax t u → Ax t u

/-- The free symmetric category: the terms of `abc.MonoidalCategory` on the
boxes and the swaps, up to its axioms and those of `abc.SymmetricCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Symmetric
