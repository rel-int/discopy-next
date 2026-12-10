import DisCoLean.Balanced.Signature
import DisCoLean.Braided.Free

/-!
# The free balanced category, as theory

`abc.BalancedCategory` adds to `abc.BraidedCategory` the twist of a wire, its
inverse and their axioms. The twist of a type is defined from that of a wire
by the axioms `balanced_twist` and `twist_unit`, which hold by construction.
-/

namespace DisCoLean.Balanced

open Monoidal (Free Ty)
open FreeMonoid (of ofList)

variable {S : Monoidal.Signature} [Structure S]

/-- `Diagram.twist` of a type, by the axioms `twist_unit` and
`balanced_twist`. -/
def twist : List S.Ob → Free S
  | [] => .id 1
  | x :: X => .comp (Braided.braid_left x X)
      (.comp (.tensor (twist X) (Structure.twist x)) (Braided.braid X (of x)))

/-- The twist of a type is an endomorphism, by induction on the type. -/
theorem typing_twist : ∀ X : List S.Ob, (twist X).Typing (ofList X) (ofList X)
  | [] => .id 1
  | x :: X => .comp (Braided.typing_braid_left x X)
      (.comp (.tensor (typing_twist X) (Structure.typing_twist x)) (Braided.typing_braid X (of x)))

/-- A constructor for each axiom of `abc.BalancedCategory`, and one for those
it inherits. A twist has an inverse, its dagger. -/
inductive Ax : Free S → Free S → Prop
  | braided {t u : Free S} : Braided.Ax t u → Ax t u
  /-- The twist then its dagger. -/
  | twist_then_inverse (x : S.Ob) :
      Ax (.comp (Structure.twist x) (Structure.twist_inverse x)) (.id (of x))
  /-- The dagger of the twist then the twist. -/
  | inverse_then_twist (x : S.Ob) :
      Ax (.comp (Structure.twist_inverse x) (Structure.twist x)) (.id (of x))
  /-- The axiom `twist_naturality`. -/
  | twist_naturality {f : Free S} {A B : Ty S} : f.Typing A B →
      Ax (.comp f (twist (FreeMonoid.toList B))) (.comp (twist (FreeMonoid.toList A)) f)

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {t u : Free S} (h : Ax t u) : ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | braided h => exact h.typing
  | twist_then_inverse x =>
    exact ⟨_, _, .comp (Structure.typing_twist x) (Structure.typing_twist_inverse x), .id _⟩
  | inverse_then_twist x =>
    exact ⟨_, _, .comp (Structure.typing_twist_inverse x) (Structure.typing_twist x), .id _⟩
  | @twist_naturality f A B hf =>
    exact ⟨A, B, .comp hf (typing_twist (FreeMonoid.toList B)),
      .comp (typing_twist (FreeMonoid.toList A)) hf⟩

/-- The free balanced category: the terms of `abc.MonoidalCategory` on the
boxes, the braids and the twists, up to its axioms and those of
`abc.BalancedCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Balanced
