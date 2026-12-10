import DisCoLean.Compact.Signature
import DisCoLean.Ribbon.Free

/-!
# The free compact category, as theory

`abc.CompactCategory` is `abc.RibbonCategory` where the braid is the swap and
the twist the identity, with the first Reidemeister move for the caps and for
the cups.
-/

namespace DisCoLean.Compact

open Monoidal (Free Ty)
open FreeMonoid (of)

variable {S : Monoidal.Signature} [Pivotal.Structure S] [Balanced.Structure S]

/-- A constructor for each axiom of `abc.CompactCategory`, and one for those
it inherits. -/
inductive Ax : Free S → Free S → Prop
  | ribbon {t u : Free S} : Ribbon.Ax t u → Ax t u
  /-- The axiom `reidemeister_1_cap`. -/
  | reidemeister_1_cap (x : S.Ob) :
      Ax (.comp (Rigid.Structure.cap x) (Braided.Structure.braid x (Rigid.Structure.r x)))
        (Rigid.Structure.cap (Rigid.Structure.r x))
  /-- The axiom `reidemeister_1_cup`. -/
  | reidemeister_1_cup (x : S.Ob) :
      Ax (.comp (Braided.Structure.braid x (Rigid.Structure.r x))
        (Rigid.Structure.cup (Rigid.Structure.r x))) (Rigid.Structure.cup x)

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {t u : Free S} (h : Ax t u) : ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | ribbon h => exact h.typing
  | reidemeister_1_cap x =>
    have hc : (Rigid.Structure.cap x).Typing 1 (of x * of (Rigid.Structure.r x)) :=
      (Rigid.Structure.typing_cap x).cast rfl (by rw [Pivotal.symm_apply])
    have hc' : (Rigid.Structure.cap (Rigid.Structure.r x)).Typing 1
        (of (Rigid.Structure.r x) * of x) :=
      (Rigid.Structure.typing_cap (Rigid.Structure.r x)).cast rfl
        (by rw [Equiv.symm_apply_apply])
    exact ⟨_, _, hc.comp (Braided.Structure.typing_braid x (Rigid.Structure.r x)), hc'⟩
  | reidemeister_1_cup x =>
    have hu : (Rigid.Structure.cup (Rigid.Structure.r x)).Typing
        (of (Rigid.Structure.r x) * of x) 1 :=
      (Rigid.Structure.typing_cup (Rigid.Structure.r x)).cast
        (by rw [Pivotal.Structure.r_r]) rfl
    exact ⟨_, _, (Braided.Structure.typing_braid x (Rigid.Structure.r x)).comp hu,
      Rigid.Structure.typing_cup x⟩

/-- The free compact category: the terms of `abc.MonoidalCategory` on the
boxes, the cups, the caps and the swaps, up to its axioms and those of
`abc.CompactCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Compact
