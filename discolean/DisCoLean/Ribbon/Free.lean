import DisCoLean.Ribbon.Signature
import DisCoLean.Pivotal.Free
import DisCoLean.Balanced.Free

/-!
# The free ribbon category, as theory

`abc.RibbonCategory` is `abc.PivotalCategory` and `abc.BalancedTracedCategory`
together: it adds to their axioms `yanking`, the twist of a wire being the
trace of its braid with itself on either side, where the trace is defined
from the cups and the caps by the axiom `trace_duals`.
-/

namespace DisCoLean.Ribbon

open Monoidal (Free Ty)
open FreeMonoid (of)

variable {S : Monoidal.Signature} [Pivotal.Structure S] [Balanced.Structure S]

/-- `braid(x, x).trace(mem=x)`, by the axiom `trace_duals`. -/
def trace_braid (x : S.Ob) : Free S :=
  .comp (.tensor (.id (of x)) (Rigid.Structure.cap x))
    (.comp (.tensor (Braided.Structure.braid x x) (.id (of (Rigid.Structure.r x))))
      (.tensor (.id (of x)) (Rigid.Structure.cup x)))

/-- `braid(x, x).trace(mem=x, left=True)`. -/
def trace_braid_left (x : S.Ob) : Free S :=
  .comp (.tensor (Rigid.Structure.cap (Rigid.Structure.r x)) (.id (of x)))
    (.comp (.tensor (.id (of (Rigid.Structure.r x))) (Braided.Structure.braid x x))
      (.tensor (Rigid.Structure.cup (Rigid.Structure.r x)) (.id (of x))))

theorem typing_trace_braid (x : S.Ob) : (trace_braid x).Typing (of x) (of x) := by
  have hc : (Rigid.Structure.cap x).Typing 1 (of x * of (Rigid.Structure.r x)) :=
    (Rigid.Structure.typing_cap x).cast rfl (by rw [Pivotal.symm_apply])
  have h1 : (Free.tensor (.id (of x)) (Rigid.Structure.cap x)).Typing (of x * 1)
      (of x * (of x * of (Rigid.Structure.r x))) := .tensor (.id _) hc
  have h2 : (Free.tensor (Braided.Structure.braid x x) (.id (of (Rigid.Structure.r x)))).Typing
      (of x * of x * of (Rigid.Structure.r x)) (of x * of x * of (Rigid.Structure.r x)) :=
    .tensor (Braided.Structure.typing_braid x x) (.id _)
  have h3 : (Free.tensor (.id (of x)) (Rigid.Structure.cup x)).Typing
      (of x * (of x * of (Rigid.Structure.r x))) (of x * 1) :=
    .tensor (.id _) (Rigid.Structure.typing_cup x)
  exact (h1.comp ((h2.cast (mul_assoc _ _ _) (mul_assoc _ _ _)).comp h3)).cast (mul_one _)
    (mul_one _)

theorem typing_trace_braid_left (x : S.Ob) : (trace_braid_left x).Typing (of x) (of x) := by
  have hc : (Rigid.Structure.cap (Rigid.Structure.r x)).Typing 1
      (of (Rigid.Structure.r x) * of x) :=
    (Rigid.Structure.typing_cap (Rigid.Structure.r x)).cast rfl
      (by rw [Equiv.symm_apply_apply])
  have hu : (Rigid.Structure.cup (Rigid.Structure.r x)).Typing
      (of (Rigid.Structure.r x) * of x) 1 :=
    (Rigid.Structure.typing_cup (Rigid.Structure.r x)).cast
      (by rw [Pivotal.Structure.r_r]) rfl
  have h1 : (Free.tensor (Rigid.Structure.cap (Rigid.Structure.r x)) (.id (of x))).Typing
      (1 * of x) (of (Rigid.Structure.r x) * of x * of x) := .tensor hc (.id _)
  have h2 : (Free.tensor (.id (of (Rigid.Structure.r x))) (Braided.Structure.braid x x)).Typing
      (of (Rigid.Structure.r x) * (of x * of x)) (of (Rigid.Structure.r x) * (of x * of x)) :=
    .tensor (.id _) (Braided.Structure.typing_braid x x)
  have h3 : (Free.tensor (Rigid.Structure.cup (Rigid.Structure.r x)) (.id (of x))).Typing
      (of (Rigid.Structure.r x) * of x * of x) (1 * of x) := .tensor hu (.id _)
  exact (h1.comp ((h2.cast (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm).comp h3)).cast
    (one_mul _) (one_mul _)

/-- A constructor for each side of the axiom `yanking` of
`abc.BalancedTracedCategory`, and one for the axioms of each parent of
`abc.RibbonCategory`. -/
inductive Ax : Free S → Free S → Prop
  | pivotal {t u : Free S} : Pivotal.Ax t u → Ax t u
  | balanced {t u : Free S} : Balanced.Ax t u → Ax t u
  /-- The axiom `yanking`, on the left. -/
  | yanking_left (x : S.Ob) : Ax (trace_braid_left x) (Balanced.Structure.twist x)
  /-- The axiom `yanking`, on the right. -/
  | yanking_right (x : S.Ob) : Ax (trace_braid x) (Balanced.Structure.twist x)

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {t u : Free S} (h : Ax t u) : ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | pivotal h => exact h.typing
  | balanced h => exact h.typing
  | yanking_left x => exact ⟨_, _, typing_trace_braid_left x, Balanced.Structure.typing_twist x⟩
  | yanking_right x => exact ⟨_, _, typing_trace_braid x, Balanced.Structure.typing_twist x⟩

/-- The free ribbon category: the terms of `abc.MonoidalCategory` on the
boxes, the cups, the caps, the braids and the twists, up to its axioms and
those of `abc.RibbonCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Ribbon
