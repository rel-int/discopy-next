import DisCoLean.Pivotal.Signature
import DisCoLean.Rigid.Free

/-!
# The free pivotal category, as theory

`abc.PivotalCategory` adds to `abc.RigidCategory` that the left and the right
adjoint of a wire coincide, which its `Structure` says, and that so do the
two transposes of a morphism. Its trace is defined from the cups and the caps
by the axiom `trace_duals`.
-/

namespace DisCoLean.Pivotal

open Monoidal (Free Ty)

variable {S : Monoidal.Signature} [Structure S]

/-- `X.l == X.r`: the axiom `self_dual`, on types. -/
theorem l_eq_r (X : Ty S) : Rigid.l X = Rigid.r X := by
  have h : (⇑(Rigid.Structure.r (S := S)).symm : S.Ob → S.Ob) = ⇑(Rigid.Structure.r (S := S)) :=
    funext symm_apply
  unfold Rigid.l Rigid.r
  rw [h]

/-- A constructor for each axiom of `abc.PivotalCategory`, and one for those
it inherits. -/
inductive Ax : Free S → Free S → Prop
  | rigid {t u : Free S} : Rigid.Ax t u → Ax t u
  /-- The axiom `pivotality`. -/
  | pivotality {f : Free S} {A B : Ty S} : f.Typing A B →
      Ax (Rigid.transpose_left f A B) (Rigid.transpose f A B)

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {t u : Free S} (h : Ax t u) : ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | rigid h => exact h.typing
  | @pivotality f A B hf =>
    exact ⟨Rigid.r B, Rigid.r A, (Rigid.typing_transpose_left hf).cast (l_eq_r B) (l_eq_r A),
      Rigid.typing_transpose hf⟩

/-- The free pivotal category: the terms of `abc.MonoidalCategory` on the
boxes, the cups and the caps, up to its axioms and those of
`abc.PivotalCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Pivotal
