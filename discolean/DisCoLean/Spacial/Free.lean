import DisCoLean.Spacial.Signature

/-!
# The free spacial category, as theory

`abc.SpacialCategory` adds one axiom to `abc.MonoidalCategory`: scalars slide.
The free spacial category is the free monoidal category up to it.
-/

namespace DisCoLean.Spacial

open Monoidal (Free Ty)

/-- A constructor for each axiom of `abc.SpacialCategory`. -/
inductive Ax {S : Monoidal.Signature} : Free S → Free S → Prop
  /-- The axiom `scalar_sliding`. -/
  | scalar_sliding {scalar f : Free S} {A B : Ty S} : scalar.Typing 1 1 → f.Typing A B →
      Ax (.tensor scalar f) (.tensor f scalar)

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {S : Monoidal.Signature} {t u : Free S} (h : Ax t u) :
    ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | @scalar_sliding scalar f A B hs hf =>
    exact ⟨A, B, (hs.tensor hf).cast (one_mul A) (one_mul B),
      (hf.tensor hs).cast (mul_one A) (mul_one B)⟩

/-- The free spacial category: the terms of `abc.MonoidalCategory` up to its
axioms and `scalar_sliding`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Spacial
