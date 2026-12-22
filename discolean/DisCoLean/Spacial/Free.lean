import DisCoLean.Spacial.Signature

/-!
# The free spacial category, as theory

`abc.SpacialCategory` adds one axiom to `abc.MonoidalCategory`: scalars slide.
The free spacial category is the free monoidal category up to it.
-/

namespace DisCoLean.Spacial

open Monoidal (Free Ty)

/-- A constructor for each axiom of `abc.SpacialCategory`, between two typed
terms of the same boundary. -/
inductive Ax {S : Monoidal.Signature} : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  /-- The axiom `scalar_sliding`. -/
  | scalar_sliding {A B : Ty S} (scalar : Free.Hom S 1 1) (f : Free.Hom S A B) :
      Ax ((scalar.tensor f).cast (one_mul A) (one_mul B))
        ((f.tensor scalar).cast (mul_one A) (mul_one B))

/-- The free spacial category: the terms of `abc.MonoidalCategory` up to its
axioms and `scalar_sliding`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Spacial
