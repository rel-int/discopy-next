import DisCoLean.Braided.Signature
import DisCoLean.Spacial.Free

/-!
# The free braided category, as theory

`abc.BraidedCategory` adds to `abc.SpacialCategory` the braid of two wires,
its inverse and three axioms. The braid of two types is defined from that of
two wires by the hexagon axioms, which hold by construction.
-/

namespace DisCoLean.Braided

open Monoidal (Free Ty)
open FreeMonoid (of ofList)

variable {S : Monoidal.Signature} [Structure S]

/-- `Diagram.braid` of a wire and a type, by the axiom `hexagon_left`. -/
def braid_left (x : S.Ob) : List S.Ob → Free S
  | [] => .id (of x)
  | y :: Y => .comp (.tensor (Structure.braid x y) (.id (ofList Y)))
      (.tensor (.id (of y)) (braid_left x Y))

/-- `Diagram.braid` of two types, by the axiom `hexagon_right`. -/
def braid : List S.Ob → Ty S → Free S
  | [], Y => .id Y
  | x :: X, Y => .comp (.tensor (.id (of x)) (braid X Y))
      (.tensor (braid_left x (FreeMonoid.toList Y)) (.id (ofList X)))

theorem typing_braid_left (x : S.Ob) : ∀ Y : List S.Ob,
    (braid_left x Y).Typing (of x * ofList Y) (ofList Y * of x)
  | [] => .id (of x)
  | y :: Y =>
    have h : (Free.tensor (Structure.braid x y) (.id (ofList Y))).Typing
        (of x * of y * ofList Y) (of y * of x * ofList Y) :=
      .tensor (Structure.typing_braid x y) (.id (ofList Y))
    have h' : (Free.tensor (.id (of y)) (braid_left x Y)).Typing
        (of y * (of x * ofList Y)) (of y * (ofList Y * of x)) :=
      .tensor (.id (of y)) (typing_braid_left x Y)
    (Free.Typing.comp h (h'.cast (mul_assoc _ _ _).symm rfl)).cast (mul_assoc _ _ _)
      (mul_assoc _ _ _).symm

/-- The braid of two types goes from their tensor to their tensor in the
other order, by induction on the first. -/
theorem typing_braid : ∀ (X : List S.Ob) (Y : Ty S),
    (braid X Y).Typing (ofList X * Y) (Y * ofList X)
  | [], Y => (Free.Typing.id Y).cast (one_mul Y).symm (mul_one Y).symm
  | x :: X, Y =>
    have h : (Free.tensor (.id (of x)) (braid X Y)).Typing
        (of x * (ofList X * Y)) (of x * (Y * ofList X)) :=
      .tensor (.id (of x)) (typing_braid X Y)
    have h' : (Free.tensor (braid_left x (FreeMonoid.toList Y)) (.id (ofList X))).Typing
        (of x * Y * ofList X) (Y * of x * ofList X) :=
      .tensor (typing_braid_left x (FreeMonoid.toList Y)) (.id (ofList X))
    (Free.Typing.comp h (h'.cast (mul_assoc _ _ _) rfl)).cast (mul_assoc _ _ _).symm
      (mul_assoc _ _ _)

/-- A constructor for each axiom of `abc.BraidedCategory`, and one for those
it inherits. The hexagons define the braid of two types. -/
inductive Ax : Free S → Free S → Prop
  | spacial {t u : Free S} : Spacial.Ax t u → Ax t u
  /-- The axiom `braid_then_inverse`. -/
  | braid_then_inverse (x y : S.Ob) :
      Ax (.comp (Structure.braid x y) (Structure.braid_inverse x y)) (.id (of x * of y))
  /-- The axiom `inverse_then_braid`. -/
  | inverse_then_braid (x y : S.Ob) :
      Ax (.comp (Structure.braid_inverse x y) (Structure.braid x y)) (.id (of y * of x))
  /-- The axiom `braid_naturality`. -/
  | braid_naturality {f g : Free S} {A B C D : Ty S} : f.Typing A B → g.Typing C D →
      Ax (.comp (.tensor f g) (braid (FreeMonoid.toList B) D))
        (.comp (braid (FreeMonoid.toList A) C) (.tensor g f))

/-- An axiom relates two terms of the same type. -/
theorem Ax.typing {t u : Free S} (h : Ax t u) : ∃ A B, t.Typing A B ∧ u.Typing A B := by
  cases h with
  | spacial h => exact h.typing
  | braid_then_inverse x y =>
    exact ⟨_, _, .comp (Structure.typing_braid x y) (Structure.typing_braid_inverse x y), .id _⟩
  | inverse_then_braid x y =>
    exact ⟨_, _, .comp (Structure.typing_braid_inverse x y) (Structure.typing_braid x y), .id _⟩
  | @braid_naturality f g A B C D hf hg =>
    exact ⟨A * C, D * B, .comp (.tensor hf hg) (typing_braid (FreeMonoid.toList B) D),
      .comp (typing_braid (FreeMonoid.toList A) C) (.tensor hg hf)⟩

/-- The free braided category: the terms of `abc.MonoidalCategory` on the
boxes and the braids, up to its axioms and those of `abc.BraidedCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := ⟨Ax, Ax.typing⟩

end DisCoLean.Braided
