import DisCoLean.ABC.ColouredMonoid
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# The objects of a monoidal category

The objects of a `discopy.abc.PremonoidalCategory` are themselves the arrows
of a `ColouredMonoid K C0`: a type `A : Hom C0 a b` lies between two colours,
and the tensor of two types that meet at a colour is their composition. Types
are compared with `==` in DisCoPy and never up to a relation, which is
`OnTheNose C0` here: the laws of the monoid are then equalities of raw
objects, stated as rewriting rules so that `by simp` retypes an arrow across
them, e.g. from `(A ⊗ B) ⊗ C` to `A ⊗ (B ⊗ C)`.

This file is written by hand and imported by the generated classes.
-/

namespace DisCoLean.ABC

open CategoryTheory.Extrinsic (Hom)

universe u v

/-- Arrows compared on the nose: related ones are equal. -/
class OnTheNose (C1 : Type v) [Setoid C1] : Prop where
  eq_of_equiv {f g : C1} : f ≈ g → f = g

namespace ColouredMonoid

variable {K : Type u} {C0 : Type v} [ColouredMonoid K C0]

/-- `discopy.abc.ColouredMonoid.unit`: the unit at a colour, i.e. the
identity on it. -/
def unit (a : K) : Hom C0 a a := Category.id a

variable [OnTheNose C0] {a b c d : K}

@[simp] theorem tensor_assoc (A : Hom C0 a b) (B : Hom C0 b c) (C : Hom C0 c d) :
    (tensor (tensor A B) C).val = (tensor A (tensor B C)).val :=
  OnTheNose.eq_of_equiv <|
    Setoid.trans (Setoid.symm (then_is_tensor (tensor A B) C)) <|
    Setoid.trans (Category.comp_congruence (Setoid.symm (then_is_tensor A B)) (Setoid.refl _)) <|
    Setoid.trans (Category.associativity A B C) <|
    Setoid.trans (Category.comp_congruence (Setoid.refl _) (then_is_tensor B C)) <|
    then_is_tensor A (tensor B C)

@[simp] theorem unit_tensor (A : Hom C0 a b) : (tensor (unit a) A).val = A.val :=
  OnTheNose.eq_of_equiv <|
    Setoid.trans (Setoid.symm (then_is_tensor (unit a) A)) (Category.unitality A).1

@[simp] theorem tensor_unit (A : Hom C0 a b) : (tensor A (unit b)).val = A.val :=
  OnTheNose.eq_of_equiv <|
    Setoid.trans (Setoid.symm (then_is_tensor A (unit b))) (Setoid.symm (Category.unitality A).2)

/-! The same laws on types rather than on raw objects, so that `by simp`
also rewrites a type inside another, e.g. retypes an arrow from
`A ⊗ ((B ⊗ C) ⊗ D)`, and turns the composition of types, which whiskering
gives, into their tensor. -/

@[simp] theorem comp_eq_tensor (A : Hom C0 a b) (B : Hom C0 b c) :
    Category.comp A B = tensor A B :=
  Subtype.ext (OnTheNose.eq_of_equiv (then_is_tensor A B))

@[simp] theorem tensor_assoc_hom (A : Hom C0 a b) (B : Hom C0 b c) (C : Hom C0 c d) :
    tensor (tensor A B) C = tensor A (tensor B C) := Subtype.ext (tensor_assoc A B C)

@[simp] theorem unit_tensor_hom (A : Hom C0 a b) : tensor (unit a) A = A :=
  Subtype.ext (unit_tensor A)

@[simp] theorem tensor_unit_hom (A : Hom C0 a b) : tensor A (unit b) = A :=
  Subtype.ext (tensor_unit A)

end ColouredMonoid

/-- A monoid of Mathlib as a coloured monoid with one colour, compared with
`=`: every element goes from the colour to itself. -/
@[reducible] def ColouredMonoid.ofMonoid (M : Type u) [_root_.Monoid M] : ColouredMonoid Unit M where
  Typing _ _ _ := True
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  id _ := ⟨1, trivial⟩
  comp m n := ⟨m.val * n.val, trivial⟩
  tensor m n := ⟨m.val * n.val, trivial⟩
  unitality m := ⟨one_mul m.val, (mul_one m.val).symm⟩
  associativity m n k := mul_assoc m.val n.val k.val
  comp_congruence := @fun _ _ _ _ _ _ _ hm hn => congrArg₂ (· * ·) hm hn
  then_is_tensor _ _ := rfl
  tensor_congruence := @fun _ _ _ _ _ _ _ hm hn => congrArg₂ (· * ·) hm hn

/-- A coloured monoid with one colour where every object is typed, as the
types of a monoidal category that is not a 2-category. -/
class OneColour (C0 : Type v) [ColouredMonoid Unit C0] : Prop where
  typing (A : C0) : CategoryTheory.ExtrinsicQuiver.Typing A () ()

/-- A free monoid, the types of `discopy.monoidal`. -/
instance (α : Type u) : ColouredMonoid Unit (FreeMonoid α) := .ofMonoid _

instance (α : Type u) : OnTheNose (FreeMonoid α) := ⟨id⟩

instance (α : Type u) : OneColour (FreeMonoid α) := ⟨fun _ => trivial⟩

/-- The natural numbers under addition, the objects of a `discopy.abc.PRO`:
a monoid, i.e. a coloured monoid with one colour. -/
instance : ColouredMonoid Unit ℕ where
  Typing _ _ _ := True
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  id _ := ⟨0, trivial⟩
  comp m n := ⟨m.val + n.val, trivial⟩
  tensor m n := ⟨m.val + n.val, trivial⟩
  unitality m := ⟨Nat.zero_add m.val, (Nat.add_zero m.val).symm⟩
  associativity m n k := Nat.add_assoc m.val n.val k.val
  comp_congruence := by
    intro _ _ _ m m' n n' hm hn
    exact congrArg₂ (· + ·) hm hn
  then_is_tensor _ _ := rfl
  tensor_congruence := by
    intro _ _ _ m m' n n' hm hn
    exact congrArg₂ (· + ·) hm hn

instance : OnTheNose ℕ := ⟨id⟩

instance : OneColour ℕ := ⟨fun _ => trivial⟩

end DisCoLean.ABC
