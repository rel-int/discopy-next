/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Basic

/-!
# Normal forms in an extrinsically typed category

The relation of an `ExtrinsicCategory` is a proposition. A normal form makes
it a computation: two arrows are related exactly when their normal forms are
equal. A program often normalises only some of its arrows, e.g. the
boundary-connected diagrams of a monoidal category, so the class carries the
predicate its normal form is complete on.

## Main definitions

* `Extrinsic.Normalising Ar`: a normal form on the raw arrows, sound and
  complete on those that are `Normalisable`.

## Main statements

* `Extrinsic.Normalising.equiv_iff`: normalisable arrows of the same type are
  related exactly when their normal forms are equal, which decides the
  relation when equality of raw arrows is decidable.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Extrinsic

open ExtrinsicQuiver (Typing)

/-- A normal form on raw arrows, sound and complete on the normalisable ones.
The function is the one a program computes, on raw arrows; its laws are
stated on the typed ones. -/
class Normalising {Ob : outParam (Type u)} (Ar : Type v) [ExtrinsicCategory Ob Ar] where
  /-- The arrows the normal form is complete on. -/
  Normalisable : Ar → Prop
  /-- The normal form of a raw arrow. -/
  normalForm : Ar → Ar
  typing {A B : Ob} (f : Hom Ar A B) : Typing (normalForm f.val) A B
  sound {A B : Ob} (f : Hom Ar A B) : Normalisable f.val → normalForm f.val ≈ f.val
  complete {A B : Ob} {f g : Hom Ar A B} : Normalisable f.val → Normalisable g.val → f ≈ g →
    normalForm f.val = normalForm g.val

namespace Normalising

variable {Ob : Type u} {Ar : Type v} [ExtrinsicCategory Ob Ar] [Normalising Ar] {A B : Ob}

/-- The normal form of a typed arrow, typed alike. -/
def hom (f : Hom Ar A B) : Hom Ar A B := ⟨normalForm f.val, typing f⟩

@[simp] theorem hom_val (f : Hom Ar A B) : (hom f).val = normalForm f.val := rfl

/-- A normalisable arrow is related to its normal form. -/
theorem hom_equiv (f : Hom Ar A B) (nf : Normalisable f.val) : hom f ≈ f := sound f nf

/-- Normalisable arrows are related exactly when their normal forms are equal. -/
theorem equiv_iff {f g : Hom Ar A B} (nf : Normalisable f.val) (ng : Normalisable g.val) :
    f ≈ g ↔ hom f = hom g :=
  ⟨fun h => Subtype.ext (complete nf ng h), fun h =>
    Setoid.trans (Setoid.symm (hom_equiv f nf)) (h ▸ hom_equiv g ng)⟩

/-- The relation is decidable on normalisable arrows of the same type. -/
def decidableEquiv [DecidableEq Ar] {f g : Hom Ar A B} (nf : Normalisable f.val)
    (ng : Normalisable g.val) : Decidable (f ≈ g) :=
  decidable_of_iff _ (equiv_iff nf ng).symm

end Normalising
end CategoryTheory.Extrinsic
