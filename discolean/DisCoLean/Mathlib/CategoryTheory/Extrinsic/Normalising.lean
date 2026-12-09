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

/-- A normal form on raw arrows, sound and complete on the normalisable ones. -/
class Normalising {Ob : outParam (Type u)} (Ar : Type v) [ExtrinsicCategory Ob Ar] where
  /-- The arrows the normal form is complete on. -/
  Normalisable : Ar → Prop
  /-- The normal form of a raw arrow. -/
  normalForm : Ar → Ar
  typing {f : Ar} {A B : Ob} : Typing f A B → Typing (normalForm f) A B
  sound {f : Ar} {A B : Ob} : Typing f A B → Normalisable f → normalForm f ≈ f
  complete {f g : Ar} {A B : Ob} : Typing f A B → Typing g A B → Normalisable f →
    Normalisable g → f ≈ g → normalForm f = normalForm g

namespace Normalising

variable {Ob : Type u} {Ar : Type v} [ExtrinsicCategory Ob Ar] [Normalising Ar]

/-- Normalisable arrows are related exactly when their normal forms are equal. -/
theorem equiv_iff {f g : Ar} {A B : Ob} (hf : Typing f A B) (hg : Typing g A B)
    (nf : Normalisable f) (ng : Normalisable g) : f ≈ g ↔ normalForm f = normalForm g :=
  ⟨complete hf hg nf ng, fun h =>
    Setoid.trans (Setoid.symm (sound hf nf)) (h ▸ sound hg ng)⟩

/-- The relation is decidable on normalisable arrows of the same type. -/
def decidableEquiv [DecidableEq Ar] {f g : Ar} {A B : Ob} (hf : Typing f A B)
    (hg : Typing g A B) (nf : Normalisable f) (ng : Normalisable g) : Decidable (f ≈ g) :=
  decidable_of_iff _ (equiv_iff hf hg nf ng).symm

end Normalising
end CategoryTheory.Extrinsic
