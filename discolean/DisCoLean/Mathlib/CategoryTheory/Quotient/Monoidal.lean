/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Quotient

/-!
# The quotient of a monoidal category

If a relation `r : HomRel C` on the morphisms of a monoidal category is stable
under whiskering, then the quotient category `Quotient r` is monoidal, with
the objects, the associator and the unitors of `C`.

## Main definitions

* `HomRel.IsStableUnderWhiskering r`: whiskering related morphisms gives
  related morphisms.
* `HomRel.WhiskerClosure r`: the closure of `r` under whiskering, so that
  `Quotient (WhiskerClosure r)` is the quotient of `C` by the monoidal
  congruence that `r` generates.
* `Quotient.monoidalCategory`: the monoidal structure of the quotient.
-/

@[expose] public section

namespace CategoryTheory.HomRel

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] (r : HomRel C)

/-- A relation on the morphisms of a monoidal category is stable under
whiskering. -/
class IsStableUnderWhiskering : Prop where
  whiskerLeft (X : C) ⦃Y Z : C⦄ ⦃f g : Y ⟶ Z⦄ : r f g → r (X ◁ f) (X ◁ g)
  whiskerRight ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄ (Z : C) : r f g → r (f ▷ Z) (g ▷ Z)

/-- The closure of a relation on the morphisms of a monoidal category under
whiskering. -/
inductive WhiskerClosure : HomRel C
  | of ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄ : r f g → WhiskerClosure f g
  | whiskerLeft (X : C) ⦃Y Z : C⦄ ⦃f g : Y ⟶ Z⦄ :
      WhiskerClosure f g → WhiskerClosure (X ◁ f) (X ◁ g)
  | whiskerRight ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄ (Z : C) :
      WhiskerClosure f g → WhiskerClosure (f ▷ Z) (g ▷ Z)

instance : IsStableUnderWhiskering (WhiskerClosure r) :=
  ⟨WhiskerClosure.whiskerLeft, WhiskerClosure.whiskerRight⟩

variable {r} [IsStableUnderWhiskering r]

theorem CompClosure.whiskerLeft (X : C) {Y Z : C} {f g : Y ⟶ Z} (h : CompClosure r f g) :
    CompClosure r (X ◁ f) (X ◁ g) := by
  cases h with
  | intro a b p m₁ m₂ q h =>
    simpa using CompClosure.intro _ _ (X ◁ p) _ _ (X ◁ q)
      (IsStableUnderWhiskering.whiskerLeft X h)

theorem CompClosure.whiskerRight {X Y : C} {f g : X ⟶ Y} (Z : C) (h : CompClosure r f g) :
    CompClosure r (f ▷ Z) (g ▷ Z) := by
  cases h with
  | intro a b p m₁ m₂ q h =>
    simpa using CompClosure.intro _ _ (p ▷ Z) _ _ (q ▷ Z)
      (IsStableUnderWhiskering.whiskerRight Z h)

end CategoryTheory.HomRel

namespace CategoryTheory.Quotient

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] (r : HomRel C)
  [HomRel.IsStableUnderWhiskering r]

/-- Whiskering on the left in the quotient category. -/
def whiskerLeft (X : Quotient r) {Y Z : Quotient r} (f : Y ⟶ Z) :
    (⟨X.as ⊗ Y.as⟩ : Quotient r) ⟶ ⟨X.as ⊗ Z.as⟩ :=
  Quot.map (X.as ◁ ·) (fun _ _ h => HomRel.CompClosure.whiskerLeft X.as h) f

/-- Whiskering on the right in the quotient category. -/
def whiskerRight {X Y : Quotient r} (f : X ⟶ Y) (Z : Quotient r) :
    (⟨X.as ⊗ Z.as⟩ : Quotient r) ⟶ ⟨Y.as ⊗ Z.as⟩ :=
  Quot.map (· ▷ Z.as) (fun _ _ h => HomRel.CompClosure.whiskerRight Z.as h) f

instance monoidalCategoryStruct : MonoidalCategoryStruct (Quotient r) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  tensorUnit := ⟨𝟙_ C⟩
  whiskerLeft := whiskerLeft r
  whiskerRight := whiskerRight r
  associator X Y Z := (functor r).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (functor r).mapIso (λ_ X.as)
  rightUnitor X := (functor r).mapIso (ρ_ X.as)

@[simp] theorem tensorObj_as (X Y : Quotient r) : (X ⊗ Y).as = X.as ⊗ Y.as := rfl

@[simp] theorem tensorUnit_as : (𝟙_ (Quotient r)).as = 𝟙_ C := rfl

theorem functor_map_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (functor r).map (X ◁ f) = (functor r).obj X ◁ (functor r).map f := by rfl

theorem functor_map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    (functor r).map (f ▷ Z) = (functor r).map f ▷ (functor r).obj Z := by rfl

theorem functor_map_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (functor r).map (f ⊗ₘ g) = (functor r).map f ⊗ₘ (functor r).map g := by
  rw [tensorHom_def, Functor.map_comp]
  rfl

theorem functor_map_associator_hom (X Y Z : C) :
    (functor r).map (α_ X Y Z).hom = (α_ ((functor r).obj X) ((functor r).obj Y)
      ((functor r).obj Z)).hom := rfl

theorem functor_map_leftUnitor_hom (X : C) :
    (functor r).map (λ_ X).hom = (λ_ ((functor r).obj X)).hom := rfl

theorem functor_map_rightUnitor_hom (X : C) :
    (functor r).map (ρ_ X).hom = (ρ_ ((functor r).obj X)).hom := rfl

/-- The quotient of a monoidal category by a relation stable under whiskering
is monoidal: each law is the image of that of `C`. -/
instance monoidalCategory : MonoidalCategory (Quotient r) where
  tensorHom_comp_tensorHom := by
    rintro ⟨X₁⟩ ⟨Y₁⟩ ⟨Z₁⟩ ⟨X₂⟩ ⟨Y₂⟩ ⟨Z₂⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact congrArg (functor r).map (by simp [whisker_exchange_assoc] :
      (f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ≫ g₁ ▷ Y₂ ≫ Z₁ ◁ g₂ = (f₁ ≫ g₁) ▷ X₂ ≫ Z₁ ◁ (f₂ ≫ g₂))
  id_tensorHom_id := by
    rintro ⟨X⟩ ⟨Y⟩
    exact congrArg (functor r).map (by simp : 𝟙 X ▷ Y ≫ X ◁ 𝟙 Y = 𝟙 (X ⊗ Y))
  whiskerLeft_id := by
    rintro ⟨X⟩ ⟨Y⟩
    exact congrArg (functor r).map (MonoidalCategory.whiskerLeft_id X Y)
  id_whiskerRight := by
    rintro ⟨X⟩ ⟨Y⟩
    exact congrArg (functor r).map (MonoidalCategory.id_whiskerRight X Y)
  associator_naturality := by
    rintro ⟨X₁⟩ ⟨X₂⟩ ⟨X₃⟩ ⟨Y₁⟩ ⟨Y₂⟩ ⟨Y₃⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact congrArg (functor r).map (by simp :
      ((f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ▷ X₃ ≫ (Y₁ ⊗ Y₂) ◁ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom =
        (α_ X₁ X₂ X₃).hom ≫ f₁ ▷ (X₂ ⊗ X₃) ≫ Y₁ ◁ (f₂ ▷ X₃ ≫ Y₂ ◁ f₃))
  leftUnitor_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact congrArg (functor r).map (MonoidalCategory.leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact congrArg (functor r).map (MonoidalCategory.rightUnitor_naturality f)
  pentagon := by
    rintro ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact congrArg (functor r).map (MonoidalCategory.pentagon W X Y Z)
  triangle := by
    rintro ⟨X⟩ ⟨Y⟩
    exact congrArg (functor r).map (MonoidalCategory.triangle X Y)

/-! ### The quotient by a relation that relates nothing -/

omit [HomRel.IsStableUnderWhiskering r] in
variable {r} in
/-- The closure under whiskering of a relation that relates nothing relates
nothing. -/
theorem _root_.CategoryTheory.HomRel.WhiskerClosure.elim (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), ¬r f g)
    ⦃X Y : C⦄ (f g : X ⟶ Y) : ¬HomRel.WhiskerClosure r f g := by
  intro h
  induction h with
  | of h => exact hr _ _ h
  | whiskerLeft _ _ ih => exact ih
  | whiskerRight _ _ ih => exact ih

omit [MonoidalCategory C] [HomRel.IsStableUnderWhiskering r] in
variable {r} in
/-- The functor to the quotient by a relation that relates nothing is
faithful. -/
theorem faithful_functor (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), ¬r f g) : (functor r).Faithful where
  map_injective {X Y} f g e := by
    have h := Quot.eqvGen_exact e
    clear e
    induction h with
    | rel _ _ h =>
      cases h with
      | intro _ _ _ _ _ _ h => exact (hr _ _ h).elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end CategoryTheory.Quotient
