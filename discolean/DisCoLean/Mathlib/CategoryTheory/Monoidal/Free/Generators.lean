/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# The free monoidal category on generating morphisms

`FreeMonoidalCategory C` is free on a type `C` of objects: its morphisms are
the formal composites of associators and unitors only. Given also a family
`V X Y` of generating morphisms between formal objects, i.e. a monoidal
signature, this file constructs the free monoidal category on it,
`FreeMonoidalCategory.On V`, the same way: formal morphisms, with one more
constructor `of` for a generator, quotiented by the relations of a monoidal
category.

## Main definitions

* `FreeMonoidalCategory.On V`: the objects of `FreeMonoidalCategory C`, as the
  type the free monoidal category on the generators `V` is on.
* `FreeMonoidalCategory.On.of`: a generator as a morphism.
* `FreeMonoidalCategory.On.project`: the monoidal functor to a monoidal
  category `D` given by a function `C → D` and a morphism of `D` for each
  generator, which is its universal property.
-/

@[expose] public section

universe v' v u u'

namespace CategoryTheory

open MonoidalCategory

namespace FreeMonoidalCategory

variable {C : Type u}

local notation "F" => FreeMonoidalCategory

/-- The objects of the free monoidal category on a type `C` and a family `V`
of generating morphisms between them: those of `FreeMonoidalCategory C`. -/
structure On (V : F C → F C → Type v) : Type u where
  /-- The underlying formal object. -/
  as : F C

namespace On

variable {V : F C → F C → Type v}

/-- Formal compositions and tensor products of generators, identities,
unitors and associators. -/
inductive Hom (V : F C → F C → Type v) : F C → F C → Type max u v
  | of {X Y} (f : V X Y) : Hom V X Y
  | id (X) : Hom V X X
  | α_hom (X Y Z : F C) : Hom V ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
  | α_inv (X Y Z : F C) : Hom V (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z)
  | l_hom (X) : Hom V (unit.tensor X) X
  | l_inv (X) : Hom V X (unit.tensor X)
  | ρ_hom (X : F C) : Hom V (X.tensor unit) X
  | ρ_inv (X : F C) : Hom V X (X.tensor unit)
  | comp {X Y Z} (f : Hom V X Y) (g : Hom V Y Z) : Hom V X Z
  | whiskerLeft (X : F C) {Y₁ Y₂} (f : Hom V Y₁ Y₂) : Hom V (X.tensor Y₁) (X.tensor Y₂)
  | whiskerRight {X₁ X₂} (f : Hom V X₁ X₂) (Y : F C) : Hom V (X₁.tensor Y) (X₂.tensor Y)
  | tensor {W X Y Z} (f : Hom V W Y) (g : Hom V X Z) : Hom V (W.tensor X) (Y.tensor Z)

local infixr:10 " ⟶ᵐ " => Hom V

/-- The relations of a monoidal category, on formal morphisms. -/
inductive HomEquiv : ∀ {X Y : F C}, (X ⟶ᵐ Y) → (X ⟶ᵐ Y) → Prop
  | refl {X Y} (f : X ⟶ᵐ Y) : HomEquiv f f
  | symm {X Y} (f g : X ⟶ᵐ Y) : HomEquiv f g → HomEquiv g f
  | trans {X Y} {f g h : X ⟶ᵐ Y} : HomEquiv f g → HomEquiv g h → HomEquiv f h
  | comp {X Y Z} {f f' : X ⟶ᵐ Y} {g g' : Y ⟶ᵐ Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.comp g) (f'.comp g')
  | whiskerLeft (X) {Y Z} (f f' : Y ⟶ᵐ Z) :
      HomEquiv f f' → HomEquiv (f.whiskerLeft X) (f'.whiskerLeft X)
  | whiskerRight {Y Z} (f f' : Y ⟶ᵐ Z) (X) :
      HomEquiv f f' → HomEquiv (f.whiskerRight X) (f'.whiskerRight X)
  | tensor {W X Y Z} {f f' : W ⟶ᵐ X} {g g' : Y ⟶ᵐ Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.tensor g) (f'.tensor g')
  | tensorHom_def {X₁ Y₁ X₂ Y₂} (f : X₁ ⟶ᵐ Y₁) (g : X₂ ⟶ᵐ Y₂) :
      HomEquiv (f.tensor g) ((f.whiskerRight X₂).comp (g.whiskerLeft Y₁))
  | comp_id {X Y} (f : X ⟶ᵐ Y) : HomEquiv (f.comp (Hom.id _)) f
  | id_comp {X Y} (f : X ⟶ᵐ Y) : HomEquiv ((Hom.id _).comp f) f
  | assoc {X Y U W : F C} (f : X ⟶ᵐ U) (g : U ⟶ᵐ W) (h : W ⟶ᵐ Y) :
      HomEquiv ((f.comp g).comp h) (f.comp (g.comp h))
  | id_tensorHom_id {X Y} : HomEquiv ((Hom.id X).tensor (Hom.id Y)) (Hom.id _)
  | tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : F C} (f₁ : X₁ ⟶ᵐ Y₁) (f₂ : X₂ ⟶ᵐ Y₂)
      (g₁ : Y₁ ⟶ᵐ Z₁) (g₂ : Y₂ ⟶ᵐ Z₂) :
    HomEquiv ((f₁.tensor f₂).comp (g₁.tensor g₂)) ((f₁.comp g₁).tensor (f₂.comp g₂))
  | whiskerLeft_id (X Y) : HomEquiv ((Hom.id Y).whiskerLeft X) (Hom.id (X.tensor Y))
  | id_whiskerRight (X Y) : HomEquiv ((Hom.id X).whiskerRight Y) (Hom.id (X.tensor Y))
  | α_hom_inv {X Y Z} : HomEquiv ((Hom.α_hom X Y Z).comp (Hom.α_inv X Y Z)) (Hom.id _)
  | α_inv_hom {X Y Z} : HomEquiv ((Hom.α_inv X Y Z).comp (Hom.α_hom X Y Z)) (Hom.id _)
  | associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} (f₁ : X₁ ⟶ᵐ Y₁) (f₂ : X₂ ⟶ᵐ Y₂) (f₃ : X₃ ⟶ᵐ Y₃) :
      HomEquiv (((f₁.tensor f₂).tensor f₃).comp (Hom.α_hom Y₁ Y₂ Y₃))
        ((Hom.α_hom X₁ X₂ X₃).comp (f₁.tensor (f₂.tensor f₃)))
  | ρ_hom_inv {X} : HomEquiv ((Hom.ρ_hom X).comp (Hom.ρ_inv X)) (Hom.id _)
  | ρ_inv_hom {X} : HomEquiv ((Hom.ρ_inv X).comp (Hom.ρ_hom X)) (Hom.id _)
  | ρ_naturality {X Y} (f : X ⟶ᵐ Y) :
      HomEquiv ((f.whiskerRight unit).comp (Hom.ρ_hom Y)) ((Hom.ρ_hom X).comp f)
  | l_hom_inv {X} : HomEquiv ((Hom.l_hom X).comp (Hom.l_inv X)) (Hom.id _)
  | l_inv_hom {X} : HomEquiv ((Hom.l_inv X).comp (Hom.l_hom X)) (Hom.id _)
  | l_naturality {X Y} (f : X ⟶ᵐ Y) :
      HomEquiv ((f.whiskerLeft unit).comp (Hom.l_hom Y)) ((Hom.l_hom X).comp f)
  | pentagon {W X Y Z} :
      HomEquiv
        (((Hom.α_hom W X Y).whiskerRight Z).comp
          ((Hom.α_hom W (X.tensor Y) Z).comp ((Hom.α_hom X Y Z).whiskerLeft W)))
        ((Hom.α_hom (W.tensor X) Y Z).comp (Hom.α_hom W X (Y.tensor Z)))
  | triangle {X Y} :
      HomEquiv ((Hom.α_hom X unit Y).comp ((Hom.l_hom Y).whiskerLeft X))
        ((Hom.ρ_hom X).whiskerRight Y)

/-- Formal morphisms are equivalent when the relations of a monoidal category
make them equal. -/
instance setoidHom (X Y : F C) : Setoid (X ⟶ᵐ Y) :=
  ⟨HomEquiv, ⟨HomEquiv.refl, HomEquiv.symm _ _, HomEquiv.trans⟩⟩

instance category : Category.{max u v} (On V) where
  Hom X Y := Quotient (setoidHom (V := V) X.as Y.as)
  id X := ⟦Hom.id X.as⟧
  comp := Quotient.map₂ Hom.comp (fun _ _ hf _ _ hg ↦ HomEquiv.comp hf hg)
  id_comp := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (HomEquiv.id_comp f)
  comp_id := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (HomEquiv.comp_id f)
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (HomEquiv.assoc f g h)

instance monoidalCategory : MonoidalCategory (On V) where
  tensorObj X Y := ⟨X.as.tensor Y.as⟩
  tensorHom := Quotient.map₂ Hom.tensor (fun _ _ hf _ _ hg ↦ HomEquiv.tensor hf hg)
  whiskerLeft X _ _ f :=
    Quot.map (fun f ↦ Hom.whiskerLeft X.as f) (fun f f' ↦ .whiskerLeft X.as f f') f
  whiskerRight f Y :=
    Quot.map (fun f ↦ Hom.whiskerRight f Y.as) (fun f f' ↦ .whiskerRight f f' Y.as) f
  tensorHom_def {W X Y Z} := by
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (HomEquiv.tensorHom_def _ _)
  id_tensorHom_id _ _ := Quot.sound HomEquiv.id_tensorHom_id
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} := by
    rintro ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact Quotient.sound (HomEquiv.tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := Quot.sound (HomEquiv.whiskerLeft_id X.as Y.as)
  id_whiskerRight X Y := Quot.sound (HomEquiv.id_whiskerRight X.as Y.as)
  tensorUnit := ⟨FreeMonoidalCategory.unit⟩
  associator X Y Z :=
    ⟨⟦Hom.α_hom X.as Y.as Z.as⟧, ⟦Hom.α_inv X.as Y.as Z.as⟧,
      Quotient.sound HomEquiv.α_hom_inv, Quotient.sound HomEquiv.α_inv_hom⟩
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} := by
    rintro ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact Quotient.sound (HomEquiv.associator_naturality _ _ _)
  leftUnitor X :=
    ⟨⟦Hom.l_hom X.as⟧, ⟦Hom.l_inv X.as⟧, Quotient.sound HomEquiv.l_hom_inv, Quotient.sound HomEquiv.l_inv_hom⟩
  leftUnitor_naturality {X Y} := by
    rintro ⟨f⟩
    exact Quotient.sound (HomEquiv.l_naturality _)
  rightUnitor X :=
    ⟨⟦Hom.ρ_hom X.as⟧, ⟦Hom.ρ_inv X.as⟧, Quotient.sound HomEquiv.ρ_hom_inv, Quotient.sound HomEquiv.ρ_inv_hom⟩
  rightUnitor_naturality {X Y} := by
    rintro ⟨f⟩
    exact Quotient.sound (HomEquiv.ρ_naturality _)
  pentagon _ _ _ _ := Quotient.sound HomEquiv.pentagon
  triangle _ _ := Quotient.sound HomEquiv.triangle

/-- The morphism of a formal morphism. -/
abbrev homMk {X Y : F C} (f : X ⟶ᵐ Y) : (⟨X⟩ : On V) ⟶ ⟨Y⟩ := ⟦f⟧

/-- A generator, as a morphism of the free monoidal category on it. -/
def of {X Y : F C} (f : V X Y) : (⟨X⟩ : On V) ⟶ ⟨Y⟩ := homMk (.of f)

@[simp] theorem tensorObj_as (X Y : On V) : (X ⊗ Y).as = X.as.tensor Y.as := rfl

@[simp] theorem tensorUnit_as : (𝟙_ (On V)).as = FreeMonoidalCategory.unit := rfl

theorem homMk_surjective {X Y : F C} (f : (⟨X⟩ : On V) ⟶ ⟨Y⟩) : ∃ g : X ⟶ᵐ Y, homMk g = f :=
  Quotient.exists_rep f

/-- A property of morphisms holds of all of them when it holds of the
generators and of the structure of a monoidal category. -/
theorem Hom.inductionOn {motive : {X Y : On V} → (X ⟶ Y) → Prop} {X Y : On V} (t : X ⟶ Y)
    (of : {X Y : F C} → (f : V X Y) → motive (On.of f))
    (id : (X : On V) → motive (𝟙 X))
    (α_hom : (X Y Z : On V) → motive (α_ X Y Z).hom)
    (α_inv : (X Y Z : On V) → motive (α_ X Y Z).inv)
    (l_hom : (X : On V) → motive (λ_ X).hom)
    (l_inv : (X : On V) → motive (λ_ X).inv)
    (ρ_hom : (X : On V) → motive (ρ_ X).hom)
    (ρ_inv : (X : On V) → motive (ρ_ X).inv)
    (comp : {X Y Z : On V} → (f : X ⟶ Y) → (g : Y ⟶ Z) → motive f → motive g → motive (f ≫ g))
    (whiskerLeft : (X : On V) → {Y Z : On V} → (f : Y ⟶ Z) → motive f → motive (X ◁ f))
    (whiskerRight : {X Y : On V} → (f : X ⟶ Y) → (Z : On V) → motive f → motive (f ▷ Z)) :
    motive t := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨f, rfl⟩ := homMk_surjective t
  induction f with
  | of f => exact of f
  | id X => exact id ⟨X⟩
  | α_hom X Y Z => exact α_hom ⟨X⟩ ⟨Y⟩ ⟨Z⟩
  | α_inv X Y Z => exact α_inv ⟨X⟩ ⟨Y⟩ ⟨Z⟩
  | l_hom X => exact l_hom ⟨X⟩
  | l_inv X => exact l_inv ⟨X⟩
  | ρ_hom X => exact ρ_hom ⟨X⟩
  | ρ_inv X => exact ρ_inv ⟨X⟩
  | comp f g hf hg => exact comp _ _ hf hg
  | whiskerLeft X f hf => exact whiskerLeft ⟨X⟩ _ hf
  | whiskerRight f X hf => exact whiskerRight _ ⟨X⟩ hf
  | @tensor W X Y Z f g hf hg =>
      have : homMk f ⊗ₘ homMk g = homMk f ▷ (⟨X⟩ : On V) ≫ (⟨Y⟩ : On V) ◁ homMk g :=
        Quotient.sound (HomEquiv.tensorHom_def f g)
      change motive (homMk f ⊗ₘ homMk g)
      rw [this]
      exact comp _ _ (whiskerRight _ _ hf) (whiskerLeft _ _ hg)

section Functor

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (f : C → D)
  (φ : ∀ {X Y : F C}, V X Y → (projectObj f X ⟶ projectObj f Y))

/-- Auxiliary definition for `FreeMonoidalCategory.On.project`. -/
@[simp]
def projectMapAux : ∀ {X Y : F C}, (X ⟶ᵐ Y) → (projectObj f X ⟶ projectObj f Y)
  | _, _, Hom.of g => φ g
  | _, _, Hom.id _ => 𝟙 _
  | _, _, Hom.α_hom _ _ _ => (α_ _ _ _).hom
  | _, _, Hom.α_inv _ _ _ => (α_ _ _ _).inv
  | _, _, Hom.l_hom _ => (λ_ _).hom
  | _, _, Hom.l_inv _ => (λ_ _).inv
  | _, _, Hom.ρ_hom _ => (ρ_ _).hom
  | _, _, Hom.ρ_inv _ => (ρ_ _).inv
  | _, _, Hom.comp g h => projectMapAux g ≫ projectMapAux h
  | _, _, Hom.whiskerLeft X p => projectObj f X ◁ projectMapAux p
  | _, _, Hom.whiskerRight p X => projectMapAux p ▷ projectObj f X
  | _, _, Hom.tensor g h => projectMapAux g ⊗ₘ projectMapAux h

set_option backward.isDefEq.respectTransparency false in
/-- Equivalent formal morphisms are sent to the same morphism. -/
theorem projectMapAux_sound {X Y : F C} {g h : X ⟶ᵐ Y} (hgh : HomEquiv g h) :
    projectMapAux f φ g = projectMapAux f φ h := by
  induction hgh with
  | refl => rfl
  | symm _ _ _ hfg' => exact hfg'.symm
  | trans _ _ hfg hgh => exact hfg.trans hgh
  | comp _ _ hf hg => dsimp only [projectMapAux]; rw [hf, hg]
  | whiskerLeft _ _ _ _ hf => dsimp only [projectMapAux, projectObj]; rw [hf]
  | whiskerRight _ _ _ _ hf => dsimp only [projectMapAux, projectObj]; rw [hf]
  | tensor _ _ hfg hfg' => dsimp only [projectMapAux]; rw [hfg, hfg']
  | tensorHom_def _ _ =>
      dsimp only [projectMapAux, projectObj]; rw [MonoidalCategory.tensorHom_def]
  | comp_id => dsimp only [projectMapAux]; rw [Category.comp_id]
  | id_comp => dsimp only [projectMapAux]; rw [Category.id_comp]
  | assoc => dsimp only [projectMapAux]; rw [Category.assoc]
  | id_tensorHom_id => dsimp only [projectMapAux]; rw [MonoidalCategory.id_tensorHom_id]; rfl
  | tensorHom_comp_tensorHom =>
    dsimp only [projectMapAux]; rw [MonoidalCategory.tensorHom_comp_tensorHom]
  | whiskerLeft_id =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.whiskerLeft_id]
  | id_whiskerRight =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.id_whiskerRight]
  | α_hom_inv => dsimp only [projectMapAux]; rw [Iso.hom_inv_id]
  | α_inv_hom => dsimp only [projectMapAux]; rw [Iso.inv_hom_id]
  | associator_naturality =>
      dsimp only [projectMapAux]; rw [MonoidalCategory.associator_naturality]
  | ρ_hom_inv => dsimp only [projectMapAux]; rw [Iso.hom_inv_id]
  | ρ_inv_hom => dsimp only [projectMapAux]; rw [Iso.inv_hom_id]
  | ρ_naturality =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.rightUnitor_naturality]
  | l_hom_inv => dsimp only [projectMapAux]; rw [Iso.hom_inv_id]
  | l_inv_hom => dsimp only [projectMapAux]; rw [Iso.inv_hom_id]
  | l_naturality =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.leftUnitor_naturality]
  | pentagon =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.pentagon]
  | triangle =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.triangle]


/-- Auxiliary definition for `FreeMonoidalCategory.On.project`. -/
def projectMap (X Y : On V) : (X ⟶ Y) → (projectObj f X.as ⟶ projectObj f Y.as) :=
  Quotient.lift (projectMapAux f φ) fun _ _ h ↦ projectMapAux_sound f φ h

/-- The universal property of the free monoidal category on generators: a
function from `C` to a monoidal category `D` and a morphism of `D` for each
generator give a monoidal functor to `D`. -/
def project : On V ⥤ D where
  obj X := projectObj f X.as
  map := projectMap f φ _ _
  map_comp := by rintro _ _ _ ⟨_⟩ ⟨_⟩; rfl

@[simp] theorem project_obj (X : On V) : (project f φ).obj X = projectObj f X.as := rfl

/-- The functor of the universal property sends a generator where it is told. -/
@[simp] theorem project_map_of {X Y : F C} (g : V X Y) : (project f φ).map (of g) = φ g := rfl

theorem project_map_tensorHom {W X Y Z : On V} (g : W ⟶ Y) (h : X ⟶ Z) :
    (project f φ).map (g ⊗ₘ h) = (project f φ).map g ⊗ₘ (project f φ).map h := by
  induction g using Quotient.inductionOn
  induction h using Quotient.inductionOn
  rfl

theorem project_map_whiskerLeft (X : On V) {Y Z : On V} (g : Y ⟶ Z) :
    (project f φ).map (X ◁ g) = projectObj f X.as ◁ (project f φ).map g := by
  induction g using Quotient.inductionOn
  rfl

theorem project_map_whiskerRight {X Y : On V} (g : X ⟶ Y) (Z : On V) :
    (project f φ).map (g ▷ Z) = (project f φ).map g ▷ projectObj f Z.as := by
  induction g using Quotient.inductionOn
  rfl

set_option backward.isDefEq.respectTransparency false in
instance : (project f φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f _ => by
        induction f using Quotient.recOn
        all_goals aesop
      μIso_hom_natural_right := fun _ f => by
        induction f using Quotient.recOn
        all_goals aesop }

end Functor

end On

end FreeMonoidalCategory

end CategoryTheory
