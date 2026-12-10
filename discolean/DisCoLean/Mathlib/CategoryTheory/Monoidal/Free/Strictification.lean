/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Monoidal
public import DisCoLean.Mathlib.CategoryTheory.Monoidal.Free.Generators
public import DisCoLean.Mathlib.CategoryTheory.Quotient.Monoidal

/-!
# Strictification of the free monoidal category on generators

The objects of `FreeMonoidalCategory.On V` are formal: `(x ⊗ y) ⊗ z` and
`x ⊗ (y ⊗ z)` differ, and are isomorphic. Each has a word, an element of the
free monoid, and Mac Lane's coherence theorem, which Mathlib proves as
`FreeMonoidalCategory.subsingleton_hom`, gives exactly one morphism of
structure between two objects with the same word, `can`. The morphisms
between the objects `ty A` of words, with the tensor conjugated by `can`, then
form a strict monoidal category on the free monoid, `On.Strict V`, in which
every morphism of `On V` appears up to `can`.

## Main definitions

* `FreeMonoidalCategory.word`: the word of a formal object.
* `FreeMonoidalCategory.ty`: the formal object of a word, tensored from the
  right, `x ⊗ (y ⊗ (z ⊗ 𝟙))`.
* `FreeMonoidalCategory.can`: the morphism between two formal objects with
  the same word.
* `On.inclusion`: the functor from `FreeMonoidalCategory C`, i.e. the
  morphisms of structure of `On V`.
* `On.Strict V`: the morphisms of `On V` between the formal objects of words,
  as the raw arrows of a strict monoidal category.

## Main statements

* `On.Strict.category`: `On.Strict V` is a strict monoidal category, its laws
  holding on the nose.
* `On.Strict.quotient`: it is one up to any relation on the morphisms of
  `On V` that is stable under whiskering.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace FreeMonoidalCategory

variable {C : Type u}

local notation "F" => FreeMonoidalCategory

/-- The word of a formal object: its generators, from left to right. -/
def word : F C → FreeMonoid C
  | .of x => FreeMonoid.of x
  | .unit => 1
  | .tensor X Y => word X * word Y

@[simp] theorem word_of (x : C) : word (of x) = FreeMonoid.of x := rfl

@[simp] theorem word_tensor (X Y : F C) : word (X ⊗ Y) = word X * word Y := rfl

@[simp] theorem word_unit : word (𝟙_ (F C)) = 1 := rfl

/-- The formal object of a word, tensored from the right:
`x ⊗ (y ⊗ (z ⊗ 𝟙))`. -/
def ty (A : FreeMonoid C) : F C := A.toList.foldr (fun x X => (of x).tensor X) unit

theorem ty_one : ty (1 : FreeMonoid C) = 𝟙_ (F C) := rfl

theorem ty_of_mul (x : C) (A : FreeMonoid C) :
    ty (FreeMonoid.of x * A) = of x ⊗ ty A := rfl

@[simp] theorem word_ty (A : FreeMonoid C) : word (ty A) = A := by
  induction A using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul x A ih => rw [ty_of_mul, word_tensor, ih, word_of]

/-- Normalising a formal object appends its word. -/
theorem normalizeObj_eq (X : F C) (n : NormalMonoidalObject C) :
    normalizeObj X n = (word X).toList.foldl NormalMonoidalObject.tensor n := by
  induction X generalizing n with
  | of x => rfl
  | unit => rfl
  | tensor X Y ihX ihY =>
    rw [normalizeObj, ihX, ihY, word, FreeMonoid.toList_mul, List.foldl_append]

/-- The morphism between two formal objects with the same word: each is
isomorphic to its normal form, and the normal form is that of the word. -/
def can {X Y : F C} (h : word X = word Y) : X ⟶ Y :=
  (fullNormalizeIso C).hom.app X ≫
    eqToHom (congrArg (fun n => inclusion.obj ⟨n⟩)
      (by rw [normalizeObj_eq, normalizeObj_eq, h] :
        normalizeObj X .unit = normalizeObj Y .unit)) ≫
    (fullNormalizeIso C).inv.app Y

/-- A morphism of structure keeps the word. -/
theorem word_eq_of_hom {X Y : F C} (f : X ⟶ Y) : word X = word Y := by
  induction f using Hom.inductionOn with
  | comp _ _ ih ih' => exact ih.trans ih'
  | whiskerLeft X _ ih => rw [word_tensor, word_tensor, ih]
  | whiskerRight _ Z ih => rw [word_tensor, word_tensor, ih]
  | _ => simp [mul_assoc]

/-- Mac Lane's coherence theorem: a morphism of structure is the canonical
one. -/
theorem eq_can {X Y : F C} (f : X ⟶ Y) (h : word X = word Y) : f = can h :=
  Subsingleton.elim _ _

namespace On

variable {V : F C → F C → Type v}

/-- A formal morphism of structure, as one on any generators. -/
def Hom.ofFree : ∀ {X Y : F C}, FreeMonoidalCategory.Hom X Y → Hom V X Y
  | _, _, .id X => .id X
  | _, _, .α_hom X Y Z => .α_hom X Y Z
  | _, _, .α_inv X Y Z => .α_inv X Y Z
  | _, _, .l_hom X => .l_hom X
  | _, _, .l_inv X => .l_inv X
  | _, _, .ρ_hom X => .ρ_hom X
  | _, _, .ρ_inv X => .ρ_inv X
  | _, _, .comp f g => .comp (ofFree f) (ofFree g)
  | _, _, .whiskerLeft X f => .whiskerLeft X (ofFree f)
  | _, _, .whiskerRight f Y => .whiskerRight (ofFree f) Y
  | _, _, .tensor f g => .tensor (ofFree f) (ofFree g)

/-- Each relation of `FreeMonoidalCategory C` is one of `On V`. -/
theorem HomEquiv.ofFree {X Y : F C} {f g : FreeMonoidalCategory.Hom X Y}
    (h : FreeMonoidalCategory.HomEquiv f g) :
    HomEquiv (Hom.ofFree (V := V) f) (Hom.ofFree g) := by
  induction h with
  | refl f => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | whiskerLeft X _ _ _ ih => exact .whiskerLeft X _ _ ih
  | whiskerRight _ _ Y _ ih => exact .whiskerRight _ _ Y ih
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | tensorHom_def f g => exact .tensorHom_def _ _
  | comp_id => exact .comp_id _
  | id_comp => exact .id_comp _
  | assoc => exact .assoc _ _ _
  | id_tensorHom_id => exact .id_tensorHom_id
  | tensorHom_comp_tensorHom => exact .tensorHom_comp_tensorHom _ _ _ _
  | whiskerLeft_id => exact .whiskerLeft_id _ _
  | id_whiskerRight => exact .id_whiskerRight _ _
  | α_hom_inv => exact .α_hom_inv
  | α_inv_hom => exact .α_inv_hom
  | associator_naturality => exact .associator_naturality _ _ _
  | ρ_hom_inv => exact .ρ_hom_inv
  | ρ_inv_hom => exact .ρ_inv_hom
  | ρ_naturality => exact .ρ_naturality _
  | l_hom_inv => exact .l_hom_inv
  | l_inv_hom => exact .l_inv_hom
  | l_naturality => exact .l_naturality _
  | pentagon => exact .pentagon
  | triangle => exact .triangle

variable (V) in
/-- The functor from the free monoidal category on objects: the morphisms of
structure of the free monoidal category on generators. -/
def inclusion : F C ⥤ On V where
  obj X := ⟨X⟩
  map := Quotient.map Hom.ofFree fun _ _ h => HomEquiv.ofFree h
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩; rfl

@[simp] theorem inclusion_obj (X : F C) : (inclusion V).obj X = ⟨X⟩ := rfl

theorem inclusion_map_whiskerLeft (X : F C) {Y Z : F C} (f : Y ⟶ Z) :
    (inclusion V).map (X ◁ f) = (⟨X⟩ : On V) ◁ (inclusion V).map f := by
  induction f using Quotient.inductionOn
  rfl

theorem inclusion_map_whiskerRight {X Y : F C} (f : X ⟶ Y) (Z : F C) :
    (inclusion V).map (f ▷ Z) = (inclusion V).map f ▷ (⟨Z⟩ : On V) := by
  induction f using Quotient.inductionOn
  rfl

theorem inclusion_map_tensorHom {W X Y Z : F C} (f : W ⟶ Y) (g : X ⟶ Z) :
    (inclusion V).map (f ⊗ₘ g) = (inclusion V).map f ⊗ₘ (inclusion V).map g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-! ### The canonical morphisms -/

/-- The morphism of structure between two objects with the same word. -/
def can {X Y : On V} (h : word X.as = word Y.as) : X ⟶ Y :=
  (inclusion V).map (FreeMonoidalCategory.can h)

/-- A morphism of structure is the canonical one. -/
theorem inclusion_map_eq_can {X Y : F C} (f : X ⟶ Y) (h : word X = word Y) :
    (inclusion V).map f = can (X := ⟨X⟩) (Y := ⟨Y⟩) h :=
  congrArg _ (eq_can f h)

@[simp] theorem can_self {X : On V} (h : word X.as = word X.as) : can h = 𝟙 X :=
  (inclusion_map_eq_can (𝟙 X.as) h).symm.trans ((inclusion V).map_id _)

@[reassoc (attr := simp)]
theorem can_comp_can {X Y Z : On V} (h : word X.as = word Y.as) (h' : word Y.as = word Z.as) :
    can h ≫ can h' = can (h.trans h') :=
  ((inclusion V).map_comp _ _).symm.trans (inclusion_map_eq_can _ _)

@[simp] theorem can_tensorHom_can {W X Y Z : On V} (h : word W.as = word Y.as)
    (h' : word X.as = word Z.as) :
    can h ⊗ₘ can h' = can (X := W ⊗ X) (Y := Y ⊗ Z) (by simp [h, h']) :=
  (inclusion_map_tensorHom _ _).symm.trans (inclusion_map_eq_can _ _)

@[simp] theorem whiskerLeft_can (X : On V) {Y Z : On V} (h : word Y.as = word Z.as) :
    X ◁ can h = can (X := X ⊗ Y) (Y := X ⊗ Z) (by simp [h]) :=
  (inclusion_map_whiskerLeft _ _).symm.trans (inclusion_map_eq_can _ _)

@[simp] theorem can_whiskerRight {X Y : On V} (h : word X.as = word Y.as) (Z : On V) :
    can h ▷ Z = can (X := X ⊗ Z) (Y := Y ⊗ Z) (by simp [h]) :=
  (inclusion_map_whiskerRight _ _).symm.trans (inclusion_map_eq_can _ _)

theorem associator_hom_eq_can (X Y Z : On V) :
    (α_ X Y Z).hom = can (by simp [mul_assoc]) :=
  inclusion_map_eq_can (α_ X.as Y.as Z.as).hom _

theorem associator_inv_eq_can (X Y Z : On V) :
    (α_ X Y Z).inv = can (by simp [mul_assoc]) :=
  inclusion_map_eq_can (α_ X.as Y.as Z.as).inv _

theorem leftUnitor_hom_eq_can (X : On V) : (λ_ X).hom = can (by simp) :=
  inclusion_map_eq_can (λ_ X.as).hom _

theorem leftUnitor_inv_eq_can (X : On V) : (λ_ X).inv = can (by simp) :=
  inclusion_map_eq_can (λ_ X.as).inv _

theorem rightUnitor_hom_eq_can (X : On V) : (ρ_ X).hom = can (by simp) :=
  inclusion_map_eq_can (ρ_ X.as).hom _

theorem rightUnitor_inv_eq_can (X : On V) : (ρ_ X).inv = can (by simp) :=
  inclusion_map_eq_can (ρ_ X.as).inv _

theorem eqToHom_eq_can {X Y : On V} (h : X = Y) : eqToHom h = can (by rw [h]) := by
  subst h
  rw [can_self, eqToHom_refl]

/-- A conjugate by `can` determines the morphism. -/
theorem conj_can_injective {X X' Y Y' : On V} (h : word X'.as = word X.as)
    (h' : word Y.as = word Y'.as) {f g : X ⟶ Y} (e : can h ≫ f ≫ can h' = can h ≫ g ≫ can h') :
    f = g := by
  have := congrArg (can h.symm ≫ · ≫ can h'.symm) e
  simpa using this

/-- A conjugate by `can` of a conjugate by `can` is one. -/
theorem conj_can_conj_can {X X' X'' Y Y' Y'' : On V} (f : X ⟶ Y) (h₁ : word X''.as = word X'.as)
    (h₂ : word X'.as = word X.as) (h₃ : word Y.as = word Y'.as) (h₄ : word Y'.as = word Y''.as) :
    can h₁ ≫ (can h₂ ≫ f ≫ can h₃) ≫ can h₄ = can (h₁.trans h₂) ≫ f ≫ can (h₃.trans h₄) := by
  simp

/-- The tensor of two conjugates by `can` is a conjugate of the tensor. -/
theorem conj_tensorHom_conj {W W' X X' Y Y' Z Z' : On V} (f : W ⟶ Y) (g : X ⟶ Z)
    (hW : word W'.as = word W.as) (hY : word Y.as = word Y'.as) (hX : word X'.as = word X.as)
    (hZ : word Z.as = word Z'.as) :
    (can hW ≫ f ≫ can hY) ⊗ₘ (can hX ≫ g ≫ can hZ) =
      can (X := W' ⊗ X') (by simp [hW, hX]) ≫ (f ⊗ₘ g) ≫
        can (Y := Y' ⊗ Z') (by simp [hY, hZ]) := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, can_tensorHom_can,
    can_tensorHom_can]

theorem conj_tensorHom {W W' X Y Y' Z : On V} (f : W ⟶ Y) (g : X ⟶ Z)
    (hW : word W'.as = word W.as) (hY : word Y.as = word Y'.as) :
    (can hW ≫ f ≫ can hY) ⊗ₘ g =
      can (X := W' ⊗ X) (by simp [hW]) ≫ (f ⊗ₘ g) ≫ can (Y := Y' ⊗ Z) (by simp [hY]) := by
  simpa using conj_tensorHom_conj f g hW hY rfl rfl

theorem tensorHom_conj {W X X' Y Z Z' : On V} (f : W ⟶ Y) (g : X ⟶ Z)
    (hX : word X'.as = word X.as) (hZ : word Z.as = word Z'.as) :
    f ⊗ₘ (can hX ≫ g ≫ can hZ) =
      can (X := W ⊗ X') (by simp [hX]) ≫ (f ⊗ₘ g) ≫ can (Y := Y ⊗ Z') (by simp [hZ]) := by
  simpa using conj_tensorHom_conj f g rfl rfl hX hZ

/-- The associativity of the tensor of morphisms, up to `can`. -/
theorem tensorHom_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : On V} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    (f₁ ⊗ₘ f₂) ⊗ₘ f₃ =
      can (by simp [mul_assoc]) ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ can (by simp [mul_assoc]) := by
  rw [← associator_hom_eq_can, ← associator_inv_eq_can, ← associator_naturality_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Tensoring on the left by the identity of an object with the empty word,
up to `can`. -/
theorem whiskerLeft_eq_conj (X : On V) (hX : word X.as = 1) {Y Z : On V} (f : Y ⟶ Z) :
    X ◁ f = can (X := X ⊗ Y) (by simp [hX]) ≫ f ≫ can (Y := X ⊗ Z) (by simp [hX]) := by
  have h : 𝟙 X = can (Y := 𝟙_ (On V)) (by simpa using hX) ≫ 𝟙 _ ≫
      can (X := 𝟙_ (On V)) (by simpa using hX.symm) := by simp
  rw [← id_tensorHom, h, conj_tensorHom, id_tensorHom, id_whiskerLeft, leftUnitor_hom_eq_can,
    leftUnitor_inv_eq_can]
  simp

/-- Tensoring on the right by the identity of an object with the empty word,
up to `can`. -/
theorem whiskerRight_eq_conj {X Y : On V} (f : X ⟶ Y) (Z : On V) (hZ : word Z.as = 1) :
    f ▷ Z = can (X := X ⊗ Z) (by simp [hZ]) ≫ f ≫ can (Y := Y ⊗ Z) (by simp [hZ]) := by
  have h : 𝟙 Z = can (Y := 𝟙_ (On V)) (by simpa using hZ) ≫ 𝟙 _ ≫
      can (X := 𝟙_ (On V)) (by simpa using hZ.symm) := by simp
  rw [← tensorHom_id, h, tensorHom_conj, tensorHom_id, whiskerRight_id, rightUnitor_hom_eq_can,
    rightUnitor_inv_eq_can]
  simp

/-- A functor to a strict monoidal category sends the morphisms of structure
to `eqToHom`. -/
theorem project_map_inclusion_map {Ob : Type*} {Ar : Type*} [Monoid Ob]
    [ExtrinsicMonoidalCategory Ob Ar] (f : C → Extrinsic.Cat Ar)
    (φ : ∀ {X Y : F C}, V X Y → (projectObj f X ⟶ projectObj f Y)) {X Y : F C} (g : X ⟶ Y) :
    ∃ h : projectObj f X = projectObj f Y,
      (project f φ).map ((inclusion V).map g) = eqToHom h := by
  induction g using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact ⟨rfl, (project f φ).map_id _⟩
  | α_hom X Y Z => exact ⟨Extrinsic.Cat.ext (mul_assoc _ _ _), rfl⟩
  | α_inv X Y Z => exact ⟨(Extrinsic.Cat.ext (mul_assoc _ _ _)).symm, rfl⟩
  | l_hom X => exact ⟨Extrinsic.Cat.ext (one_mul _), rfl⟩
  | l_inv X => exact ⟨(Extrinsic.Cat.ext (one_mul _)).symm, rfl⟩
  | ρ_hom X => exact ⟨Extrinsic.Cat.ext (mul_one _), rfl⟩
  | ρ_inv X => exact ⟨(Extrinsic.Cat.ext (mul_one _)).symm, rfl⟩
  | comp g g' ih ih' =>
    obtain ⟨h, e⟩ := ih
    obtain ⟨h', e'⟩ := ih'
    refine ⟨h.trans h', ?_⟩
    rw [Functor.map_comp, Functor.map_comp, e, e']
    exact eqToHom_trans h h'
  | whiskerLeft X g ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨congrArg (projectObj f X ⊗ ·) h, ?_⟩
    rw [inclusion_map_whiskerLeft]
    exact (project_map_whiskerLeft f φ ⟨X⟩ _).trans
      ((congrArg (projectObj f X ◁ ·) e).trans (whiskerLeft_eqToHom _ h))
  | whiskerRight g Z ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨congrArg (· ⊗ projectObj f Z) h, ?_⟩
    rw [inclusion_map_whiskerRight]
    exact (project_map_whiskerRight f φ _ ⟨Z⟩).trans
      ((congrArg (· ▷ projectObj f Z) e).trans (eqToHom_whiskerRight h _))

/-- A functor to a strict monoidal category sends `can` to `eqToHom`. -/
theorem project_map_can {Ob : Type*} {Ar : Type*} [Monoid Ob]
    [ExtrinsicMonoidalCategory Ob Ar] (f : C → Extrinsic.Cat Ar)
    (φ : ∀ {X Y : F C}, V X Y → (projectObj f X ⟶ projectObj f Y)) {X Y : On V}
    (h : word X.as = word Y.as) :
    ∃ e : projectObj f X.as = projectObj f Y.as, (project f φ).map (can h) = eqToHom e :=
  project_map_inclusion_map f φ _

/-! ### The strict monoidal category on words -/

variable (V) in
/-- A morphism of `On V` between the formal objects of two words: the raw
arrows of its strictification. -/
structure Strict where
  /-- The word of the domain. -/
  dom : FreeMonoid C
  /-- The word of the codomain. -/
  cod : FreeMonoid C
  /-- The morphism. -/
  hom : (⟨ty dom⟩ : On V) ⟶ ⟨ty cod⟩

namespace Strict

instance quiver : ExtrinsicQuiver (FreeMonoid C) (Strict V) := ⟨fun f A B => f.dom = A ∧ f.cod = B⟩

variable {A B A' B' D E : FreeMonoid C}

/-- A morphism between the formal objects of two words, as a typed arrow. -/
def homMk (m : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩) : Extrinsic.Hom (Strict V) A B := ⟨⟨A, B, m⟩, rfl, rfl⟩

/-- The morphism of a typed arrow. -/
def homOf (f : Extrinsic.Hom (Strict V) A B) : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩ :=
  can (by rw [f.property.1]) ≫ f.val.hom ≫ can (by rw [f.property.2])

@[simp] theorem homMk_val_dom (m : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩) : (homMk m).val.dom = A := rfl

@[simp] theorem homMk_val_cod (m : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩) : (homMk m).val.cod = B := rfl

@[simp] theorem homMk_val_hom (m : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩) : (homMk m).val.hom = m := rfl

@[simp] theorem homOf_homMk (m : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩) : homOf (homMk m) = m := by
  dsimp only [homOf, homMk]
  simp

@[simp] theorem homMk_homOf (f : Extrinsic.Hom (Strict V) A B) : homMk (homOf f) = f := by
  obtain ⟨⟨_, _, m⟩, rfl, rfl⟩ := f
  exact congrArg homMk (homOf_homMk m)

/-- Morphisms between the formal objects of equal words are the same raw
arrow when they are equal up to `can`. -/
theorem homMk_val_eq {m : (⟨ty A⟩ : On V) ⟶ ⟨ty B⟩} {n : (⟨ty A'⟩ : On V) ⟶ ⟨ty B'⟩}
    (hA : A = A') (hB : B = B') (h : m = can (by rw [hA]) ≫ n ≫ can (by rw [hB])) :
    (homMk m).val = (homMk n).val := by
  subst hA hB
  simp only [can_self, Category.comp_id, Category.id_comp] at h
  rw [h]

/-- Typed arrows are the same raw arrow when their morphisms are equal. -/
theorem val_eq {f g : Extrinsic.Hom (Strict V) A B} (h : homOf f = homOf g) : f.val = g.val := by
  rw [← homMk_homOf f, ← homMk_homOf g, h]

/-- The identity of the formal object of a word. -/
protected def id (A : FreeMonoid C) : Extrinsic.Hom (Strict V) A A := homMk (𝟙 _)

/-- Composition is that of `On V`. -/
protected def comp (f : Extrinsic.Hom (Strict V) A B) (g : Extrinsic.Hom (Strict V) B D) :
    Extrinsic.Hom (Strict V) A D :=
  homMk (homOf f ≫ homOf g)

/-- The tensor is that of `On V`, between the formal objects of the products
of the words. -/
protected def tensor (f : Extrinsic.Hom (Strict V) A B) (g : Extrinsic.Hom (Strict V) D E) :
    Extrinsic.Hom (Strict V) (A * D) (B * E) :=
  homMk (can (X := ⟨ty (A * D)⟩) (Y := (⟨ty A⟩ : On V) ⊗ ⟨ty D⟩) (by simp) ≫
    (homOf f ⊗ₘ homOf g) ≫ can (X := (⟨ty B⟩ : On V) ⊗ ⟨ty E⟩) (Y := ⟨ty (B * E)⟩) (by simp))

/-- The strictification of the free monoidal category on generators: its
morphisms between the formal objects of words are a strict monoidal category
on the free monoid, each law holding on the nose. -/
instance category : ExtrinsicMonoidalCategory (FreeMonoid C) (Strict V) where
  r := Eq
  iseqv := eq_equivalence
  id := Strict.id
  comp := Strict.comp
  comp_congr h h' := by
    obtain rfl := Subtype.ext h
    obtain rfl := Subtype.ext h'
    rfl
  id_comp f := val_eq (by simp [Strict.comp, Strict.id])
  comp_id f := val_eq (by simp [Strict.comp, Strict.id])
  assoc f g h := val_eq (by simp [Strict.comp])
  tensor := Strict.tensor
  tensor_congr h h' := by
    obtain rfl := Subtype.ext h
    obtain rfl := Subtype.ext h'
    rfl
  tensor_id A B := val_eq (by simp [Strict.tensor, Strict.id])
  tensor_comp f g h k := val_eq (by simp [Strict.tensor, Strict.comp])
  tensor_assoc f g h := homMk_val_eq (mul_assoc _ _ _) (mul_assoc _ _ _) (by
    simp [Strict.tensor, conj_tensorHom, tensorHom_conj, associator_hom_eq_can,
      associator_inv_eq_can])
  one_tensor f := by
    rw [← homMk_homOf f]
    exact homMk_val_eq (one_mul _) (one_mul _) (by
      simp [Strict.id, whiskerLeft_eq_conj (⟨ty 1⟩ : On V) (word_ty 1)])
  tensor_one f := by
    rw [← homMk_homOf f]
    exact homMk_val_eq (mul_one _) (mul_one _) (by
      simp [Strict.id, whiskerRight_eq_conj _ (⟨ty 1⟩ : On V) (word_ty 1)])

/-! ### Up to a relation on the morphisms of `On V` -/

variable (r : HomRel (On V))

/-- A raw arrow, with its morphism in the quotient of `On V` by `r`. -/
def toQuotient (f : Strict V) :
    Σ A B : FreeMonoid C, ((⟨⟨ty A⟩⟩ : Quotient r) ⟶ ⟨⟨ty B⟩⟩) :=
  ⟨f.dom, f.cod, (Quotient.functor r).map f.hom⟩

variable {r} in
/-- Typed arrows are related when their morphisms are equal in the quotient. -/
theorem toQuotient_eq_iff {f g : Extrinsic.Hom (Strict V) A B} :
    toQuotient r f.val = toQuotient r g.val ↔
      (Quotient.functor r).map (homOf f) = (Quotient.functor r).map (homOf g) := by
  obtain ⟨m, rfl⟩ : ∃ m, f = homMk m := ⟨_, (homMk_homOf f).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, g = homMk n := ⟨_, (homMk_homOf g).symm⟩
  simp [toQuotient]

variable [HomRel.IsStableUnderWhiskering r]

/-- The strictification, up to a relation on the morphisms of `On V` that is
stable under whiskering: the same raw arrows and operations, related when
their morphisms are equal in the quotient. -/
@[reducible] def quotient : ExtrinsicMonoidalCategory (FreeMonoid C) (Strict V) where
  toExtrinsicQuiver := quiver
  toSetoid := ⟨fun f g => toQuotient r f = toQuotient r g, fun _ => rfl, Eq.symm, Eq.trans⟩
  id := Strict.id
  comp := Strict.comp
  comp_congr h h' := toQuotient_eq_iff.2 (by
    simp [Strict.comp, toQuotient_eq_iff.1 h, toQuotient_eq_iff.1 h'])
  id_comp f := congrArg (toQuotient r) (category.id_comp f)
  comp_id f := congrArg (toQuotient r) (category.comp_id f)
  assoc f g h := congrArg (toQuotient r) (category.assoc f g h)
  tensor := Strict.tensor
  tensor_congr h h' := toQuotient_eq_iff.2 (by
    simp [Strict.tensor, Quotient.functor_map_tensorHom, toQuotient_eq_iff.1 h,
      toQuotient_eq_iff.1 h'])
  tensor_id A B := congrArg (toQuotient r) (category.tensor_id A B)
  tensor_comp f g h k := congrArg (toQuotient r) (category.tensor_comp f g h k)
  tensor_assoc f g h := congrArg (toQuotient r) (category.tensor_assoc f g h)
  one_tensor f := congrArg (toQuotient r) (category.one_tensor f)
  tensor_one f := congrArg (toQuotient r) (category.tensor_one f)

end Strict

end On

end FreeMonoidalCategory

end CategoryTheory
