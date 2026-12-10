import DisCoLean.ABC.MonoidalCategory
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Compiled categories are categories of Mathlib

A `Category` of `discopy.abc` is an `ExtrinsicCategory`: raw arrows with a
typing judgement, composed where they are typed and compared up to a
`Setoid`. It then presents the category of Mathlib `Extrinsic.Cat C1`, whose
morphisms from `A` to `B` are the arrows typed so, up to the relation.

A `MonoidalCategory` of `discopy.abc` whose objects have one colour makes
`Extrinsic.Cat C1` a monoidal category of Mathlib. It is strict: the
associator and the unitors are `eqToIso`, the laws of the objects being
equalities, and their naturality is the strict laws on raw arrows.
-/

namespace DisCoLean.ABC

universe u v

open CategoryTheory (ExtrinsicCategory eqToHom eqToIso eqToHom_refl eqToHom_trans)
open CategoryTheory.Extrinsic (Hom Cat)
open CategoryTheory.Extrinsic.Cat (homMk homMk_eq_iff homMk_comp_eqToHom)

variable {C0 : Type u} {C1 : Type v}

/-- A category of `discopy.abc` as an extrinsically typed category. -/
instance Category.toExtrinsicCategory [Category C0 C1] : ExtrinsicCategory C0 C1 where
  id := Category.id
  comp := Category.comp
  comp_congr := Category.comp_congruence
  id_comp f := (Category.unitality f).1
  comp_id f := Setoid.symm (Category.unitality f).2
  assoc := Category.associativity

namespace MonoidalCategory

open scoped CategoryTheory CategoryTheory.MonoidalCategory

variable [ColouredMonoid Unit C0] [OnTheNose C0] [OneColour C0] [MonoidalCategory Unit C0 C1]

/-- An object of the category presented, as a typed object. -/
abbrev ob (A : Cat C1) : Hom C0 () () := ⟨A.as, OneColour.typing A.as⟩

/-- The tensor of objects. -/
abbrev tensorObj (A B : Cat C1) : Cat C1 := ⟨(ColouredMonoid.tensor (ob A) (ob B)).val⟩

/-- The tensor of morphisms. -/
def tensorHom {A B C D : Cat C1} : (A ⟶ B) → (C ⟶ D) → (tensorObj A C ⟶ tensorObj B D) :=
  Quotient.map₂
    (PremonoidalCategory.tensor (A := ob A) (B := ob B) (C := ob C) (D := ob D))
    fun _ _ hf _ _ hg => PremonoidalCategory.tensor_congruence hf hg

instance : CategoryTheory.MonoidalCategoryStruct (Cat C1) where
  tensorObj := tensorObj
  tensorUnit := ⟨(ColouredMonoid.unit (C0 := C0) ()).val⟩
  tensorHom := tensorHom
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f X := tensorHom f (𝟙 X)
  associator A B C :=
    eqToIso (congrArg Cat.mk (ColouredMonoid.tensor_assoc (ob A) (ob B) (ob C)))
  leftUnitor A := eqToIso (congrArg Cat.mk (ColouredMonoid.unit_tensor (ob A)))
  rightUnitor A := eqToIso (congrArg Cat.mk (ColouredMonoid.tensor_unit (ob A)))

theorem tensorHom_homMk {A B C D : Hom C0 () ()} (f : Hom C1 A.val B.val)
    (g : Hom C1 C.val D.val) :
    homMk f ⊗ₘ homMk g = homMk (PremonoidalCategory.tensor f g) := rfl

/-- The tensor of two `eqToHom` is one. -/
theorem eqToHom_tensorHom_eqToHom {A B C D : Cat C1} (h : A = B) (k : C = D) :
    eqToHom h ⊗ₘ eqToHom k = eqToHom (by rw [h, k]) := by
  subst h k
  exact homMk_eq_iff.2 (PremonoidalCategory.tensor_unitality (ob A) (ob C))

theorem eqToHom_tensorHom_id {A B : Cat C1} (h : A = B) (C : Cat C1) :
    eqToHom h ⊗ₘ 𝟙 C = eqToHom (by rw [h]) :=
  eqToHom_tensorHom_eqToHom h rfl

theorem id_tensorHom_eqToHom (C : Cat C1) {A B : Cat C1} (h : A = B) :
    𝟙 C ⊗ₘ eqToHom h = eqToHom (by rw [h]) :=
  eqToHom_tensorHom_eqToHom rfl h

theorem associator_hom (A B C : Cat C1) : (α_ A B C).hom
    = eqToHom (congrArg Cat.mk (ColouredMonoid.tensor_assoc (ob A) (ob B) (ob C))) := rfl

theorem leftUnitor_hom (A : Cat C1) :
    (λ_ A).hom = eqToHom (congrArg Cat.mk (ColouredMonoid.unit_tensor (ob A))) := rfl

theorem rightUnitor_hom (A : Cat C1) :
    (ρ_ A).hom = eqToHom (congrArg Cat.mk (ColouredMonoid.tensor_unit (ob A))) := rfl

/-- A monoidal category of `discopy.abc` on one colour presents a monoidal
category of Mathlib, which is strict. -/
instance toMathlib : CategoryTheory.MonoidalCategory (Cat C1) :=
  .ofTensorHom
    (id_tensorHom_id := fun A B =>
      homMk_eq_iff.2 (PremonoidalCategory.tensor_unitality (ob A) (ob B)))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := by
      rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
      exact homMk_eq_iff.2 (MonoidalCategory.bifunctoriality
        (A := ob _) (B := ob _) (C := ob _) (D := ob _) (U := ob _) (V := ob _) f₁ f₂ g₁ g₂))
    (associator_naturality := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
      exact homMk_comp_eqToHom _ _ (ColouredMonoid.tensor_assoc _ _ _)
        (ColouredMonoid.tensor_assoc _ _ _) (PremonoidalCategory.tensor_associativity
          (A := ob _) (B := ob _) (C := ob _) (D := ob _) (U := ob _) (V := ob _) f g h))
    (leftUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact homMk_comp_eqToHom _ _ (ColouredMonoid.unit_tensor _) (ColouredMonoid.unit_tensor _)
        (PremonoidalCategory.tensor_unit (A := ob _) (B := ob _) f).1)
    (rightUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact homMk_comp_eqToHom _ _ (ColouredMonoid.tensor_unit _) (ColouredMonoid.tensor_unit _)
        (Setoid.symm (PremonoidalCategory.tensor_unit (A := ob _) (B := ob _) f).2))
    (pentagon := fun W X Y Z => by
      simp only [associator_hom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans])
    (triangle := fun X Y => by
      simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, eqToHom_tensorHom_id,
        id_tensorHom_eqToHom, eqToHom_trans])

end MonoidalCategory

end DisCoLean.ABC
