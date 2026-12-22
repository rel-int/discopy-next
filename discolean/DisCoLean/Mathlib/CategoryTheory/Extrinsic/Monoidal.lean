module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Monoidal.Category
public import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Basic

/-!
# Extrinsically typed strict monoidal categories

The objects form a monoid, the tensor of typed arrows is typed by their
products and the laws of a strict premonoidal category, and of a strict
monoidal one with the interchange law, hold up to the chosen relation. A law between arrows of the same boundary, e.g. the interchange
law, is stated on `Hom`s. A strict law is stated on raw arrows:
`(f ⊗ g) ⊗ h ≈ f ⊗ (g ⊗ h)` needs no transport along `mul_assoc`, since both
sides are raw arrows.

## Main statements

* `Extrinsic.Cat.monoidalCategory`: the category presented is a monoidal
  category of Mathlib whose associator and unitors are `eqToIso`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Extrinsic

/-- A strict premonoidal category presented by raw arrows: a tensor of typed
arrows, typed by their products, where whiskering by an object is a functor
and the tensor of two arrows is the first whiskered then the second. Two
arrows side by side need not commute: `ExtrinsicMonoidalCategory` adds it. -/
class ExtrinsicPremonoidalCategory (Ob : outParam (Type u)) (Ar : Type v) [Monoid Ob] extends
    ExtrinsicCategory Ob Ar where
  /-- The tensor of typed arrows. -/
  tensor {A B C D : Ob} : Hom Ar A B → Hom Ar C D → Hom Ar (A * C) (B * D)
  tensor_congr {A B C D : Ob} {f f' : Hom Ar A B} {g g' : Hom Ar C D} :
    f ≈ f' → g ≈ g' → tensor f g ≈ tensor f' g'
  tensor_id (A B : Ob) : tensor (id A) (id B) ≈ id (A * B)
  /-- Whiskering on the left is a functor. -/
  left_whiskering (X : Ob) {A B C : Ob} (f : Hom Ar A B) (g : Hom Ar B C) :
    tensor (id X) (comp f g) ≈ comp (tensor (id X) f) (tensor (id X) g)
  /-- Whiskering on the right is a functor. -/
  right_whiskering {A B C : Ob} (f : Hom Ar A B) (g : Hom Ar B C) (X : Ob) :
    tensor (comp f g) (id X) ≈ comp (tensor f (id X)) (tensor g (id X))
  /-- The tensor of two arrows is the first whiskered, then the second. -/
  tensor_whiskering {A B C D : Ob} (f : Hom Ar A B) (g : Hom Ar C D) :
    tensor f g ≈ comp (tensor f (id C)) (tensor (id B) g)
  /-- The strict laws change the boundary, by an equality of objects that is
  not `rfl`: they are stated on raw arrows, with no transport. -/
  tensor_assoc {A B C D E F : Ob} (f : Hom Ar A B) (g : Hom Ar C D) (h : Hom Ar E F) :
    (tensor (tensor f g) h).val ≈ (tensor f (tensor g h)).val
  one_tensor {A B : Ob} (f : Hom Ar A B) : (tensor (id 1) f).val ≈ f.val
  tensor_one {A B : Ob} (f : Hom Ar A B) : (tensor f (id 1)).val ≈ f.val

/-- A strict monoidal category presented by raw arrows: a premonoidal one
whose tensor is bifunctorial, from which whiskering is a functor. -/
class ExtrinsicMonoidalCategory (Ob : outParam (Type u)) (Ar : Type v) [Monoid Ob] extends
    ExtrinsicPremonoidalCategory Ob Ar where
  /-- Bifunctoriality, i.e. the interchange law. -/
  tensor_comp {A B C A' B' C' : Ob} (f : Hom Ar A B) (g : Hom Ar B C)
      (h : Hom Ar A' B') (k : Hom Ar B' C') :
    tensor (comp f g) (comp h k) ≈ comp (tensor f h) (tensor g k)
  left_whiskering := fun X {_ _ _} f g => Setoid.trans
    (tensor_congr (Setoid.symm (ExtrinsicCategory.id_comp (id X))) (Setoid.refl _))
    (tensor_comp _ _ f g)
  right_whiskering := fun {_ _ _} f g X => Setoid.trans
    (tensor_congr (Setoid.refl _) (Setoid.symm (ExtrinsicCategory.id_comp (id X))))
    (tensor_comp f g _ _)
  tensor_whiskering := fun {_ _ _ _} f g => Setoid.trans
    (tensor_congr (Setoid.symm (ExtrinsicCategory.comp_id f))
      (Setoid.symm (ExtrinsicCategory.id_comp g)))
    (tensor_comp f _ _ g)

/-- The tensor of morphisms that are equal up to equalities of objects. -/
theorem MonoidalCategory.heq_tensorHom {C : Type*} [Category* C] [MonoidalCategory C]
    {W X Y Z W' X' Y' Z' : C} (hW : W = W') (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : W ⟶ Y} {f' : W' ⟶ Y'} {g : X ⟶ Z} {g' : X' ⟶ Z'} (hf : f ≍ f') (hg : g ≍ g') :
    MonoidalCategoryStruct.tensorHom f g ≍ MonoidalCategoryStruct.tensorHom f' g' := by
  subst hW hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

namespace Extrinsic

section cast

open ExtrinsicPremonoidalCategory

variable {Ob : Type u} {Ar : Type v} [Monoid Ob] [ExtrinsicPremonoidalCategory Ob Ar]
  {A B C D A' B' C' D' : Ob}

/-- The tensor does not see how its arguments are typed. -/
theorem tensor_cast_val (f : Hom Ar A B) (g : Hom Ar C D) (hA : A = A') (hB : B = B')
    (hC : C = C') (hD : D = D') :
    (tensor (f.cast hA hB) (g.cast hC hD)).val = (tensor f g).val := by
  subst hA hB hC hD
  rfl

theorem tensor_cast_left_val (f : Hom Ar A B) (g : Hom Ar C D) (hA : A = A') (hB : B = B') :
    (tensor (f.cast hA hB) g).val = (tensor f g).val :=
  tensor_cast_val f g hA hB rfl rfl

theorem tensor_cast_right_val (f : Hom Ar A B) (g : Hom Ar C D) (hC : C = C') (hD : D = D') :
    (tensor f (g.cast hC hD)).val = (tensor f g).val :=
  tensor_cast_val f g rfl rfl hC hD

/-- Tensoring by the identity of equal objects is the same raw arrow. -/
theorem id_tensor_val_congr (h : A = A') (g : Hom Ar C D) :
    (tensor (ExtrinsicCategory.id A) g).val = (tensor (ExtrinsicCategory.id A') g).val := by
  subst h
  rfl

theorem tensor_id_val_congr (f : Hom Ar A B) (h : C = C') :
    (tensor f (ExtrinsicCategory.id C)).val = (tensor f (ExtrinsicCategory.id C')).val := by
  subst h
  rfl

end cast

end Extrinsic

namespace Extrinsic.Cat

open MonoidalCategory ExtrinsicPremonoidalCategory ExtrinsicMonoidalCategory

variable {Ob : Type u} {Ar : Type v} [Monoid Ob] [ExtrinsicMonoidalCategory Ob Ar]

@[ext] theorem ext {A B : Cat Ar} (h : A.as = B.as) : A = B := by
  cases A; cases B; cases h; rfl

/-- The tensor of morphisms. -/
def tensorHom {A B C D : Cat Ar} : (A ⟶ B) → (C ⟶ D) →
    ((⟨A.as * C.as⟩ : Cat Ar) ⟶ ⟨B.as * D.as⟩) :=
  Quotient.map₂ tensor fun _ _ hf _ _ hg => tensor_congr hf hg

instance : MonoidalCategoryStruct (Cat Ar) where
  tensorObj A B := ⟨A.as * B.as⟩
  tensorUnit := ⟨1⟩
  tensorHom := tensorHom
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f X := tensorHom f (𝟙 X)
  associator A B C := eqToIso (ext (mul_assoc A.as B.as C.as))
  leftUnitor A := eqToIso (ext (one_mul A.as))
  rightUnitor A := eqToIso (ext (mul_one A.as))

theorem tensorHom_homMk {A B C D : Ob} (f : Hom Ar A B) (g : Hom Ar C D) :
    homMk f ⊗ₘ homMk g = homMk (tensor f g) := rfl

/-- The tensor of two `eqToHom` is one. -/
theorem eqToHom_tensorHom_eqToHom {A B C D : Cat Ar} (h : A = B) (k : C = D) :
    eqToHom h ⊗ₘ eqToHom k = eqToHom (by rw [h, k]) := by
  subst h k
  exact homMk_eq_iff.2 (tensor_id _ _)

theorem eqToHom_tensorHom_id {A B : Cat Ar} (h : A = B) (C : Cat Ar) :
    eqToHom h ⊗ₘ 𝟙 C = eqToHom (by rw [h]) :=
  eqToHom_tensorHom_eqToHom h rfl

theorem id_tensorHom_eqToHom (C : Cat Ar) {A B : Cat Ar} (h : A = B) :
    𝟙 C ⊗ₘ eqToHom h = eqToHom (by rw [h]) :=
  eqToHom_tensorHom_eqToHom rfl h

theorem associator_hom (A B C : Cat Ar) :
    (α_ A B C).hom = eqToHom (ext (mul_assoc A.as B.as C.as)) := rfl

theorem leftUnitor_hom (A : Cat Ar) : (λ_ A).hom = eqToHom (ext (one_mul A.as)) := rfl

theorem rightUnitor_hom (A : Cat Ar) : (ρ_ A).hom = eqToHom (ext (mul_one A.as)) := rfl

/-- The category presented is strict monoidal: its associator and unitors
are `eqToIso`, and their naturality is the strict laws on raw arrows. -/
instance monoidalCategory : MonoidalCategory (Cat Ar) :=
  .ofTensorHom
    (id_tensorHom_id := fun A B => homMk_eq_iff.2 (tensor_id A.as B.as))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨h⟩ ⟨g⟩ ⟨k⟩
      exact (homMk_eq_iff.2 (tensor_comp f g h k)).symm)
    (associator_naturality := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
      exact homMk_comp_eqToHom _ _ (mul_assoc _ _ _) (mul_assoc _ _ _) (tensor_assoc f g h))
    (leftUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact homMk_comp_eqToHom _ _ (one_mul _) (one_mul _) (one_tensor f))
    (rightUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact homMk_comp_eqToHom _ _ (mul_one _) (mul_one _) (tensor_one f))
    (pentagon := fun W X Y Z => by
      simp only [associator_hom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans])
    (triangle := fun X Y => by
      simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, eqToHom_tensorHom_id,
        id_tensorHom_eqToHom, eqToHom_trans])

end Extrinsic.Cat
end CategoryTheory
