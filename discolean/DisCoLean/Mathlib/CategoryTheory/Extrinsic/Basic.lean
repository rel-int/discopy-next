module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Subtype

/-!
# Extrinsically typed categories

A category of Mathlib types its morphisms intrinsically: `X ⟶ Y` is a type
for each pair of objects, and its laws are equalities. A program computes
with one type `Ar` of raw arrows instead, e.g. lists of layers, checks that
an arrow goes from `A` to `B` and compares arrows up to a relation, e.g. the
interchange law. This file relates the two.

## Main definitions

* `ExtrinsicQuiver Ob Ar`: a typing judgement `Typing f A B` on raw arrows,
  read `f : A ⟶ B`, with `Extrinsic.Hom Ar A B` the arrows it types.
* `ExtrinsicCategory Ob Ar`: identities and composition of typed arrows, with
  the laws of a category up to a chosen `Setoid Ar`. Nothing is quotiented:
  the operations compute on raw arrows. The relation is chosen on raw arrows
  and read on `Extrinsic.Hom Ar A B` as the setoid of a subtype, i.e.
  `f ≈ g ↔ f.val ≈ g.val` by `Subtype.equiv_iff`: a law between arrows of the
  same boundary is stated on `Hom`s.
* `Extrinsic.Cat Ar`: the category of Mathlib that `Ar` presents, with
  morphisms the typed arrows up to the relation.

## Main statements

* `Extrinsic.Cat.homMk_comp_eqToHom`: related arrows whose boundaries are
  equal, not necessarily by `rfl`, are equal morphisms up to `eqToHom`. A
  strict law, e.g. `(f ⊗ g) ⊗ h ≈ f ⊗ (g ⊗ h)`, is stated on raw arrows with
  no transport and read in `Extrinsic.Cat Ar` through this lemma.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

/-- Morphisms that are equal up to equalities of objects commute with the
`eqToHom` of these: a naturality square whose components are `eqToHom`. -/
theorem comp_eqToHom_of_heq {C : Type*} [Category* C] {W X Y Z : C} {f : W ⟶ X} {g : Y ⟶ Z}
    (h : W = Y) (h' : X = Z) (e : f ≍ g) : f ≫ eqToHom h' = eqToHom h ≫ g := by
  subst h h'
  rw [eq_of_heq e, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Raw arrows with a typing judgement. -/
class ExtrinsicQuiver (Ob : outParam (Type u)) (Ar : Type v) where
  /-- The judgement `f : A ⟶ B`. -/
  Typing : Ar → Ob → Ob → Prop

namespace Extrinsic

/-- The raw arrows typed from `A` to `B`. -/
abbrev Hom (Ar : Type v) {Ob : Type u} [ExtrinsicQuiver Ob Ar] (A B : Ob) : Type v :=
  { f : Ar // ExtrinsicQuiver.Typing f A B }

variable {Ob : Type u} {Ar : Type v} [ExtrinsicQuiver Ob Ar] {A B A' B' : Ob}

/-- Retype an arrow along equalities of objects: the raw arrow is unchanged. -/
def Hom.cast (f : Hom Ar A B) (hA : A = A') (hB : B = B') : Hom Ar A' B' :=
  ⟨f.val, hA ▸ hB ▸ f.property⟩

@[simp] theorem Hom.cast_val (f : Hom Ar A B) (hA : A = A') (hB : B = B') :
    (f.cast hA hB).val = f.val := rfl

/-- A retyped arrow is the arrow, up to the equalities of objects. -/
theorem Hom.cast_heq (f : Hom Ar A B) (hA : A = A') (hB : B = B') : f.cast hA hB ≍ f := by
  subst hA hB
  rfl

end Extrinsic

open Extrinsic

/-- A category presented by raw arrows: identities and composition of typed
arrows, and the laws of a category up to a chosen equivalence of raw arrows. -/
class ExtrinsicCategory (Ob : outParam (Type u)) (Ar : Type v) extends
    ExtrinsicQuiver Ob Ar, Setoid Ar where
  /-- The identity arrow. -/
  id (A : Ob) : Hom Ar A A
  /-- Composition, in diagrammatic order. -/
  comp {A B C : Ob} : Hom Ar A B → Hom Ar B C → Hom Ar A C
  comp_congr {A B C : Ob} {f f' : Hom Ar A B} {g g' : Hom Ar B C} :
    f ≈ f' → g ≈ g' → comp f g ≈ comp f' g'
  id_comp {A B : Ob} (f : Hom Ar A B) : comp (id A) f ≈ f
  comp_id {A B : Ob} (f : Hom Ar A B) : comp f (id B) ≈ f
  assoc {A B C D : Ob} (f : Hom Ar A B) (g : Hom Ar B C) (h : Hom Ar C D) :
    comp (comp f g) h ≈ comp f (comp g h)

namespace Extrinsic

/-- Equal raw arrows are related. -/
theorem equiv_of_eq {α : Sort*} [Setoid α] {a b : α} (h : a = b) : a ≈ b := h ▸ Setoid.refl a

section cast

variable {Ob : Type u} {Ar : Type v} [ExtrinsicCategory Ob Ar] {A B C A' B' C' : Ob}

/-- Composition does not see how its arguments are typed. -/
theorem comp_cast_val (f : Hom Ar A B) (g : Hom Ar B C) (hA : A = A') (hB : B = B')
    (hC : C = C') :
    (ExtrinsicCategory.comp (f.cast hA hB) (g.cast hB hC)).val =
      (ExtrinsicCategory.comp f g).val := by
  subst hA hB hC
  rfl

/-- The identity of equal objects is the same raw arrow. -/
theorem id_val_congr (h : A = A') :
    (ExtrinsicCategory.id A : Hom Ar A A).val = (ExtrinsicCategory.id A' : Hom Ar A' A').val := by
  subst h
  rfl

end cast

/-- The objects of the category that the raw arrows `Ar` present. -/
structure Cat (Ar : Type v) {Ob : Type u} [ExtrinsicCategory Ob Ar] : Type u where
  /-- The underlying object. -/
  as : Ob

namespace Cat

variable {Ob : Type u} {Ar : Type v} [ExtrinsicCategory Ob Ar]

open Extrinsic (Hom)

/-- The typed arrows from `A` to `B`, up to the chosen relation. -/
protected def Hom (A B : Cat Ar) : Type v :=
  Quotient (inferInstance : Setoid (Hom Ar A.as B.as))

/-- The category presented by `Ar`: typed arrows up to the chosen relation. -/
instance category : Category.{v} (Cat Ar) where
  Hom := Cat.Hom
  id A := Quotient.mk _ (ExtrinsicCategory.id A.as)
  comp := Quotient.map₂ ExtrinsicCategory.comp fun _ _ hf _ _ hg =>
    ExtrinsicCategory.comp_congr hf hg
  id_comp := by rintro A B ⟨f⟩; exact Quotient.sound (ExtrinsicCategory.id_comp f)
  comp_id := by rintro A B ⟨f⟩; exact Quotient.sound (ExtrinsicCategory.comp_id f)
  assoc := by rintro A B C D ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (ExtrinsicCategory.assoc f g h)

/-- The morphism of a typed arrow. -/
def homMk {A B : Ob} (f : Hom Ar A B) : (⟨A⟩ : Cat Ar) ⟶ ⟨B⟩ := Quotient.mk _ f

theorem homMk_surjective {A B : Cat Ar} (f : A ⟶ B) : ∃ g : Hom Ar A.as B.as, homMk g = f :=
  Quotient.exists_rep f

/-- Arrows are equal morphisms exactly when they are related. -/
theorem homMk_eq_iff {A B : Ob} {f g : Hom Ar A B} : homMk f = homMk g ↔ f ≈ g :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

@[simp] theorem id_def (A : Cat Ar) : 𝟙 A = homMk (ExtrinsicCategory.id A.as) := rfl

@[simp] theorem homMk_comp {A B C : Ob} (f : Hom Ar A B) (g : Hom Ar B C) :
    homMk f ≫ homMk g = homMk (ExtrinsicCategory.comp f g) := rfl

/-- Related arrows with equal boundaries are equal up to `eqToHom`: how a
strict law on raw arrows reads in the presented category. -/
theorem homMk_comp_eqToHom {A B A' B' : Ob} (f : Hom Ar A B) (g : Hom Ar A' B')
    (hA : A = A') (hB : B = B') (h : f.val ≈ g.val) :
    homMk f ≫ eqToHom (congrArg Cat.mk hB) = eqToHom (congrArg Cat.mk hA) ≫ homMk g := by
  subst hA hB
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact homMk_eq_iff.2 h

/-- The morphism of a retyped arrow is that of the arrow. -/
theorem homMk_cast_heq {A B A' B' : Ob} (f : Hom Ar A B) (hA : A = A') (hB : B = B') :
    homMk (f.cast hA hB) ≍ homMk f := by
  subst hA hB
  rfl

end Cat
end Extrinsic
end CategoryTheory
