module

public import Mathlib.CategoryTheory.Equivalence
public import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Basic

/-!
# Functors of extrinsically typed categories

An `ExtrinsicFunctor` sends typed arrows to typed arrows, up to the chosen
relations. It presents a functor of Mathlib, `ExtrinsicFunctor.toFunctor`.

## Main statements

* `ExtrinsicFunctor.Inverse.isEquivalence`: a map back on typed arrows,
  inverse to `F` up to the relations, makes `F.toFunctor` an equivalence of
  categories, i.e. full, faithful and essentially surjective. A coherence
  theorem is one such inverse: `F` evaluates the terms of a free category as
  a data structure and the inverse reads the data structure back as a term.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

open Extrinsic

variable {Ob : Type u} {Ar : Type v} {Ob' : Type u'} {Ar' : Type v'}

/-- A functor of extrinsically typed categories. -/
structure ExtrinsicFunctor (Ar : Type v) (Ar' : Type v') {Ob : Type u} {Ob' : Type u'}
    [ExtrinsicCategory Ob Ar] [ExtrinsicCategory Ob' Ar'] where
  /-- The image of an object. -/
  obj : Ob → Ob'
  /-- The image of a typed arrow. -/
  map {A B : Ob} : Hom Ar A B → Hom Ar' (obj A) (obj B)
  map_congr {A B : Ob} {f g : Hom Ar A B} : f ≈ g → map f ≈ map g
  map_id (A : Ob) : map (ExtrinsicCategory.id A) ≈ ExtrinsicCategory.id (obj A)
  map_comp {A B C : Ob} (f : Hom Ar A B) (g : Hom Ar B C) :
    map (ExtrinsicCategory.comp f g) ≈ ExtrinsicCategory.comp (map f) (map g)

namespace ExtrinsicFunctor

variable [ExtrinsicCategory Ob Ar] [ExtrinsicCategory Ob' Ar'] (F : ExtrinsicFunctor Ar Ar')

/-- A functor does not see how an arrow is typed. -/
theorem map_cast_val {A B A' B' : Ob} (f : Hom Ar A B) (hA : A = A') (hB : B = B') :
    (F.map (f.cast hA hB)).val = (F.map f).val := by
  subst hA hB
  rfl

/-- The functor of Mathlib that `F` presents. -/
def toFunctor : Cat Ar ⥤ Cat Ar' where
  obj A := ⟨F.obj A.as⟩
  map := Quotient.map F.map fun _ _ h => F.map_congr h
  map_id A := Quotient.sound (F.map_id A.as)
  map_comp := by rintro A B C ⟨f⟩ ⟨g⟩; exact Quotient.sound (F.map_comp f g)

@[simp] theorem toFunctor_map_homMk {A B : Ob} (f : Hom Ar A B) :
    F.toFunctor.map (Cat.homMk f) = Cat.homMk (F.map f) := rfl

/-- A functor that is the identity on objects sends a composite to the
composite of arrows related to the images, on raw arrows. -/
theorem map_comp_val {Ar₁ Ar₂ : Type v} [ExtrinsicCategory Ob Ar₁] [ExtrinsicCategory Ob Ar₂]
    {F : ExtrinsicFunctor Ar₁ Ar₂} (hobj : ∀ A, F.obj A = A) {A B C : Ob}
    {f : Hom Ar₁ A B} {g : Hom Ar₁ B C} {f' : Hom Ar₂ A B} {g' : Hom Ar₂ B C}
    (hf : (F.map f).val ≈ f'.val) (hg : (F.map g).val ≈ g'.val) :
    (F.map (ExtrinsicCategory.comp f g)).val ≈ (ExtrinsicCategory.comp f' g').val := by
  refine Setoid.trans (F.map_comp f g) ?_
  rw [← comp_cast_val (F.map f) (F.map g) (hobj A) (hobj B) (hobj C)]
  exact ExtrinsicCategory.comp_congr hf hg

/-- A functor that is the identity on objects keeps identities, on raw
arrows. -/
theorem map_id_val {Ar₁ Ar₂ : Type v} [ExtrinsicCategory Ob Ar₁] [ExtrinsicCategory Ob Ar₂]
    {F : ExtrinsicFunctor Ar₁ Ar₂} (hobj : ∀ A, F.obj A = A) (A : Ob) :
    (F.map (ExtrinsicCategory.id A)).val ≈ (ExtrinsicCategory.id A : Hom Ar₂ A A).val :=
  Setoid.trans (F.map_id A) (equiv_of_eq (id_val_congr (hobj A)))

/-- `F` reflects the relation: its functor is faithful. -/
theorem faithful (h : ∀ {A B : Ob} {f g : Hom Ar A B}, F.map f ≈ F.map g → f ≈ g) :
    F.toFunctor.Faithful where
  map_injective := by
    rintro A B ⟨f⟩ ⟨g⟩ e
    exact Cat.homMk_eq_iff.2 (h (Cat.homMk_eq_iff.1 e))

/-- Every arrow between images is related to an image: the functor is full. -/
theorem full (h : ∀ {A B : Ob} (g : Hom Ar' (F.obj A) (F.obj B)),
    ∃ f : Hom Ar A B, F.map f ≈ g) : F.toFunctor.Full where
  map_surjective := by
    rintro A B ⟨g⟩
    obtain ⟨f, hf⟩ := h g
    exact ⟨Cat.homMk f, Cat.homMk_eq_iff.2 hf⟩

/-- `F` is onto the objects: its functor is essentially surjective. -/
theorem essSurj (h : Function.Surjective F.obj) : F.toFunctor.EssSurj where
  mem_essImage B := by
    obtain ⟨A, hA⟩ := h B.as
    exact ⟨⟨A⟩, ⟨eqToIso (by cases B; exact congrArg Cat.mk hA)⟩⟩

/-- An inverse of `F` on typed arrows, up to the relations. -/
structure Inverse where
  /-- Read an arrow between images back. -/
  quote {A B : Ob} : Hom Ar' (F.obj A) (F.obj B) → Hom Ar A B
  quote_congr {A B : Ob} {f g : Hom Ar' (F.obj A) (F.obj B)} :
    f ≈ g → quote f ≈ quote g
  quote_map {A B : Ob} (f : Hom Ar A B) : quote (F.map f) ≈ f
  map_quote {A B : Ob} (g : Hom Ar' (F.obj A) (F.obj B)) : F.map (quote g) ≈ g
  obj_surjective : Function.Surjective F.obj

variable {F}

/-- **Coherence, abstractly**: a functor with an inverse up to the relations
presents an equivalence of categories. -/
theorem Inverse.isEquivalence (I : F.Inverse) : F.toFunctor.IsEquivalence where
  faithful := F.faithful fun {_ _ f g} h =>
    Setoid.trans (Setoid.symm (I.quote_map f)) (Setoid.trans (I.quote_congr h) (I.quote_map g))
  full := F.full fun g => ⟨I.quote g, I.map_quote g⟩
  essSurj := F.essSurj I.obj_surjective

end ExtrinsicFunctor
end CategoryTheory
