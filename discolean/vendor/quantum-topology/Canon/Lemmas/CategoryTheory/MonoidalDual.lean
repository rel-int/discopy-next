/-
Duals and monoidal natural transformations: a monoidal natural transformation between
monoidal functors is invertible at every object that has a dual.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Groupoid

/-!
# Monoidal natural transformations and duals

Let `F G : C ⥤ D` be (strong) monoidal functors and `τ : F ⟶ G` a monoidal natural
transformation.  If `X` has a right dual `Y` in `C`, then `τ.app X` is an isomorphism, with
inverse the mate of `τ.app Y`.  Hence every monoidal natural transformation between monoidal
functors out of a right rigid category is a natural isomorphism.

## Main results

* `CategoryTheory.ExactPairing.isIso_of_hom`: a morphism of exact pairings is invertible.
* `CategoryTheory.Functor.Monoidal.mapExactPairing`: a monoidal functor carries an exact
  pairing to an exact pairing.
* `CategoryTheory.Functor.Braided.map_coevaluation_braiding_evaluation`: a braided monoidal
  functor preserves the dimension `η ≫ β ≫ ε` of an object with a dual.
* `CategoryTheory.NatTrans.IsMonoidal.isIso_app_of_exactPairing`,
  `CategoryTheory.NatTrans.IsMonoidal.isIso_of_rightRigid`.
* `CategoryTheory.LaxMonoidalFunctor.isIso_of_rightRigid`: in Mathlib's category
  `LaxMonoidalFunctor C D`, whose morphisms are the monoidal natural transformations, every
  morphism between (strong) monoidal functors out of a right rigid category is an isomorphism:
  monoidal functors out of a rigid category form a groupoid.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace ExactPairing

variable {A B A' B' : D} [ExactPairing A B] [ExactPairing A' B']

/-- For exact pairings `(A, B)` and `(A', B')`, the mate `A' ⟶ A` of a morphism `b : B ⟶ B'`
between the right duals: insert the coevaluation of `(A, B)`, apply `b`, and contract with the
evaluation of `(A', B')`. -/
def mate (b : B ⟶ B') : A' ⟶ A :=
  (λ_ A').inv ≫ η_ A B ▷ A' ≫ (A ◁ b) ▷ A' ≫ (α_ A B' A').hom ≫ A ◁ ε_ A' B' ≫ (ρ_ A).hom

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the evaluations of two exact pairings,
then the mate of `b` is a left inverse of `a`. -/
theorem hom_comp_mate (a : A ⟶ A') (b : B ⟶ B') (h : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) :
    a ≫ mate b = 𝟙 A := by
  have h' : b ▷ A ≫ B' ◁ a ≫ ε_ A' B' = ε_ A B := by
    rw [← h, tensorHom_def, Category.assoc]
  unfold mate
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, h',
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the coevaluations of two exact
pairings, then the mate of `b` is a right inverse of `a`. -/
theorem mate_comp_hom (a : A ⟶ A') (b : B ⟶ B') (h : η_ A B ≫ (a ⊗ₘ b) = η_ A' B') :
    mate b ≫ a = 𝟙 A' := by
  have h' : η_ A B ≫ A ◁ b ≫ a ▷ B' = η_ A' B' := by
    rw [← h, tensorHom_def']
  unfold mate
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h',
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- A morphism of exact pairings is invertible: if `a : A ⟶ A'` and `b : B ⟶ B'` commute with
the coevaluations and with the evaluations of the exact pairings `(A, B)` and `(A', B')`, then
`a` is an isomorphism. -/
theorem isIso_of_hom (a : A ⟶ A') (b : B ⟶ B') (h₁ : η_ A B ≫ (a ⊗ₘ b) = η_ A' B')
    (h₂ : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) : IsIso a :=
  ⟨⟨mate b, hom_comp_mate a b h₂, mate_comp_hom a b h₁⟩⟩

end ExactPairing

namespace Functor.Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (F : C ⥤ D) [F.Monoidal]

/-- The image under a monoidal functor of the first zigzag identity of an exact pairing, with
the structure isomorphisms of the functor cancelled at both ends. -/
@[reassoc]
theorem map_coevaluation_evaluation (X Y : C) [ExactPairing X Y] :
    F.obj Y ◁ F.map (η_ X Y) ≫ F.obj Y ◁ δ F X Y ≫ (α_ _ _ _).inv ≫ μ F Y X ▷ F.obj Y ≫
      F.map (ε_ X Y) ▷ F.obj Y =
    F.obj Y ◁ η F ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ F.obj Y := by
  have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
  simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
    map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc] at h
  rw [← cancel_epi (δ F Y (𝟙_ C)), ← cancel_mono (μ F (𝟙_ C) Y)]
  simpa using h

/-- The image under a monoidal functor of the second zigzag identity of an exact pairing, with
the structure isomorphisms of the functor cancelled at both ends. -/
@[reassoc]
theorem map_evaluation_coevaluation (X Y : C) [ExactPairing X Y] :
    F.map (η_ X Y) ▷ F.obj X ≫ δ F X Y ▷ F.obj X ≫ (α_ _ _ _).hom ≫ F.obj X ◁ μ F Y X ≫
      F.obj X ◁ F.map (ε_ X Y) =
    η F ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ F.obj X ◁ ε F := by
  have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
  simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator,
    map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc] at h
  rw [← cancel_epi (δ F (𝟙_ C) X), ← cancel_mono (μ F X (𝟙_ C))]
  simpa using h

/-- A monoidal functor carries an exact pairing `(X, Y)` to an exact pairing
`(F.obj X, F.obj Y)`, whose coevaluation and evaluation are the images of those of `(X, Y)`
composed with the structure isomorphisms of `F`. -/
@[reducible]
def mapExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [map_coevaluation_evaluation_assoc]
    simp
  evaluation_coevaluation' := by
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [map_evaluation_coevaluation_assoc]
    simp

end Functor.Monoidal

namespace Functor.Braided

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- A braided monoidal functor carries the endomorphism `η ≫ β ≫ ε` of the unit object attached
to an exact pairing `(X, Y)`, the dimension of `X`, to the one attached to the image pairing
`(F.obj X, F.obj Y)` of `CategoryTheory.Functor.Monoidal.mapExactPairing`, between the unit
comparisons of the functor. -/
theorem map_coevaluation_braiding_evaluation (X Y : C) [ExactPairing X Y] :
    ε F ≫ F.map (η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y) ≫ η F =
      (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
        μ F Y X ≫ F.map (ε_ X Y) ≫ η F := by
  simp only [Functor.map_comp, Functor.map_braiding, Category.assoc]

end Functor.Braided

namespace NatTrans.IsMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- A monoidal natural transformation commutes with the inverse unit comparisons. -/
theorem app_unit_comp_η : τ.app (𝟙_ C) ≫ η G = η F := by
  rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

/-- A monoidal natural transformation commutes with the inverse tensor comparisons. -/
theorem app_tensor_comp_δ (X Y : C) :
    τ.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) := by
  rw [← cancel_epi (μ F X Y), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ_assoc, Category.comp_id]

/-- The component at `X` of a monoidal natural transformation between monoidal functors is an
isomorphism as soon as `X` has a right dual `Y`. -/
theorem isIso_app_of_exactPairing (X Y : C) [ExactPairing X Y] : IsIso (τ.app X) := by
  let _ := Functor.Monoidal.mapExactPairing F X Y
  let _ := Functor.Monoidal.mapExactPairing G X Y
  refine ExactPairing.isIso_of_hom (τ.app X) (τ.app Y) ?_ ?_
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (τ.app X ⊗ₘ τ.app Y) =
      ε G ≫ G.map (η_ X Y) ≫ δ G X Y
    rw [Category.assoc, Category.assoc, ← app_tensor_comp_δ, τ.naturality_assoc,
      NatTrans.IsMonoidal.unit_assoc]
  · change (τ.app Y ⊗ₘ τ.app X) ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← NatTrans.IsMonoidal.tensor_assoc, ← τ.naturality_assoc, app_unit_comp_η]

/-- Every component of a monoidal natural transformation between monoidal functors out of a
right rigid monoidal category is an isomorphism. -/
theorem isIso_app_of_rightRigid [RightRigidCategory C] (X : C) : IsIso (τ.app X) :=
  isIso_app_of_exactPairing τ X Xᘁ

/-- A monoidal natural transformation between monoidal functors out of a right rigid monoidal
category is a natural isomorphism. -/
theorem isIso_of_rightRigid [RightRigidCategory C] : IsIso τ :=
  haveI : ∀ X, IsIso (τ.app X) := isIso_app_of_rightRigid τ
  NatIso.isIso_of_isIso_app τ

end NatTrans.IsMonoidal

namespace LaxMonoidalFunctor

/-- A morphism of lax monoidal functors is an isomorphism as soon as its underlying natural
transformation is one. -/
theorem isIso_of_isIso_hom {F G : LaxMonoidalFunctor C D} (f : F ⟶ G)
    (h : IsIso (C := C ⥤ D) (X := F.toFunctor) (Y := G.toFunctor) f.hom) : IsIso f := by
  have : NatTrans.IsMonoidal (asIso (X := F.toFunctor) (Y := G.toFunctor) f.hom).hom :=
    f.isMonoidal
  exact (isoMk (asIso (X := F.toFunctor) (Y := G.toFunctor) f.hom)).isIso_hom

/-- A monoidal natural transformation between monoidal functors out of a right rigid category
is an isomorphism of lax monoidal functors. -/
theorem isIso_of_rightRigid [RightRigidCategory C] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (f : LaxMonoidalFunctor.of F ⟶ LaxMonoidalFunctor.of G) : IsIso f := by
  have hτ : NatTrans.IsMonoidal (F₁ := F) (F₂ := G) f.hom := f.isMonoidal
  exact isIso_of_isIso_hom f (NatTrans.IsMonoidal.isIso_of_rightRigid (F := F) (G := G) f.hom)

end LaxMonoidalFunctor

end CategoryTheory
