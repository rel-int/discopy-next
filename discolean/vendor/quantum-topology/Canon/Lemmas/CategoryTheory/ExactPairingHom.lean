/-
Morphisms of exact pairings, and families of morphisms between monoidal functors which are
compatible with the tensor structure.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Mates between exact pairings and monoidal families

Two exact pairings `(A, B)` and `(A', B')` in a monoidal category turn a morphism `A ⟶ A'` into
its mate `B' ⟶ B`, and an isomorphism `A ≅ A'` into an isomorphism `B ≅ B'` which is the only
morphism compatible with the evaluations.  This is the uniqueness of duals, relative to an
isomorphism, and the comparison `F (Xᘁ) ≅ (F X)ᘁ` for a monoidal functor `F` is an instance.

A family of morphisms `a X : F.obj X ⟶ G.obj X` between two monoidal functors which is compatible
with the unit and tensor comparisons, but not assumed natural, is natural on a class of
morphisms which is closed under composition and whiskering, contains the associators and the
unitors, and contains the evaluation of a tensor product of exact pairings as soon as it
contains those of the factors.  Conversely, naturality at an associator or a unitor propagates
the compatibility with the tensor comparisons from some pairs of objects to others.

## Main definitions and results

* `CategoryTheory.ExactPairing.rightMate`, `CategoryTheory.ExactPairing.rightMateIso`,
  `CategoryTheory.ExactPairing.mateIso`.
* `CategoryTheory.ExactPairing.eq_rightMateIso_hom`, `CategoryTheory.ExactPairing.eq_mateIso_hom`.
* `CategoryTheory.IsMonoidalFamily` and its closure lemmas.
* `CategoryTheory.Functor.Monoidal.mapRightMateIso`, `CategoryTheory.Functor.Monoidal.mapMateIso`:
  the comparison of the image of a dual with a dual of the image.
* `CategoryTheory.NatTrans.IsMonoidal.app_eq_of_exactPairing_left`: two monoidal natural
  transformations which agree at an object agree at its dual.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

section Family

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
  (a : ∀ X, F.obj X ⟶ G.obj X)

/-- A family of morphisms between the values of two functors which is natural at two composable
morphisms is natural at their composite. -/
theorem Functor.family_natural_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : F.map f ≫ a Y = a X ≫ G.map f) (hg : F.map g ≫ a Z = a Y ≫ G.map g) :
    F.map (f ≫ g) ≫ a Z = a X ≫ G.map (f ≫ g) := by
  rw [F.map_comp, Category.assoc, hg, reassoc_of% hf, G.map_comp]

/-- A family of morphisms between the values of two functors which is natural at an isomorphism
is natural at its inverse. -/
theorem Functor.family_natural_inv {X Y : C} (e : X ≅ Y)
    (h : F.map e.hom ≫ a Y = a X ≫ G.map e.hom) : F.map e.inv ≫ a X = a Y ≫ G.map e.inv := by
  rw [← cancel_epi (F.map e.hom), ← F.map_comp_assoc, e.hom_inv_id, F.map_id, Category.id_comp,
    reassoc_of% h, ← G.map_comp, e.hom_inv_id, G.map_id, Category.comp_id]

end Family

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace ExactPairing

variable {A B A' B' A'' B'' : D} [ExactPairing A B] [ExactPairing A' B'] [ExactPairing A'' B'']

/-- For exact pairings `(A, B)` and `(A', B')`, the mate `B' ⟶ B` of a morphism `a : A ⟶ A'`
between the left partners: insert the coevaluation of `(A, B)`, apply `a`, and contract with
the evaluation of `(A', B')`. -/
def rightMate (a : A ⟶ A') : B' ⟶ B :=
  (ρ_ B').inv ≫ B' ◁ η_ A B ≫ B' ◁ a ▷ B ≫ (α_ B' A' B).inv ≫ ε_ A' B' ▷ B ≫ (λ_ B).hom

/-- The right mate is Mathlib's right adjoint mate for the duals given by the pairings. -/
theorem rightMate_eq (a : A ⟶ A') :
    (rightMate a : B' ⟶ B) = @rightAdjointMate D _ _ A A' ⟨B⟩ ⟨B'⟩ a := rfl

/-- The mate of a morphism between right partners is Mathlib's left adjoint mate for the duals
given by the pairings. -/
theorem mate_eq (b : B ⟶ B') :
    (mate b : A' ⟶ A) = @leftAdjointMate D _ _ B B' ⟨A⟩ ⟨A'⟩ b := rfl

/-- The right mate of an identity, for one pairing, is the identity. -/
@[simp]
theorem rightMate_id : (rightMate (𝟙 A) : B ⟶ B) = 𝟙 B :=
  @rightAdjointMate_id D _ _ A ⟨B⟩

/-- The right mate of a composite is the composite of the right mates, in reverse order. -/
theorem rightMate_comp (a : A ⟶ A') (a' : A' ⟶ A'') :
    (rightMate (a ≫ a') : B'' ⟶ B) = (rightMate a' : B'' ⟶ B') ≫ (rightMate a : B' ⟶ B) :=
  @comp_rightAdjointMate D _ _ A A' A'' ⟨B⟩ ⟨B'⟩ ⟨B''⟩ a a'

/-- The mate of an identity, for one pairing, is the identity. -/
@[simp]
theorem mate_id : (mate (𝟙 B) : A ⟶ A) = 𝟙 A :=
  @leftAdjointMate_id D _ _ B ⟨A⟩

/-- The mate of a composite is the composite of the mates, in reverse order. -/
theorem mate_comp (b : B ⟶ B') (b' : B' ⟶ B'') :
    (mate (b ≫ b') : A'' ⟶ A) = (mate b' : A'' ⟶ A') ≫ (mate b : A' ⟶ A) :=
  @comp_leftAdjointMate D _ _ B B' B'' ⟨A⟩ ⟨A'⟩ ⟨A''⟩ b b'

/-- A right mate passes through the evaluations. -/
@[reassoc]
theorem rightMate_whiskerRight_comp_evaluation (a : A ⟶ A') :
    (rightMate a : B' ⟶ B) ▷ A ≫ ε_ A B = B' ◁ a ≫ ε_ A' B' :=
  @rightAdjointMate_comp_evaluation D _ _ A A' ⟨B⟩ ⟨B'⟩ a

/-- A right mate passes through the coevaluations. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rightMate (a : A ⟶ A') :
    η_ A' B' ≫ A' ◁ (rightMate a : B' ⟶ B) = η_ A B ≫ a ▷ B :=
  @coevaluation_comp_rightAdjointMate D _ _ A A' ⟨B⟩ ⟨B'⟩ a

/-- A mate passes through the evaluations. -/
@[reassoc]
theorem whiskerLeft_mate_comp_evaluation (b : B ⟶ B') :
    B ◁ (mate b : A' ⟶ A) ≫ ε_ A B = b ▷ A' ≫ ε_ A' B' :=
  @leftAdjointMate_comp_evaluation D _ _ B B' ⟨A⟩ ⟨A'⟩ b

/-- A mate passes through the coevaluations. -/
@[reassoc]
theorem coevaluation_comp_mate_whiskerRight (b : B ⟶ B') :
    η_ A' B' ≫ (mate b : A' ⟶ A) ▷ B' = η_ A B ≫ A ◁ b :=
  @coevaluation_comp_leftAdjointMate D _ _ B B' ⟨A⟩ ⟨A'⟩ b

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the evaluations of two exact pairings,
then the right mate of `a` is a right inverse of `b`. -/
theorem hom_comp_rightMate (a : A ⟶ A') (b : B ⟶ B') (h : (b ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) :
    b ≫ rightMate a = 𝟙 B := by
  have h' : B ◁ a ≫ b ▷ A' ≫ ε_ A' B' = ε_ A B := by
    rw [← h, tensorHom_def', Category.assoc]
  unfold rightMate
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h',
    ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- If `a : A ⟶ A'` and `b : B ⟶ B'` are compatible with the coevaluations of two exact
pairings, then the right mate of `a` is a left inverse of `b`. -/
theorem rightMate_comp_hom (a : A ⟶ A') (b : B ⟶ B') (h : η_ A B ≫ (a ⊗ₘ b) = η_ A' B') :
    rightMate a ≫ b = 𝟙 B' := by
  have h' : η_ A B ≫ a ▷ B ≫ A' ◁ b = η_ A' B' := by
    rw [← h, tensorHom_def]
  unfold rightMate
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, h',
    ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- An isomorphism between the left partners of two exact pairings induces an isomorphism
between the right partners, in the same direction: the right mate of its inverse. -/
@[simps]
def rightMateIso (a : A ≅ A') : B ≅ B' where
  hom := rightMate a.inv
  inv := rightMate a.hom
  hom_inv_id := by rw [← rightMate_comp, a.hom_inv_id, rightMate_id]
  inv_hom_id := by rw [← rightMate_comp, a.inv_hom_id, rightMate_id]

/-- An isomorphism between the right partners of two exact pairings induces an isomorphism
between the left partners, in the same direction: the mate of its inverse. -/
@[simps]
def mateIso (b : B ≅ B') : A ≅ A' where
  hom := mate b.inv
  inv := mate b.hom
  hom_inv_id := by rw [← mate_comp, b.hom_inv_id, mate_id]
  inv_hom_id := by rw [← mate_comp, b.inv_hom_id, mate_id]

/-- An isomorphism of left partners and the induced isomorphism of right partners carry the
coevaluation of the first pairing to that of the second. -/
@[reassoc]
theorem coevaluation_comp_rightMateIso (a : A ≅ A') :
    η_ A B ≫ (a.hom ⊗ₘ (rightMateIso a : B ≅ B').hom) = η_ A' B' := by
  rw [tensorHom_def', rightMateIso_hom, coevaluation_comp_whiskerLeft_rightMate_assoc,
    ← comp_whiskerRight, a.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- An isomorphism of left partners and the induced isomorphism of right partners carry the
evaluation of the second pairing to that of the first. -/
@[reassoc]
theorem rightMateIso_comp_evaluation (a : A ≅ A') :
    ((rightMateIso a : B ≅ B').hom ⊗ₘ a.hom) ≫ ε_ A' B' = ε_ A B := by
  rw [tensorHom_def', Category.assoc, rightMateIso_hom, rightMate_whiskerRight_comp_evaluation,
    ← whiskerLeft_comp_assoc, a.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- An isomorphism of right partners and the induced isomorphism of left partners carry the
coevaluation of the first pairing to that of the second. -/
@[reassoc]
theorem coevaluation_comp_mateIso (b : B ≅ B') :
    η_ A B ≫ ((mateIso b : A ≅ A').hom ⊗ₘ b.hom) = η_ A' B' := by
  rw [tensorHom_def, mateIso_hom, coevaluation_comp_mate_whiskerRight_assoc,
    ← whiskerLeft_comp, b.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- An isomorphism of right partners and the induced isomorphism of left partners carry the
evaluation of the second pairing to that of the first. -/
@[reassoc]
theorem mateIso_comp_evaluation (b : B ≅ B') :
    (b.hom ⊗ₘ (mateIso b : A ≅ A').hom) ≫ ε_ A' B' = ε_ A B := by
  rw [tensorHom_def, Category.assoc, mateIso_hom, whiskerLeft_mate_comp_evaluation,
    ← comp_whiskerRight_assoc, b.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- The isomorphism of right partners induced by an isomorphism `a` of left partners is the only
morphism which, together with `a`, carries the evaluation of the second pairing to that of the
first. -/
theorem eq_rightMateIso_hom (a : A ≅ A') (b : B ⟶ B')
    (h : (b ⊗ₘ a.hom) ≫ ε_ A' B' = ε_ A B) : b = (rightMateIso a).hom :=
  ((rightMateIso a).comp_inv_eq_id).mp (hom_comp_rightMate a.hom b h)

/-- The isomorphism of left partners induced by an isomorphism `b` of right partners is the only
morphism which, together with `b`, carries the evaluation of the second pairing to that of the
first. -/
theorem eq_mateIso_hom (b : B ≅ B') (a : A ⟶ A')
    (h : (b.hom ⊗ₘ a) ≫ ε_ A' B' = ε_ A B) : a = (mateIso b).hom :=
  ((mateIso b).comp_inv_eq_id).mp (hom_comp_mate a b.hom h)

/-- The evaluation of the tensor product of two exact pairings, with explicit associators and
unitors. -/
theorem tensor_evaluation_eq {X₁ X₂ Y₁ Y₂ : D} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ ε_ X₁ Y₁ ▷ X₂ ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [tensor_evaluation]
  monoidal

end ExactPairing

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Functor.Monoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (a : ∀ X, F.obj X ⟶ G.obj X)

/-- The two ways around the associativity hexagons of `F` and `G`, for a family which is
compatible with the tensor comparisons at `(X, Y)`, `(Y, Z)` and `(X, Y ⊗ Z)`. -/
theorem family_associator_aux (X Y Z : C)
    (hXY : μ F X Y ≫ a (X ⊗ Y) = (a X ⊗ₘ a Y) ≫ μ G X Y)
    (hYZ : μ F Y Z ≫ a (Y ⊗ Z) = (a Y ⊗ₘ a Z) ≫ μ G Y Z)
    (hX : μ F X (Y ⊗ Z) ≫ a (X ⊗ Y ⊗ Z) = (a X ⊗ₘ a (Y ⊗ Z)) ≫ μ G X (Y ⊗ Z)) :
    μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ a (X ⊗ Y ⊗ Z) =
      μ F X Y ▷ F.obj Z ≫ (a (X ⊗ Y) ⊗ₘ a Z) ≫ μ G (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom := by
  calc μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ a (X ⊗ Y ⊗ Z)
      = (α_ _ _ _).hom ≫ (a X ⊗ₘ (a Y ⊗ₘ a Z)) ≫ G.obj X ◁ μ G Y Z ≫ μ G X (Y ⊗ Z) := by
        rw [Functor.LaxMonoidal.associativity_assoc, hX, tensorHom_def' (a X) (a (Y ⊗ Z)),
          Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hYZ,
          MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc]
    _ = μ F X Y ▷ F.obj Z ≫ (a (X ⊗ Y) ⊗ₘ a Z) ≫ μ G (X ⊗ Y) Z ≫ G.map (α_ X Y Z).hom := by
        rw [tensorHom_def (a (X ⊗ Y)) (a Z), Category.assoc,
          ← comp_whiskerRight_assoc, hXY, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
          ← tensorHom_def_assoc, Functor.LaxMonoidal.associativity, associator_naturality_assoc]

/-- A family which is compatible with the tensor comparisons at `(X, Y)`, `(Y, Z)` and
`(X, Y ⊗ Z)`, and natural at the associator of `X`, `Y`, `Z`, is compatible with the tensor
comparisons at `(X ⊗ Y, Z)`. -/
theorem family_tensor_assoc (X Y Z : C)
    (hXY : μ F X Y ≫ a (X ⊗ Y) = (a X ⊗ₘ a Y) ≫ μ G X Y)
    (hYZ : μ F Y Z ≫ a (Y ⊗ Z) = (a Y ⊗ₘ a Z) ≫ μ G Y Z)
    (hX : μ F X (Y ⊗ Z) ≫ a (X ⊗ Y ⊗ Z) = (a X ⊗ₘ a (Y ⊗ Z)) ≫ μ G X (Y ⊗ Z))
    (hα : F.map (α_ X Y Z).hom ≫ a (X ⊗ Y ⊗ Z) = a ((X ⊗ Y) ⊗ Z) ≫ G.map (α_ X Y Z).hom) :
    μ F (X ⊗ Y) Z ≫ a ((X ⊗ Y) ⊗ Z) = (a (X ⊗ Y) ⊗ₘ a Z) ≫ μ G (X ⊗ Y) Z := by
  rw [← cancel_epi (μ F X Y ▷ F.obj Z), ← cancel_mono (G.map (α_ X Y Z).hom)]
  simp only [Category.assoc]
  rw [← hα, family_associator_aux a X Y Z hXY hYZ hX]

/-- The two ways around the left unit triangles of `F` and `G`, for a family which is compatible
with the unit comparisons. -/
theorem family_leftUnitor_aux (h1 : ε F ≫ a (𝟙_ C) = ε G) (X : C) :
    ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map (λ_ X).hom ≫ a X =
      ε F ▷ F.obj X ≫ (a (𝟙_ C) ⊗ₘ a X) ≫ μ G (𝟙_ C) X ≫ G.map (λ_ X).hom := by
  calc ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map (λ_ X).hom ≫ a X
      = 𝟙_ D ◁ a X ≫ (λ_ _).hom := by
        rw [← Functor.LaxMonoidal.left_unitality_assoc, leftUnitor_naturality]
    _ = ε F ▷ F.obj X ≫ (a (𝟙_ C) ⊗ₘ a X) ≫ μ G (𝟙_ C) X ≫ G.map (λ_ X).hom := by
        rw [tensorHom_def (a (𝟙_ C)) (a X), Category.assoc,
          ← comp_whiskerRight_assoc, h1, ← whisker_exchange_assoc,
          ← Functor.LaxMonoidal.left_unitality]

/-- A family which is compatible with the unit comparisons and natural at the left unitor of
`X` is compatible with the tensor comparisons at `(𝟙_ C, X)`. -/
theorem family_tensor_unit_left (h1 : ε F ≫ a (𝟙_ C) = ε G) (X : C)
    (hl : F.map (λ_ X).hom ≫ a X = a (𝟙_ C ⊗ X) ≫ G.map (λ_ X).hom) :
    μ F (𝟙_ C) X ≫ a (𝟙_ C ⊗ X) = (a (𝟙_ C) ⊗ₘ a X) ≫ μ G (𝟙_ C) X := by
  rw [← cancel_epi (ε F ▷ F.obj X), ← cancel_mono (G.map (λ_ X).hom)]
  simp only [Category.assoc]
  rw [← hl, family_leftUnitor_aux a h1 X]

/-- The two ways around the right unit triangles of `F` and `G`, for a family which is
compatible with the unit comparisons. -/
theorem family_rightUnitor_aux (h1 : ε F ≫ a (𝟙_ C) = ε G) (X : C) :
    F.obj X ◁ ε F ≫ μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom ≫ a X =
      F.obj X ◁ ε F ≫ (a X ⊗ₘ a (𝟙_ C)) ≫ μ G X (𝟙_ C) ≫ G.map (ρ_ X).hom := by
  calc F.obj X ◁ ε F ≫ μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom ≫ a X
      = a X ▷ 𝟙_ D ≫ (ρ_ _).hom := by
        rw [← Functor.LaxMonoidal.right_unitality_assoc, rightUnitor_naturality]
    _ = F.obj X ◁ ε F ≫ (a X ⊗ₘ a (𝟙_ C)) ≫ μ G X (𝟙_ C) ≫ G.map (ρ_ X).hom := by
        rw [tensorHom_def' (a X) (a (𝟙_ C)), Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, h1, whisker_exchange_assoc,
          ← Functor.LaxMonoidal.right_unitality]

/-- A family which is compatible with the unit comparisons and natural at the right unitor of
`X` is compatible with the tensor comparisons at `(X, 𝟙_ C)`. -/
theorem family_tensor_unit_right (h1 : ε F ≫ a (𝟙_ C) = ε G) (X : C)
    (hr : F.map (ρ_ X).hom ≫ a X = a (X ⊗ 𝟙_ C) ≫ G.map (ρ_ X).hom) :
    μ F X (𝟙_ C) ≫ a (X ⊗ 𝟙_ C) = (a X ⊗ₘ a (𝟙_ C)) ≫ μ G X (𝟙_ C) := by
  rw [← cancel_epi (F.obj X ◁ ε F), ← cancel_mono (G.map (ρ_ X).hom)]
  simp only [Category.assoc]
  rw [← hr, family_rightUnitor_aux a h1 X]

end Functor.Monoidal

/-- A family of morphisms `a X : F.obj X ⟶ G.obj X` between the values of two lax monoidal
functors is monoidal when it is compatible with the unit and the tensor comparisons.  These are
the two equations of a monoidal natural transformation; the family is not assumed natural. -/
structure IsMonoidalFamily {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (a : ∀ X, F.obj X ⟶ G.obj X) : Prop where
  /-- compatibility with the unit comparisons -/
  unit : ε F ≫ a (𝟙_ C) = ε G
  /-- compatibility with the tensor comparisons -/
  tensor (X Y : C) : μ F X Y ≫ a (X ⊗ Y) = (a X ⊗ₘ a Y) ≫ μ G X Y

/-- The components of a monoidal natural transformation form a monoidal family. -/
theorem NatTrans.IsMonoidal.isMonoidalFamily {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] : IsMonoidalFamily τ.app :=
  ⟨NatTrans.IsMonoidal.unit, fun _ _ => NatTrans.IsMonoidal.tensor _ _⟩

namespace IsMonoidalFamily

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] {a : ∀ X, F.obj X ⟶ G.obj X}

/-- The component of a monoidal family at the unit object. -/
theorem app_unit (ha : IsMonoidalFamily a) : a (𝟙_ C) = η F ≫ ε G := by
  rw [← ha.unit, Functor.Monoidal.η_ε_assoc]

/-- The component of a monoidal family at a tensor product. -/
theorem app_tensor (ha : IsMonoidalFamily a) (X Y : C) :
    a (X ⊗ Y) = δ F X Y ≫ (a X ⊗ₘ a Y) ≫ μ G X Y := by
  rw [← ha.tensor, Functor.Monoidal.δ_μ_assoc]

/-- A monoidal family commutes with the inverse tensor comparisons. -/
theorem app_tensor_comp_δ (ha : IsMonoidalFamily a) (X Y : C) :
    a (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a X ⊗ₘ a Y) := by
  rw [ha.app_tensor, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A monoidal family which is natural at `f` is natural at `Z ◁ f`. -/
theorem natural_whiskerLeft (ha : IsMonoidalFamily a) {X Y : C} {f : X ⟶ Y}
    (h : F.map f ≫ a Y = a X ≫ G.map f) (Z : C) :
    F.map (Z ◁ f) ≫ a (Z ⊗ Y) = a (Z ⊗ X) ≫ G.map (Z ◁ f) := by
  rw [ha.app_tensor, ha.app_tensor, ← δ_natural_right_assoc, Category.assoc, Category.assoc,
    ← μ_natural_right, tensorHom_def, tensorHom_def]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- A monoidal family which is natural at `f` is natural at `f ▷ Z`. -/
theorem natural_whiskerRight (ha : IsMonoidalFamily a) {X Y : C} {f : X ⟶ Y}
    (h : F.map f ≫ a Y = a X ≫ G.map f) (Z : C) :
    F.map (f ▷ Z) ≫ a (Y ⊗ Z) = a (X ⊗ Z) ≫ G.map (f ▷ Z) := by
  rw [ha.app_tensor, ha.app_tensor, ← δ_natural_left_assoc, Category.assoc, Category.assoc,
    ← μ_natural_left, tensorHom_def, tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, whisker_exchange_assoc]

/-- A monoidal family is natural at the associators. -/
theorem natural_associator_hom (ha : IsMonoidalFamily a) (X Y Z : C) :
    F.map (α_ X Y Z).hom ≫ a (X ⊗ Y ⊗ Z) = a ((X ⊗ Y) ⊗ Z) ≫ G.map (α_ X Y Z).hom := by
  rw [← cancel_epi (μ F (X ⊗ Y) Z), ← cancel_epi (μ F X Y ▷ F.obj Z),
    Functor.Monoidal.family_associator_aux a X Y Z (ha.tensor _ _) (ha.tensor _ _)
      (ha.tensor _ _), reassoc_of% ha.tensor (X ⊗ Y) Z]

/-- A monoidal family is natural at the left unitors. -/
theorem natural_leftUnitor_hom (ha : IsMonoidalFamily a) (X : C) :
    F.map (λ_ X).hom ≫ a X = a (𝟙_ C ⊗ X) ≫ G.map (λ_ X).hom := by
  rw [← cancel_epi (μ F (𝟙_ C) X), ← cancel_epi (ε F ▷ F.obj X),
    Functor.Monoidal.family_leftUnitor_aux a ha.unit X, reassoc_of% ha.tensor (𝟙_ C) X]

/-- A monoidal family is natural at the right unitors. -/
theorem natural_rightUnitor_hom (ha : IsMonoidalFamily a) (X : C) :
    F.map (ρ_ X).hom ≫ a X = a (X ⊗ 𝟙_ C) ≫ G.map (ρ_ X).hom := by
  rw [← cancel_epi (μ F X (𝟙_ C)), ← cancel_epi (F.obj X ◁ ε F),
    Functor.Monoidal.family_rightUnitor_aux a ha.unit X, reassoc_of% ha.tensor X (𝟙_ C)]

/-- A monoidal family which is natural at the evaluations of two exact pairings is natural at
the evaluation of their tensor product. -/
theorem natural_tensor_evaluation (ha : IsMonoidalFamily a) {X₁ X₂ Y₁ Y₂ : C}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    (h₁ : F.map (ε_ X₁ Y₁) ≫ a (𝟙_ C) = a (Y₁ ⊗ X₁) ≫ G.map (ε_ X₁ Y₁))
    (h₂ : F.map (ε_ X₂ Y₂) ≫ a (𝟙_ C) = a (Y₂ ⊗ X₂) ≫ G.map (ε_ X₂ Y₂)) :
    F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫ a (𝟙_ C) =
      a ((Y₂ ⊗ Y₁) ⊗ (X₁ ⊗ X₂)) ≫ G.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) := by
  rw [ExactPairing.tensor_evaluation_eq]
  have hα := Functor.family_natural_inv a (α_ Y₁ X₁ X₂) (ha.natural_associator_hom _ _ _)
  exact Functor.family_natural_comp a (ha.natural_associator_hom _ _ _)
    (Functor.family_natural_comp a (ha.natural_whiskerLeft hα Y₂)
      (Functor.family_natural_comp a (ha.natural_whiskerLeft (ha.natural_whiskerRight h₁ X₂) Y₂)
        (Functor.family_natural_comp a
          (ha.natural_whiskerLeft (ha.natural_leftUnitor_hom X₂) Y₂) h₂)))

/-- A monoidal family is natural at the evaluation of the pairing of the unit with itself. -/
theorem natural_unit_evaluation (ha : IsMonoidalFamily a) :
    F.map (ε_ (𝟙_ C) (𝟙_ C)) ≫ a (𝟙_ C) = a (𝟙_ C ⊗ 𝟙_ C) ≫ G.map (ε_ (𝟙_ C) (𝟙_ C)) :=
  ha.natural_rightUnitor_hom _

/-- A monoidal family is natural at the coevaluation of an exact pairing `(X, Y)` exactly when
its components at `X` and `Y` carry the coevaluation of the image pairing under `F` to that of
the image pairing under `G`. -/
theorem natural_coevaluation_iff (ha : IsMonoidalFamily a) (X Y : C) [ExactPairing X Y] :
    F.map (η_ X Y) ≫ a (X ⊗ Y) = a (𝟙_ C) ≫ G.map (η_ X Y) ↔
      (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (a X ⊗ₘ a Y) = ε G ≫ G.map (η_ X Y) ≫ δ G X Y := by
  constructor
  · intro h
    rw [Category.assoc, Category.assoc, ← ha.app_tensor_comp_δ, reassoc_of% h,
      reassoc_of% ha.unit]
  · intro h
    have h' := congrArg (fun k => η F ≫ k ≫ μ G X Y) h
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.δ_μ,
      Category.comp_id] at h'
    rw [ha.app_tensor, ha.app_unit, Category.assoc, h']

/-- A monoidal family is natural at the evaluation of an exact pairing `(X, Y)` exactly when
its components at `X` and `Y` carry the evaluation of the image pairing under `G` to that of
the image pairing under `F`. -/
theorem natural_evaluation_iff (ha : IsMonoidalFamily a) (X Y : C) [ExactPairing X Y] :
    F.map (ε_ X Y) ≫ a (𝟙_ C) = a (Y ⊗ X) ≫ G.map (ε_ X Y) ↔
      (a Y ⊗ₘ a X) ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G = μ F Y X ≫ F.map (ε_ X Y) ≫ η F := by
  constructor
  · intro h
    rw [← reassoc_of% ha.tensor Y X, ← reassoc_of% h, ha.app_unit, Category.assoc,
      Functor.Monoidal.ε_η, Category.comp_id]
  · intro h
    have h' := congrArg (fun k => δ F Y X ≫ k ≫ ε G) h
    simp only [Category.assoc, Functor.Monoidal.η_ε, Functor.Monoidal.δ_μ_assoc,
      Category.comp_id] at h'
    rw [ha.app_tensor, ha.app_unit, Category.assoc, Category.assoc, h']

end IsMonoidalFamily

namespace Functor.Monoidal

variable (F : C ⥤ D) [F.Monoidal] {X Y : C} [ExactPairing X Y] {A B : D} [ExactPairing A B]

/-- For a monoidal functor `F`, an exact pairing `(X, Y)` of the source and an exact pairing
`(A, B)` of the target, an isomorphism `F.obj X ≅ A` induces an isomorphism `F.obj Y ≅ B` of the
right partners, through the image pairing `(F.obj X, F.obj Y)`.  With the chosen right duals
this is the comparison of `F (Xᘁ)` with `(F X)ᘁ`. -/
def mapRightMateIso (c : F.obj X ≅ A) : F.obj Y ≅ B :=
  @ExactPairing.rightMateIso D _ _ (F.obj X) (F.obj Y) A B (mapExactPairing F X Y) _ c

/-- For a monoidal functor `F`, an exact pairing `(X, Y)` of the source and an exact pairing
`(A, B)` of the target, an isomorphism `F.obj Y ≅ B` induces an isomorphism `F.obj X ≅ A` of the
left partners, through the image pairing `(F.obj X, F.obj Y)`. -/
def mapMateIso (c : F.obj Y ≅ B) : F.obj X ≅ A :=
  @ExactPairing.mateIso D _ _ (F.obj X) (F.obj Y) A B (mapExactPairing F X Y) _ c

/-- An isomorphism `c : F.obj X ≅ A` and the induced isomorphism of right partners carry the
evaluation of `(A, B)` to the evaluation of the image pairing. -/
theorem mapRightMateIso_comp_evaluation (c : F.obj X ≅ A) :
    ((mapRightMateIso F c : F.obj Y ≅ B).hom ⊗ₘ c.hom) ≫ ε_ A B =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  @ExactPairing.rightMateIso_comp_evaluation D _ _ (F.obj X) (F.obj Y) A B
    (mapExactPairing F X Y) _ c

/-- The isomorphism of right partners induced by `c : F.obj X ≅ A` is the only morphism which,
together with `c`, carries the evaluation of `(A, B)` to the evaluation of the image pairing. -/
theorem eq_mapRightMateIso_hom (c : F.obj X ≅ A) (b : F.obj Y ⟶ B)
    (h : (b ⊗ₘ c.hom) ≫ ε_ A B = μ F Y X ≫ F.map (ε_ X Y) ≫ η F) :
    b = (mapRightMateIso F c).hom :=
  @ExactPairing.eq_rightMateIso_hom D _ _ (F.obj X) (F.obj Y) A B
    (mapExactPairing F X Y) _ c b h

/-- An isomorphism `c : F.obj Y ≅ B` and the induced isomorphism of left partners carry the
evaluation of `(A, B)` to the evaluation of the image pairing. -/
theorem mapMateIso_comp_evaluation (c : F.obj Y ≅ B) :
    (c.hom ⊗ₘ (mapMateIso F c : F.obj X ≅ A).hom) ≫ ε_ A B =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  @ExactPairing.mateIso_comp_evaluation D _ _ (F.obj X) (F.obj Y) A B
    (mapExactPairing F X Y) _ c

/-- The isomorphism of left partners induced by `c : F.obj Y ≅ B` is the only morphism which,
together with `c`, carries the evaluation of `(A, B)` to the evaluation of the image pairing. -/
theorem eq_mapMateIso_hom (c : F.obj Y ≅ B) (a : F.obj X ⟶ A)
    (h : (c.hom ⊗ₘ a) ≫ ε_ A B = μ F Y X ≫ F.map (ε_ X Y) ≫ η F) :
    a = (mapMateIso F c).hom :=
  @ExactPairing.eq_mateIso_hom D _ _ (F.obj X) (F.obj Y) A B
    (mapExactPairing F X Y) _ c a h

/-- The image under `F` of the evaluation of `(X, Y)`, in terms of an isomorphism
`c : F.obj X ≅ A`, the induced isomorphism of right partners and the evaluation of `(A, B)`. -/
theorem μ_comp_map_evaluation_eq_mapRightMateIso (c : F.obj X ≅ A) :
    μ F Y X ≫ F.map (ε_ X Y) =
      ((mapRightMateIso F c : F.obj Y ≅ B).hom ⊗ₘ c.hom) ≫ ε_ A B ≫ ε F := by
  rw [reassoc_of% mapRightMateIso_comp_evaluation F c]
  simp

/-- A morphism `b : F.obj Y ⟶ B` which, together with `c : F.obj X ≅ A`, expresses the image
under `F` of the evaluation of `(X, Y)` through the evaluation of `(A, B)` is the induced
isomorphism of right partners. -/
theorem eq_mapRightMateIso_hom_of_μ_comp_map_evaluation (c : F.obj X ≅ A) (b : F.obj Y ⟶ B)
    (h : μ F Y X ≫ F.map (ε_ X Y) = (b ⊗ₘ c.hom) ≫ ε_ A B ≫ ε F) :
    b = (mapRightMateIso F c).hom := by
  refine eq_mapRightMateIso_hom F c b ?_
  rw [reassoc_of% h]
  simp

/-- The image under `F` of the evaluation of `(X, Y)`, in terms of an isomorphism
`c : F.obj Y ≅ B`, the induced isomorphism of left partners and the evaluation of `(A, B)`. -/
theorem μ_comp_map_evaluation_eq_mapMateIso (c : F.obj Y ≅ B) :
    μ F Y X ≫ F.map (ε_ X Y) =
      (c.hom ⊗ₘ (mapMateIso F c : F.obj X ≅ A).hom) ≫ ε_ A B ≫ ε F := by
  rw [reassoc_of% mapMateIso_comp_evaluation F c]
  simp

/-- A morphism `a : F.obj X ⟶ A` which, together with `c : F.obj Y ≅ B`, expresses the image
under `F` of the evaluation of `(X, Y)` through the evaluation of `(A, B)` is the induced
isomorphism of left partners. -/
theorem eq_mapMateIso_hom_of_μ_comp_map_evaluation (c : F.obj Y ≅ B) (a : F.obj X ⟶ A)
    (h : μ F Y X ≫ F.map (ε_ X Y) = (c.hom ⊗ₘ a) ≫ ε_ A B ≫ ε F) :
    a = (mapMateIso F c).hom := by
  refine eq_mapMateIso_hom F c a ?_
  rw [reassoc_of% h]
  simp

end Functor.Monoidal

namespace IsMonoidalFamily

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] {a : ∀ X, F.obj X ⟶ G.obj X}
  {X Y : C} [ExactPairing X Y] {A B : D} [ExactPairing A B]

/-- A monoidal family which is natural at the evaluation of an exact pairing `(X, Y)` and matches
two isomorphisms `F.obj X ≅ A` and `G.obj X ≅ A` matches the induced isomorphisms of the right
partners. -/
theorem app_comp_mapRightMateIso (ha : IsMonoidalFamily a)
    (hε : F.map (ε_ X Y) ≫ a (𝟙_ C) = a (Y ⊗ X) ≫ G.map (ε_ X Y))
    (cF : F.obj X ≅ A) (cG : G.obj X ≅ A) (h : a X ≫ cG.hom = cF.hom) :
    a Y ≫ (Functor.Monoidal.mapRightMateIso G cG : G.obj Y ≅ B).hom =
      (Functor.Monoidal.mapRightMateIso F cF).hom := by
  refine Functor.Monoidal.eq_mapRightMateIso_hom F cF _ ?_
  rw [← h, ← tensorHom_comp_tensorHom, Category.assoc,
    Functor.Monoidal.mapRightMateIso_comp_evaluation G cG]
  exact (ha.natural_evaluation_iff X Y).mp hε

/-- A monoidal family which is natural at the evaluation of an exact pairing `(X, Y)` and matches
two isomorphisms `F.obj Y ≅ B` and `G.obj Y ≅ B` matches the induced isomorphisms of the left
partners. -/
theorem app_comp_mapMateIso (ha : IsMonoidalFamily a)
    (hε : F.map (ε_ X Y) ≫ a (𝟙_ C) = a (Y ⊗ X) ≫ G.map (ε_ X Y))
    (cF : F.obj Y ≅ B) (cG : G.obj Y ≅ B) (h : a Y ≫ cG.hom = cF.hom) :
    a X ≫ (Functor.Monoidal.mapMateIso G cG : G.obj X ≅ A).hom =
      (Functor.Monoidal.mapMateIso F cF).hom := by
  refine Functor.Monoidal.eq_mapMateIso_hom F cF _ ?_
  rw [← h, ← tensorHom_comp_tensorHom, Category.assoc,
    Functor.Monoidal.mapMateIso_comp_evaluation G cG]
  exact (ha.natural_evaluation_iff X Y).mp hε

end IsMonoidalFamily

namespace NatTrans.IsMonoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- The component at `Y` of a monoidal natural transformation between monoidal functors is an
isomorphism as soon as `Y` has a left dual `X`. -/
theorem isIso_app_of_exactPairing_right (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (X Y : C)
    [ExactPairing X Y] : IsIso (τ.app Y) := by
  let _ := Functor.Monoidal.mapExactPairing F X Y
  let _ := Functor.Monoidal.mapExactPairing G X Y
  have h₁ : η_ (F.obj X) (F.obj Y) ≫ (τ.app X ⊗ₘ τ.app Y) = η_ (G.obj X) (G.obj Y) :=
    ((isMonoidalFamily τ).natural_coevaluation_iff X Y).mp (τ.naturality _)
  have h₂ : (τ.app Y ⊗ₘ τ.app X) ≫ ε_ (G.obj X) (G.obj Y) = ε_ (F.obj X) (F.obj Y) :=
    ((isMonoidalFamily τ).natural_evaluation_iff X Y).mp (τ.naturality _)
  exact ⟨⟨ExactPairing.rightMate (τ.app X), ExactPairing.hom_comp_rightMate _ _ h₂,
    ExactPairing.rightMate_comp_hom _ _ h₁⟩⟩

/-- Two monoidal natural transformations between monoidal functors which agree at an object `X`
agree at every right dual `Y` of `X`. -/
theorem app_eq_of_exactPairing_left (α β : F ⟶ G) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (X Y : C) [ExactPairing X Y] (h : α.app X = β.app X) : α.app Y = β.app Y := by
  let _ := Functor.Monoidal.mapExactPairing F X Y
  let _ := Functor.Monoidal.mapExactPairing G X Y
  have := isIso_app_of_exactPairing α X Y
  have hα : (α.app Y ⊗ₘ (asIso (α.app X)).hom) ≫ ε_ (G.obj X) (G.obj Y) =
      ε_ (F.obj X) (F.obj Y) :=
    ((isMonoidalFamily α).natural_evaluation_iff X Y).mp (α.naturality _)
  have hβ : (β.app Y ⊗ₘ (asIso (α.app X)).hom) ≫ ε_ (G.obj X) (G.obj Y) =
      ε_ (F.obj X) (F.obj Y) := by
    rw [asIso_hom, h]
    exact ((isMonoidalFamily β).natural_evaluation_iff X Y).mp (β.naturality _)
  rw [ExactPairing.eq_rightMateIso_hom _ _ hα, ExactPairing.eq_rightMateIso_hom _ _ hβ]

/-- Two monoidal natural transformations between monoidal functors which agree at an object `Y`
agree at every left dual `X` of `Y`. -/
theorem app_eq_of_exactPairing_right (α β : F ⟶ G) [NatTrans.IsMonoidal α]
    [NatTrans.IsMonoidal β] (X Y : C) [ExactPairing X Y] (h : α.app Y = β.app Y) :
    α.app X = β.app X := by
  let _ := Functor.Monoidal.mapExactPairing F X Y
  let _ := Functor.Monoidal.mapExactPairing G X Y
  have := isIso_app_of_exactPairing_right α X Y
  have hα : ((asIso (α.app Y)).hom ⊗ₘ α.app X) ≫ ε_ (G.obj X) (G.obj Y) =
      ε_ (F.obj X) (F.obj Y) :=
    ((isMonoidalFamily α).natural_evaluation_iff X Y).mp (α.naturality _)
  have hβ : ((asIso (α.app Y)).hom ⊗ₘ β.app X) ≫ ε_ (G.obj X) (G.obj Y) =
      ε_ (F.obj X) (F.obj Y) := by
    rw [asIso_hom, h]
    exact ((isMonoidalFamily β).natural_evaluation_iff X Y).mp (β.naturality _)
  rw [ExactPairing.eq_mateIso_hom _ _ hα, ExactPairing.eq_mateIso_hom _ _ hβ]

end NatTrans.IsMonoidal

end CategoryTheory
