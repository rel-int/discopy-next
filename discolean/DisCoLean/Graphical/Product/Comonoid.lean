import DisCoLean.Graphical.Object
import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# Commutative comonoids in a symmetric monoidal category

What Mathlib does not state about them: the structural morphisms are morphisms of
comonoids, and so are the two maps of a commutative comonoid. The tensor of comonoids,
and that it is commutative, is in Mathlib.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory ComonObj

variable {D : Type*} [Category* D] [MonoidalCategory D]

section Braided

  variable [BraidedCategory D] (A B C : D) [ComonObj A] [ComonObj B] [ComonObj C]

  attribute [local instance] ComonObj.instTensorUnit

  theorem comon_associator : IsComonHom (α_ A B C).hom := by
    have e : ((α_ (Comon.mk A) (Comon.mk B) (Comon.mk C)).hom).hom = (α_ A B C).hom :=
      (Comon.monoidal_associator_hom_hom _ _ _ _).trans
        (show 𝟙 (A ⊗ B) ▷ C ≫ (α_ A B C).hom ≫ A ◁ 𝟙 (B ⊗ C) = _ by simp)
    exact e ▸ ((α_ (Comon.mk A) (Comon.mk B) (Comon.mk C)).hom).isComonHom_hom

  theorem comon_associator_inv : IsComonHom (α_ A B C).inv := by
    have e : ((α_ (Comon.mk A) (Comon.mk B) (Comon.mk C)).inv).hom = (α_ A B C).inv :=
      (Comon.monoidal_associator_inv_hom _ _ _ _).trans
        (show A ◁ 𝟙 (B ⊗ C) ≫ (α_ A B C).inv ≫ 𝟙 (A ⊗ B) ▷ C = _ by simp)
    exact e ▸ ((α_ (Comon.mk A) (Comon.mk B) (Comon.mk C)).inv).isComonHom_hom

  theorem comon_leftUnitor : IsComonHom (λ_ A).hom := by
    have e : ((λ_ (Comon.mk A)).hom).hom = (λ_ A).hom :=
      (Comon.monoidal_leftUnitor_hom_hom _ _).trans (show 𝟙 (𝟙_ D) ▷ A ≫ (λ_ A).hom = _ by simp)
    exact e ▸ ((λ_ (Comon.mk A)).hom).isComonHom_hom

  theorem comon_leftUnitor_inv : IsComonHom (λ_ A).inv := by
    have e : ((λ_ (Comon.mk A)).inv).hom = (λ_ A).inv :=
      (Comon.monoidal_leftUnitor_inv_hom _ _).trans (show (λ_ A).inv ≫ 𝟙 (𝟙_ D) ▷ A = _ by simp)
    exact e ▸ ((λ_ (Comon.mk A)).inv).isComonHom_hom

  theorem comon_rightUnitor : IsComonHom (ρ_ A).hom := by
    have e : ((ρ_ (Comon.mk A)).hom).hom = (ρ_ A).hom :=
      (Comon.monoidal_rightUnitor_hom_hom _ _).trans (show A ◁ 𝟙 (𝟙_ D) ≫ (ρ_ A).hom = _ by simp)
    exact e ▸ ((ρ_ (Comon.mk A)).hom).isComonHom_hom

  theorem comon_rightUnitor_inv : IsComonHom (ρ_ A).inv := by
    have e : ((ρ_ (Comon.mk A)).inv).hom = (ρ_ A).inv :=
      (Comon.monoidal_rightUnitor_inv_hom _ _).trans (show (ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ D) = _ by simp)
    exact e ▸ ((ρ_ (Comon.mk A)).inv).isComonHom_hom

  theorem comon_tensorHom {A B A' B' : D} [ComonObj A] [ComonObj B] [ComonObj A'] [ComonObj B']
      (f : A ⟶ B) (g : A' ⟶ B') (hf : IsComonHom f) (hg : IsComonHom g) : IsComonHom (f ⊗ₘ g) := by
    let f' : Comon.mk A ⟶ Comon.mk B := Comon.Hom.mk f
    let g' : Comon.mk A' ⟶ Comon.mk B' := Comon.Hom.mk g
    have h := (f' ⊗ₘ g').isComonHom_hom
    simp only [Comon.monoidal_tensorHom_hom] at h
    exact h

end Braided

variable [SymmetricCategory D]

/-- Swapping two pairs of wires, then the middle two, is swapping the middle two, then each pair. -/
theorem braiding_tensorμ (A B : D) : (β_ (A ⊗ A) (B ⊗ B)).hom ≫ tensorμ B B A A =
    tensorμ A A B B ≫ ((β_ A B).hom ⊗ₘ (β_ A B).hom) := by
  let X : Obj Bool := .of true
  let Y : Obj Bool := .of false
  let middle (W X Y Z : Obj Bool) :
      Sym (.tensor (.tensor W X) (.tensor Y Z)) (.tensor (.tensor W Y) (.tensor X Z)) :=
    .comp (.assoc W X (.tensor Y Z)) (.comp (.whiskerLeft W (.assocInv X Y Z))
      (.comp (.whiskerLeft W (.whiskerRight (.braid X Y) Z)) (.comp (.whiskerLeft W (.assoc Y X Z))
        (.assocInv W Y (.tensor X Z)))))
  have h := Sym.eval_eq (fun b => if b then A else B)
    (.comp (.braid (.tensor X X) (.tensor Y Y)) (middle Y Y X X))
    (.comp (middle X X Y Y) (.comp (.whiskerRight (.braid X Y) _) (.whiskerLeft _ (.braid X Y))))
    (by refine Equiv.ext ?_; rintro ((_ | _) | (_ | _)) <;> rfl)
  exact h.trans (congrArg (tensorμ A A B B ≫ ·) (tensorHom_def _ _).symm)

theorem comon_braiding (A B : D) [ComonObj A] [ComonObj B] : IsComonHom (β_ A B).hom where
  hom_counit := by
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, ← BraidedCategory.braiding_naturality_assoc,
      braiding_leftUnitor, unitors_equal]
  hom_comul := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← BraidedCategory.braiding_naturality_assoc,
      braiding_tensorμ, Category.assoc]

section Commutative

variable (A : D) [ComonObj A] [IsCommComonObj A]

/-- Copying twice, then swapping the middle two copies, is copying twice. -/
theorem comul_comul_tensorμ : Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) ≫ tensorμ A A A A = Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) := by
  have key : Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) ≫ (α_ A A (A ⊗ A)).hom = Δ[A] ≫ A ◁ (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom) := by
    rw [tensorHom_def, tensor_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← comul_assoc_assoc, ← MonoidalCategory.whiskerLeft_comp, comul_assoc]
  have swap : Δ[A] ≫ Δ[A] ▷ A ≫ (β_ A A).hom ▷ A = Δ[A] ≫ Δ[A] ▷ A := by
    rw [← comp_whiskerRight, IsCommComonObj.comul_comm]
  have h : Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) ≫ tensorμ A A A A = (Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) ≫ (α_ A A (A ⊗ A)).hom) ≫
      (A ◁ ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom)) ≫ (α_ A A (A ⊗ A)).inv := by
    simp [tensorμ]
  have k : Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) = (Δ[A] ≫ (Δ[A] ⊗ₘ Δ[A]) ≫ (α_ A A (A ⊗ A)).hom) ≫ (α_ A A (A ⊗ A)).inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, k, key]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% swap]

theorem comon_comul : IsComonHom Δ[A] where
  hom_counit := by
    rw [Comon.tensorObj_counit, tensorHom_def, Category.assoc, leftUnitor_naturality]
    simp
  hom_comul := by rw [Comon.tensorObj_comul, comul_comul_tensorμ]

end Commutative

attribute [local instance] ComonObj.instTensorUnit in
omit [SymmetricCategory D] in
theorem comon_counit (A : D) [ComonObj A] : IsComonHom ε[A] where
  hom_counit := Category.comp_id _
  hom_comul := by
    change ε[A] ≫ (λ_ _).inv = _
    rw [tensorHom_def, ← Category.assoc, counit_comul]
    simp

end DisCoLean.Graphical
