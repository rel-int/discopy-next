import DisCoLean.Graphical.Compact.Term

/-!
# Compact closed categories are traced

The canonical trace of a compact closed category: a wire that leaves on the right
comes back on the left through the unit and the counit of its dual. This is
Section 5.1 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), in the symmetric case. The trace does not depend on
the dual that is chosen (`dualTrace_slide` with an identity), so the trace on a
tensor can be computed with the tensor of the duals.
-/

namespace DisCoLean.Graphical.Compact

open CategoryTheory MonoidalCategory

universe u v

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  {A A' B B' C C' X Y : D}

/-- The counit with the object first. -/
def cap (X : D) [HasRightDual X] : X ⊗ Xᘁ ⟶ 𝟙_ D := (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

/-- The trace along a chosen dual. -/
def dualTrace (X : D) [HasRightDual X] (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫ B ◁ cap X ≫ (ρ_ B).hom

theorem dualTrace_tighten [HasRightDual X] (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B') :
    dualTrace X (g ▷ X ≫ f ≫ h ▷ X) = g ≫ dualTrace X f ≫ h := by
  have h1 : (ρ_ A').inv ≫ A' ◁ η_ X Xᘁ ≫ (α_ A' X Xᘁ).inv ≫ g ▷ X ▷ Xᘁ =
      g ≫ (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  have h2 : h ▷ X ▷ Xᘁ ≫ (α_ B' X Xᘁ).hom ≫ B' ◁ cap X ≫ (ρ_ B').hom =
      (α_ B X Xᘁ).hom ≫ B ◁ cap X ≫ (ρ_ B).hom ≫ h := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [dualTrace, comp_whiskerRight, Category.assoc, h2]
  simp only [← Category.assoc] at h1 ⊢
  rw [h1]

theorem dualTrace_slide [HasRightDual X] [HasRightDual Y] (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X) :
    dualTrace Y (A ◁ g ≫ f) = dualTrace X (f ≫ B ◁ g) := by
  have h1 : η_ Y Yᘁ ≫ g ▷ Yᘁ = η_ X Xᘁ ≫ X ◁ (gᘁ) := (coevaluation_comp_rightAdjointMate g).symm
  have h2 : g ▷ Xᘁ ≫ cap X = Y ◁ (gᘁ) ≫ cap Y := by
    simp only [cap]
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc,
      rightAdjointMate_comp_evaluation]
  have e1 : A ◁ η_ Y Yᘁ ≫ (α_ A Y Yᘁ).inv ≫ (A ◁ g) ▷ Yᘁ =
      A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ (A ⊗ X) ◁ (gᘁ) := by
    rw [← associator_inv_naturality_middle, ← associator_inv_naturality_right,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h1]
  have e2 : (B ◁ g) ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫ B ◁ cap X =
      (B ⊗ Y) ◁ (gᘁ) ≫ (α_ B Y Yᘁ).hom ≫ B ◁ cap Y := by
    rw [associator_naturality_middle_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, h2]
  simp only [dualTrace, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e1, whisker_exchange_assoc, reassoc_of% e2]

/-- The trace does not depend on the dual. -/
theorem dualTrace_eq (h k : HasRightDual X) (f : A ⊗ X ⟶ B ⊗ X) :
    @dualTrace _ _ _ _ _ _ X h f = @dualTrace _ _ _ _ _ _ X k f := by
  simpa using @dualTrace_slide _ _ _ _ _ _ X X k h f (𝟙 X)

theorem dualTrace_unit [h : HasRightDual (𝟙_ D)] (f : A ⊗ 𝟙_ D ⟶ B ⊗ 𝟙_ D) :
    dualTrace (𝟙_ D) f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom := by
  rw [dualTrace_eq h hasRightDualUnit]
  have h1 : (@cap D _ _ _ (𝟙_ D) hasRightDualUnit) = (ρ_ (𝟙_ D)).hom := by
    change (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (ρ_ (𝟙_ D)).hom = _
    rw [braiding_tensorUnit_left]; monoidal
  have h2 : @ExactPairing.coevaluation D _ _ (𝟙_ D) (𝟙_ D) (@HasRightDual.exact D _ _ (𝟙_ D) hasRightDualUnit) =
      (ρ_ (𝟙_ D)).inv := rfl
  have h3 : (ρ_ A).inv ≫ A ◁ (ρ_ (𝟙_ D)).inv ≫ (α_ A (𝟙_ D) (𝟙_ D)).inv ≫ f ▷ (𝟙_ D) ≫
      (α_ B (𝟙_ D) (𝟙_ D)).hom ≫ B ◁ (ρ_ (𝟙_ D)).hom ≫ (ρ_ B).hom = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom := by
    monoidal
  exact (congrArg₂ (fun a b => (ρ_ A).inv ≫ A ◁ a ≫ (α_ A (𝟙_ D) (𝟙_ D)).inv ≫ f ▷ (𝟙_ D) ≫
      (α_ B (𝟙_ D) (𝟙_ D)).hom ≫ B ◁ b ≫ (ρ_ B).hom) h2 h1).trans h3

theorem dualTrace_strength [HasRightDual X] (g : C ⟶ C') (f : A ⊗ X ⟶ B ⊗ X) :
    dualTrace X ((α_ C A X).hom ≫ (g ⊗ₘ f) ≫ (α_ C' B X).inv) = g ⊗ₘ dualTrace X f := by
  have h : (α_ C A X).hom ≫ (g ⊗ₘ f) ≫ (α_ C' B X).inv =
      (g ▷ A) ▷ X ≫ ((α_ C' A X).hom ≫ C' ◁ f ≫ (α_ C' B X).inv) ≫ 𝟙 _ ▷ X := by
    simp only [tensorHom_def]; monoidal
  rw [h, dualTrace_tighten, tensorHom_def, Category.comp_id]
  simp only [dualTrace]; monoidal

theorem dualTrace_yank [HasRightDual X] : dualTrace X (β_ X X).hom = 𝟙 X := by
  have h : X ◁ η_ X Xᘁ ≫ (α_ X X Xᘁ).inv ≫ (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom ≫ X ◁ (β_ X Xᘁ).hom =
      (β_ X (𝟙_ D)).hom ≫ η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom]
    simp
  simp only [dualTrace, cap, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, ExactPairing.evaluation_coevaluation_assoc, braiding_tensorUnit_right]
  simp

/-- The counit of a tensor, one factor inside the other. -/
theorem cap_tensor [HasRightDual X] [HasRightDual Y] :
    @cap _ _ _ _ (X ⊗ Y) hasRightDualTensor =
      (α_ X Y (Yᘁ ⊗ Xᘁ)).hom ≫ X ◁ ((α_ Y Yᘁ Xᘁ).inv ≫ cap Y ▷ Xᘁ ≫ (λ_ Xᘁ).hom) ≫ cap X := by
  let F : Fin 4 → D := fun | 0 => X | 1 => Y | 2 => Yᘁ | 3 => Xᘁ
  let x : Graphical.Obj (Fin 4) := .of 0
  let y : Graphical.Obj (Fin 4) := .of 1
  let y' : Graphical.Obj (Fin 4) := .of 2
  let x' : Graphical.Obj (Fin 4) := .of 3
  have hp : (Sym.comp (.braid (.tensor x y) (.tensor y' x')) (.comp (.assoc y' x' (.tensor x y))
      (.comp (.whiskerLeft y' (.assocInv x' x y)) (.comp (.assocInv y' (.tensor x' x) y)
      (.comp (.whiskerRight (.braid y' (.tensor x' x)) y) (.assoc (.tensor x' x) y' y)))))).eval F =
    (Sym.comp (.assoc x y (.tensor y' x')) (.comp (.whiskerLeft x (.assocInv y y' x'))
      (.comp (.whiskerLeft x (.whiskerRight (.braid y y') x')) (.comp (.whiskerLeft x (.braid (.tensor y' y) x'))
      (.comp (.assocInv x x' (.tensor y' y)) (.whiskerRight (.braid x x') (.tensor y' y))))))).eval F :=
    Sym.eval_eq F _ _ (Equiv.ext (by rintro ((_ | _) | (_ | _)) <;> rfl))
  have h1 : ∀ c : Xᘁ ⊗ X ⟶ 𝟙_ D, Yᘁ ◁ (c ▷ Y) = (α_ Yᘁ (Xᘁ ⊗ X) Y).inv ≫ (β_ Yᘁ (Xᘁ ⊗ X)).hom ▷ Y ≫
      (α_ (Xᘁ ⊗ X) Yᘁ Y).hom ≫ c ▷ (Yᘁ ⊗ Y) ≫ (λ_ (Yᘁ ⊗ Y)).hom ≫ Yᘁ ◁ (λ_ Y).inv := by
    intro c
    have : c ▷ (Yᘁ ⊗ Y) = (α_ (Xᘁ ⊗ X) Yᘁ Y).inv ≫ (c ▷ Yᘁ) ▷ Y ≫ (α_ (𝟙_ D) Yᘁ Y).hom := by monoidal
    rw [this]; simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    monoidal
  have h2 : ∀ d : Yᘁ ⊗ Y ⟶ 𝟙_ D, X ◁ (d ▷ Xᘁ ≫ (λ_ Xᘁ).hom) = X ◁ (β_ (Yᘁ ⊗ Y) Xᘁ).hom ≫
      (α_ X Xᘁ (Yᘁ ⊗ Y)).inv ≫ (X ⊗ Xᘁ) ◁ d ≫ (ρ_ (X ⊗ Xᘁ)).hom := by
    intro d
    have : (X ⊗ Xᘁ) ◁ d = (α_ X Xᘁ (Yᘁ ⊗ Y)).hom ≫ X ◁ (Xᘁ ◁ d) ≫ (α_ X Xᘁ (𝟙_ D)).inv := by monoidal
    rw [this]; simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      ← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
    monoidal
  have hp' : (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫ (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫ Yᘁ ◁ (α_ Xᘁ X Y).inv ≫
      (α_ Yᘁ (Xᘁ ⊗ X) Y).inv ≫ (β_ Yᘁ (Xᘁ ⊗ X)).hom ▷ Y ≫ (α_ (Xᘁ ⊗ X) Yᘁ Y).hom =
      (α_ X Y (Yᘁ ⊗ Xᘁ)).hom ≫ X ◁ (α_ Y Yᘁ Xᘁ).inv ≫ X ◁ (β_ Y Yᘁ).hom ▷ Xᘁ ≫
      X ◁ (β_ (Yᘁ ⊗ Y) Xᘁ).hom ≫ (α_ X Xᘁ (Yᘁ ⊗ Y)).inv ≫ (β_ X Xᘁ).hom ▷ (Yᘁ ⊗ Y) := hp
  have lhs : @cap _ _ _ _ (X ⊗ Y) hasRightDualTensor = (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
      (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫ Yᘁ ◁ (α_ Xᘁ X Y).inv ≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ≫ Yᘁ ◁ (λ_ Y).hom ≫
      ε_ Y Yᘁ := by
    change _ ≫ (𝟙 ((Yᘁ ⊗ Xᘁ) ⊗ (X ⊗ Y)) ⊗≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ ε_ Y Yᘁ) = _
    congr 1; monoidal
  rw [lhs, h1]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% hp']
  have h3 : X ◁ ((α_ Y Yᘁ Xᘁ).inv ≫ cap Y ▷ Xᘁ ≫ (λ_ Xᘁ).hom) =
      X ◁ (α_ Y Yᘁ Xᘁ).inv ≫ X ◁ (β_ Y Yᘁ).hom ▷ Xᘁ ≫ X ◁ (ε_ Y Yᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom) := by
    simp only [cap, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [h3, h2]
  simp only [cap, Category.assoc]
  congr 4
  rw [← rightUnitor_naturality_assoc, whisker_exchange_assoc, ← rightUnitor_naturality]
  have h4 : ε_ X Xᘁ ▷ (Yᘁ ⊗ Y) ≫ (λ_ (Yᘁ ⊗ Y)).hom ≫ ε_ Y Yᘁ =
      (Xᘁ ⊗ X) ◁ ε_ Y Yᘁ ≫ ε_ X Xᘁ ▷ 𝟙_ D ≫ (ρ_ (𝟙_ D)).hom := by
    rw [whisker_exchange_assoc, ← leftUnitor_naturality]; monoidal
  rw [h4]

theorem dualTrace_tensor [HasRightDual X] [HasRightDual Y] [h : HasRightDual (X ⊗ Y)]
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    dualTrace (X ⊗ Y) f = dualTrace X (dualTrace Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) := by
  rw [dualTrace_eq h hasRightDualTensor]
  change _ ≫ A ◁ (@ExactPairing.coevaluation D _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) ≫ _ = _
  rw [ExactPairing.tensor_coevaluation]
  have hc := cap_tensor (X := X) (Y := Y)
  change _ ≫ _ ≫ _ ≫ f ▷ (Yᘁ ⊗ Xᘁ) ≫ _ ≫ B ◁ (@cap _ _ _ _ (X ⊗ Y) hasRightDualTensor) ≫ _ = _
  rw [hc]
  simp only [dualTrace]
  monoidal

/-- **A compact closed category is a symmetric traced category.** -/
@[implicit_reducible]
def traced [LeftRigidCategory D] : Traced D :=
  have : ∀ X : D, HasRightDual X := fun _ => BraidedCategory.hasRightDualOfHasLeftDual
  { trace := fun X f => dualTrace X f
    tighten := dualTrace_tighten
    slide := dualTrace_slide
    trace_unit := dualTrace_unit
    trace_tensor := dualTrace_tensor
    strength := dualTrace_strength
    yank := fun _ => dualTrace_yank }

end DisCoLean.Graphical.Compact
