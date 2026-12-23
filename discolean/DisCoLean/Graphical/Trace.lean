import DisCoLean.Graphical.Term

/-!
# Calculus in a symmetric traced category

What the axioms of `Traced` give for the normal form of
`DisCoLean.Graphical.Completeness`: composition from tensor and trace, two
traces in either order, two traces side by side as one, and the action of a
closed diagram, `act`, that floats out of everything.
-/

namespace DisCoLean.Graphical.Traced

open CategoryTheory MonoidalCategory

universe u v

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] [Traced D]
  {A A' B B' X Y Z U V : D}

theorem comp_trace (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) : g ≫ trace X f = trace X (g ▷ X ≫ f) := by
  simpa using (tighten g f (𝟙 B)).symm

theorem trace_comp (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B') : trace X f ≫ h = trace X (f ≫ h ▷ X) := by
  simpa using (tighten (𝟙 A) f h).symm

/-- A morphism as a trace around itself. -/
theorem trace_self (t : A ⟶ B) : trace A (A ◁ t ≫ (β_ A B).hom) = t := by
  rw [BraidedCategory.braiding_naturality_right, ← trace_comp, yank, Category.id_comp]

/-- Yanking beside a wire. -/
theorem trace_beside (A X : D) :
    trace X ((α_ A X X).hom ≫ A ◁ (β_ X X).hom ≫ (α_ A X X).inv) = 𝟙 (A ⊗ X) := by
  rw [← id_tensorHom, strength, yank, id_tensorHom_id]

/-- Composition from tensor and trace. -/
theorem comp_eq_trace (t : X ⟶ Y) (t' : Y ⟶ Z) :
    trace Y ((t ⊗ₘ t') ≫ (β_ Y Z).hom) = t ≫ t' := by
  rw [tensorHom_def, Category.assoc, ← comp_trace, trace_self]

/-- Two traces as one. -/
theorem trace_trace (f : (A ⊗ U) ⊗ V ⟶ (B ⊗ U) ⊗ V) :
    trace U (trace V f) = trace (U ⊗ V) ((α_ A U V).inv ≫ f ≫ (α_ B U V).hom) := by
  rw [trace_tensor]; simp

/-- Two traces in the other order. -/
theorem exchange (f : (A ⊗ U) ⊗ V ⟶ (B ⊗ U) ⊗ V) :
    trace U (trace V f) = trace V (trace U
      (((α_ A V U).hom ≫ A ◁ (β_ V U).hom ≫ (α_ A U V).inv) ≫ f ≫
        ((α_ B U V).hom ≫ B ◁ (β_ U V).hom ≫ (α_ B V U).inv))) := by
  have h := slide (A := A) (B := B)
    (A ◁ (β_ V U).hom ≫ (α_ A U V).inv ≫ f ≫ (α_ B U V).hom) (β_ U V).hom
  rw [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp] at h
  rw [trace_trace, h, trace_tensor]
  simp only [Category.assoc]

omit [Traced D] in
/-- The symmetry in `exchange` is natural. -/
theorem exchange_natural (b : V ⟶ X) :
    ((α_ A V U).hom ≫ A ◁ (β_ V U).hom ≫ (α_ A U V).inv) ≫ (A ⊗ U) ◁ b =
      (A ◁ b) ▷ U ≫ (α_ A X U).hom ≫ A ◁ (β_ X U).hom ≫ (α_ A U X).inv := by
  have h : (A ◁ b) ▷ U ≫ (α_ A X U).hom ≫ A ◁ (β_ X U).hom ≫ (α_ A U X).inv =
      (α_ A V U).hom ≫ A ◁ (b ▷ U ≫ (β_ X U).hom) ≫ (α_ A U X).inv := by monoidal
  rw [h, BraidedCategory.braiding_naturality_left]; monoidal

omit [Traced D] in
theorem exchange_row {C W : D} (b : V ⟶ X) (f : (A ⊗ U) ⊗ X ⟶ C) (q : C ⟶ W) :
    ((α_ A V U).hom ≫ A ◁ (β_ V U).hom ≫ (α_ A U V).inv) ≫ ((A ⊗ U) ◁ b ≫ f) ≫ q =
      (A ◁ b) ▷ U ≫ ((α_ A X U).hom ≫ A ◁ (β_ X U).hom ≫ (α_ A U X).inv) ≫ f ≫ q := by
  have h := congrArg (· ≫ f ≫ q) (exchange_natural (A := A) (U := U) b)
  simp only [Category.assoc] at h ⊢
  exact h

/-! ### Closed diagrams -/

/-- A closed diagram beside a morphism. -/
def act (s : 𝟙_ D ⟶ 𝟙_ D) (g : X ⟶ Y) : X ⟶ Y := (λ_ X).inv ≫ (s ⊗ₘ g) ≫ (λ_ Y).hom

omit [SymmetricCategory D] [Traced D] in
theorem act_comp (s : 𝟙_ D ⟶ 𝟙_ D) (g : X ⟶ Y) (h : Y ⟶ Z) : act s g ≫ h = act s (g ≫ h) := by
  simp only [act, tensorHom_def]; monoidal

omit [SymmetricCategory D] [Traced D] in
theorem comp_act (s : 𝟙_ D ⟶ 𝟙_ D) (h : X ⟶ Y) (g : Y ⟶ Z) : h ≫ act s g = act s (h ≫ g) := by
  simp only [act, tensorHom_def']; monoidal

omit [SymmetricCategory D] [Traced D] in
theorem act_act (s t : 𝟙_ D ⟶ 𝟙_ D) (g : X ⟶ Y) : act s (act t g) = act t (act s g) := by
  have h : ∀ (r : 𝟙_ D ⟶ 𝟙_ D) {W : D} (k : X ⟶ W), act r k = act r (𝟙 X) ≫ k := fun r W k => by
    rw [act_comp, Category.id_comp]
  rw [h s (act t g), comp_act, ← h s g]

omit [SymmetricCategory D] [Traced D] in
theorem act_tensor (s : 𝟙_ D ⟶ 𝟙_ D) (g : X ⟶ Y) (h : A ⟶ B) :
    act s g ⊗ₘ h = act s (g ⊗ₘ h) := by
  simp only [act, tensorHom_def]; monoidal

omit [Traced D] in
/-- The tensor in the other order. -/
theorem tensor_swap (g : X ⟶ Y) (h : A ⟶ B) :
    g ⊗ₘ h = (β_ X A).hom ≫ (h ⊗ₘ g) ≫ (β_ B Y).hom := by
  rw [BraidedCategory.braiding_naturality, SymmetricCategory.symmetry_assoc]

omit [Traced D] in
theorem tensor_act (s : 𝟙_ D ⟶ 𝟙_ D) (g : X ⟶ Y) (h : A ⟶ B) :
    h ⊗ₘ act s g = act s (h ⊗ₘ g) := by
  rw [tensor_swap, act_tensor, act_comp, comp_act, ← tensor_swap]

theorem act_trace (s : 𝟙_ D ⟶ 𝟙_ D) (f : A ⊗ X ⟶ B ⊗ X) :
    trace X (act s f) = act s (trace X f) := by
  have h : act s (trace X f) = (λ_ A).inv ≫ (s ⊗ₘ trace X f) ≫ (λ_ B).hom := rfl
  rw [h, ← strength, trace_comp, comp_trace]
  congr 1
  simp only [act, tensorHom_def]; monoidal

/-- The closed loop on an object. -/
def loop (X : D) : 𝟙_ D ⟶ 𝟙_ D := trace X (𝟙 (𝟙_ D ⊗ X))

theorem trace_id (A X : D) : trace X (𝟙 (A ⊗ X)) = act (loop X) (𝟙 A) := by
  have h : 𝟙 A ⊗ₘ loop X = trace X (𝟙 ((A ⊗ 𝟙_ D) ⊗ X)) := by
    rw [loop, ← strength]; simp
  have h' : act (loop X) (𝟙 A) = (ρ_ A).inv ≫ (𝟙 A ⊗ₘ loop X) ≫ (ρ_ A).hom := by
    rw [tensor_swap (𝟙 A), act]; simp
  rw [h', h, trace_comp, comp_trace]
  congr 1
  simp

/-- Two traces side by side. -/
theorem tensor_trace (h : A ⊗ U ⟶ B ⊗ U) (h' : A' ⊗ V ⟶ B' ⊗ V) :
    trace U h ⊗ₘ trace V h' = trace (V ⊗ U)
      (((α_ (A ⊗ A') V U).inv ≫ (α_ A A' V).hom ▷ U ≫ (β_ A (A' ⊗ V)).hom ▷ U ≫
          (α_ (A' ⊗ V) A U).hom) ≫ (h' ⊗ₘ h) ≫
        ((α_ (B' ⊗ V) B U).inv ≫ (β_ (B' ⊗ V) B).hom ▷ U ≫ (α_ B B' V).inv ▷ U ≫
          (α_ (B ⊗ B') V U).hom)) := by
  rw [← strength, tensor_swap (trace U h) h', ← strength, trace_comp, comp_trace, trace_comp,
    comp_trace, trace_trace]
  congr 1
  simp only [Category.assoc]

omit [Traced D] in
/-- The symmetry in `tensor_trace` is natural. -/
theorem tensor_trace_natural (b' : V ⟶ X) (b : U ⟶ Y) :
    ((α_ (A ⊗ A') V U).inv ≫ (α_ A A' V).hom ▷ U ≫ (β_ A (A' ⊗ V)).hom ▷ U ≫
        (α_ (A' ⊗ V) A U).hom) ≫ (A' ◁ b' ⊗ₘ A ◁ b) =
      (A ⊗ A') ◁ (b' ⊗ₘ b) ≫ (α_ (A ⊗ A') X Y).inv ≫ (α_ A A' X).hom ▷ Y ≫
        (β_ A (A' ⊗ X)).hom ▷ Y ≫ (α_ (A' ⊗ X) A Y).hom := by
  have h : ((α_ (A ⊗ A') V U).inv ≫ (α_ A A' V).hom ▷ U ≫ (β_ A (A' ⊗ V)).hom ▷ U ≫
        (α_ (A' ⊗ V) A U).hom) ≫ (A' ◁ b' ⊗ₘ A ◁ b) =
      (α_ (A ⊗ A') V U).inv ≫ (α_ A A' V).hom ▷ U ≫
        (((β_ A (A' ⊗ V)).hom ≫ (A' ◁ b') ▷ A) ▷ U ≫ ((A' ⊗ X) ⊗ A) ◁ b) ≫
          (α_ (A' ⊗ X) A Y).hom := by
    simp only [tensorHom_def]; monoidal
  rw [h, ← BraidedCategory.braiding_naturality_right, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  simp only [tensorHom_def]; monoidal

omit [Traced D] in
theorem tensor_trace_row {C C' W : D} (b' : V ⟶ X) (b : U ⟶ Y) (f' : A' ⊗ X ⟶ C') (f : A ⊗ Y ⟶ C)
    (q : C' ⊗ C ⟶ W) :
    ((α_ (A ⊗ A') V U).inv ≫ (α_ A A' V).hom ▷ U ≫ (β_ A (A' ⊗ V)).hom ▷ U ≫
        (α_ (A' ⊗ V) A U).hom) ≫ ((A' ◁ b' ≫ f') ⊗ₘ (A ◁ b ≫ f)) ≫ q =
      (A ⊗ A') ◁ (b' ⊗ₘ b) ≫ ((α_ (A ⊗ A') X Y).inv ≫ (α_ A A' X).hom ▷ Y ≫
        (β_ A (A' ⊗ X)).hom ▷ Y ≫ (α_ (A' ⊗ X) A Y).hom) ≫
          (f' ▷ (A ⊗ Y) ≫ C' ◁ f) ≫ q := by
  have h := congrArg (· ≫ (f' ⊗ₘ f) ≫ q) (tensor_trace_natural (A := A) (A' := A') b' b)
  rw [← tensorHom_comp_tensorHom, ← tensorHom_def f' f]
  simp only [Category.assoc] at h ⊢
  exact h

end DisCoLean.Graphical.Traced
