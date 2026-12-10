import DisCoLean.Feedback.Symmetric

/-!
# Feedback over a memory in the middle

In a symmetric feedback category the memory of a feedback can sit anywhere:
`feedbackMid X X' Y Y' M f : X ⊗ X' ⟶ Y ⊗ Y'` feeds back the memory `M` of
`f : X ⊗ ∂M ⊗ X' ⟶ Y ⊗ M ⊗ Y'`, swapped to the right on its way in and on its
way out. It is natural in what is on its left in the domain and on its right
in the codomain, `whiskerRight_comp_feedbackMid` and
`feedbackMid_comp_whiskerLeft`, whiskered on either side,
`whiskerLeft_feedbackMid` and `feedbackMid_whiskerRight`, and two of them
commute, `feedbackMid_comm`: which of two memories is fed back first does not
matter. This last one is joining, and sliding for the symmetry of the two
memories, which is where the delay has to preserve the symmetry.
-/

namespace DisCoLean.Feedback.SymmetricFeedback

universe u v

open DisCoLean.Cat DisCoLean.Monoidal

variable (C : SymmetricFeedback.{u, v})

local infixr:80 " ≫ " => C.comp
local infixr:90 " ⊗ " => C.tensor
local infixr:81 " ◁ " => C.whiskerLeft
local infixl:81 " ▷ " => C.whiskerRight
local prefix:max "∂" => C.delayOb
local notation "σ" => C.swap

/-- `feedbackMid X X' Y Y' M f : X ⊗ X' ⟶ Y ⊗ Y'` for
`f : X ⊗ ∂M ⊗ X' ⟶ Y ⊗ M ⊗ Y'`: the feedback over a memory in the middle. -/
def feedbackMid (X X' Y Y' M : C.Ob) (f : C.Hom) : C.Hom :=
  C.feedback (X ⊗ X') (Y ⊗ Y') M ((X ◁ σ X' (∂M) ≫ f) ≫ Y ◁ σ M Y')

variable (X X' Y Y' M : C.Ob) (f : C.Hom)

theorem dom_feedbackMid (dom_f : C.dom f = X ⊗ ∂M ⊗ X') (cod_f : C.cod f = Y ⊗ M ⊗ Y') :
    C.dom (C.feedbackMid X X' Y Y' M f) = X ⊗ X' :=
  C.dom_feedback _ _ _ _ (by typing) (by typing)

theorem cod_feedbackMid (dom_f : C.dom f = X ⊗ ∂M ⊗ X') (cod_f : C.cod f = Y ⊗ M ⊗ Y') :
    C.cod (C.feedbackMid X X' Y Y' M f) = Y ⊗ Y' :=
  C.cod_feedback _ _ _ _ (by typing) (by typing)

/-- Feeding back the unit does nothing, wherever it sits. -/
theorem feedbackMid_unit (dom_f : C.dom f = X ⊗ X') (cod_f : C.cod f = Y ⊗ Y') :
    C.feedbackMid X X' Y Y' C.unit f = f := by
  unfold feedbackMid
  rw [C.delayOb_unit, C.swap_unit_right, C.swap_unit_left, C.whiskerLeft_id,
    C.whiskerLeft_id, C.id_comp_of dom_f, C.comp_id_of cod_f, C.vanishing _ _ _ dom_f cod_f]

/-- Feedback over the middle is natural in the left of its domain. -/
theorem whiskerRight_comp_feedbackMid (a : C.Hom) (dom_f : C.dom f = X ⊗ ∂M ⊗ X')
    (cod_f : C.cod f = Y ⊗ M ⊗ Y') (cod_a : C.cod a = X) :
    C.feedbackMid (C.dom a) X' Y Y' M (a ▷ (∂M ⊗ X') ≫ f)
      = a ▷ X' ≫ C.feedbackMid X X' Y Y' M f := by
  unfold feedbackMid
  have exchange := C.exchange a (σ X' (∂M))
  rw [C.dom_swap, C.cod_swap, cod_a] at exchange
  have key := C.tightening_left (X ⊗ X') (Y ⊗ Y') M ((X ◁ σ X' (∂M) ≫ f) ≫ Y ◁ σ M Y')
    (a ▷ X') (by typing) (by typing) (by typing)
  rw [C.dom_whiskerRight, ← C.whiskerRight_tensor] at key
  rw [← key]
  congr 1
  reassoc
  rw [← C.assoc _ _ _ (by typing) (by typing), ← exchange,
    C.assoc _ _ _ (by typing) (by typing)]

/-- Feedback over the middle is natural in the right of its codomain. -/
theorem feedbackMid_comp_whiskerLeft (h : C.Hom) (dom_f : C.dom f = X ⊗ ∂M ⊗ X')
    (cod_f : C.cod f = Y ⊗ M ⊗ Y') (dom_h : C.dom h = Y') :
    C.feedbackMid X X' Y (C.cod h) M (f ≫ (Y ⊗ M) ◁ h)
      = C.feedbackMid X X' Y Y' M f ≫ Y ◁ h := by
  unfold feedbackMid
  have natural := C.swap_natural' h M
  rw [dom_h] at natural
  have key := C.tightening_right (X ⊗ X') (Y ⊗ Y') M ((X ◁ σ X' (∂M) ≫ f) ≫ Y ◁ σ M Y')
    (Y ◁ h) (by typing) (by typing) (by typing)
  rw [C.cod_whiskerLeft, C.whisker_assoc] at key
  rw [← key]
  congr 1
  reassoc
  rw [C.tensor_whiskerLeft, ← C.whiskerLeft_comp _ _ _ (by typing), natural,
    C.whiskerLeft_comp _ _ _ (by typing)]

/-- Feedback over the middle is natural in the left of its codomain. -/
theorem feedbackMid_comp_whiskerRight (h : C.Hom) (dom_f : C.dom f = X ⊗ ∂M ⊗ X')
    (cod_f : C.cod f = Y ⊗ M ⊗ Y') (dom_h : C.dom h = Y) :
    C.feedbackMid X X' (C.cod h) Y' M (f ≫ h ▷ (M ⊗ Y'))
      = C.feedbackMid X X' Y Y' M f ≫ h ▷ Y' := by
  unfold feedbackMid
  have exchange := C.exchange h (σ M Y')
  rw [C.dom_swap, C.cod_swap, dom_h] at exchange
  have key := C.tightening_right (X ⊗ X') (Y ⊗ Y') M ((X ◁ σ X' (∂M) ≫ f) ≫ Y ◁ σ M Y')
    (h ▷ Y') (by typing) (by typing) (by typing)
  rw [C.cod_whiskerRight, ← C.whiskerRight_tensor] at key
  rw [← key]
  congr 1
  reassoc
  rw [exchange]

/-- Feedback over the middle is whiskered on the left. -/
theorem whiskerLeft_feedbackMid (U : C.Ob) (dom_f : C.dom f = X ⊗ ∂M ⊗ X')
    (cod_f : C.cod f = Y ⊗ M ⊗ Y') :
    U ◁ C.feedbackMid X X' Y Y' M f
      = C.feedbackMid (U ⊗ X) X' (U ⊗ Y) Y' M (U ◁ f) := by
  unfold feedbackMid
  rw [C.strength U _ _ M _ (by typing) (by typing), C.whiskerLeft_comp _ _ _ (by typing),
    C.whiskerLeft_comp _ _ _ (by typing), ← C.tensor_whiskerLeft, ← C.tensor_whiskerLeft,
    C.tensor_assoc, C.tensor_assoc]

/-- Feedback over the middle is whiskered on the right. -/
theorem feedbackMid_whiskerRight (U : C.Ob) (dom_f : C.dom f = X ⊗ ∂M ⊗ X')
    (cod_f : C.cod f = Y ⊗ M ⊗ Y') :
    C.feedbackMid X X' Y Y' M f ▷ U
      = C.feedbackMid X (X' ⊗ U) Y (Y' ⊗ U) M (f ▷ U) := by
  unfold feedbackMid
  rw [C.feedback_whiskerRight _ _ M U _ (by typing) (by typing), C.swap_tensor,
    C.swap_tensor', C.comp_whiskerRight _ _ _ (by typing),
    C.comp_whiskerRight _ _ _ (by typing), C.whisker_assoc, C.whisker_assoc,
    C.tensor_whiskerLeft, C.tensor_whiskerLeft, C.whiskerLeft_comp _ _ _ (by typing),
    C.whiskerLeft_comp _ _ _ (by typing), C.tensor_assoc, C.tensor_assoc]
  congr 1
  reassoc

/-- Two feedbacks over the middle commute: which of two memories is fed back
first does not matter. -/
theorem feedbackMid_comm (A B A' B' Y Z : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = A ⊗ ∂Y ⊗ ∂Z ⊗ B) (cod_f : C.cod f = A' ⊗ Y ⊗ Z ⊗ B') :
    C.feedbackMid A B A' B' Z (C.feedbackMid A (∂Z ⊗ B) A' (Z ⊗ B') Y f)
      = C.feedbackMid A B A' B' Y (C.feedbackMid (A ⊗ ∂Y) B (A' ⊗ Y) B' Z f) := by
  have exchange : ∀ t, C.dom t = A ⊗ ∂Y ⊗ ∂Z ⊗ B →
      (A ⊗ B) ◁ σ (∂Y) (∂Z) ≫ ((A ◁ σ B (∂Z)) ▷ ∂Y ≫ (A ◁ σ (∂Z ⊗ B) (∂Y) ≫ t))
        = (A ◁ σ B (∂Y)) ▷ ∂Z ≫ ((A ⊗ ∂Y) ◁ σ B (∂Z) ≫ t) := by
    intro t dom_t
    rw [← C.assoc ((A ◁ σ B (∂Z)) ▷ ∂Y) _ _ (by typing) (by typing),
      ← C.assoc _ _ t (by typing) (by typing), C.whiskerLeft_swap_exchange_dom,
      C.assoc _ _ _ (by typing) (by typing)]
  unfold feedbackMid
  rw [← C.tightening (A ⊗ ∂Z ⊗ B) (A' ⊗ Z ⊗ B') Y _ (A ◁ σ B (∂Z)) (A' ◁ σ Z B')
      (by typing) (by typing) (by typing) (by typing),
    ← C.tightening ((A ⊗ ∂Y) ⊗ B) ((A' ⊗ Y) ⊗ B') Z _ (A ◁ σ B (∂Y)) (A' ◁ σ Y B')
      (by typing) (by typing) (by typing) (by typing),
    C.joining_of (A ⊗ B) (A' ⊗ B') Z Y _ _ _ (by typing) (by typing) (by typing)
      (by typing),
    C.joining_of (A ⊗ B) (A' ⊗ B') Y Z _ _ _ (by typing) (by typing) (by typing)
      (by typing),
    C.feedback_swap (A ⊗ B) (A' ⊗ B') Z Y _ (by typing) (by typing)]
  congr 1
  reassoc
  rw [C.whiskerLeft_swap_exchange_cod, exchange _ (by typing)]

/-- An object on the left of the memory in the codomain passes to its right,
through their symmetry. -/
theorem feedbackMid_shift_cod (U : C.Ob) (dom_f : C.dom f = X ⊗ ∂M ⊗ X')
    (cod_f : C.cod f = Y ⊗ U ⊗ M ⊗ Y') :
    C.feedbackMid X X' (Y ⊗ U) Y' M f
      = C.feedbackMid X X' Y (U ⊗ Y') M (f ≫ Y ◁ (σ U M ▷ Y')) := by
  have cancel : Y ◁ (σ U M ▷ Y') ≫ Y ◁ σ M (U ⊗ Y') = (Y ⊗ U) ◁ σ M Y' := by
    rw [C.swap_tensor', ← C.whiskerLeft_comp _ _ _ (by typing),
      ← C.assoc _ _ _ (by typing) (by typing), C.swap_swap_whiskerRight,
      C.id_comp_of (by typing), C.tensor_whiskerLeft]
  unfold feedbackMid
  rw [C.tensor_assoc, ← cancel]
  congr 1
  reassoc

/-- An object on the left of the memory in the domain passes to its right,
through their symmetry. -/
theorem feedbackMid_shift_dom (U : C.Ob) (dom_f : C.dom f = X ⊗ ∂M ⊗ U ⊗ X')
    (cod_f : C.cod f = Y ⊗ M ⊗ Y') :
    C.feedbackMid (X ⊗ U) X' Y Y' M ((X ◁ σ U (∂M)) ▷ X' ≫ f)
      = C.feedbackMid X (U ⊗ X') Y Y' M f := by
  unfold feedbackMid
  rw [C.tensor_assoc, C.swap_tensor, C.whiskerLeft_comp _ _ _ (by typing),
    C.tensor_whiskerLeft, C.whisker_assoc]
  congr 1
  reassoc

/-- A feedback over the middle, of two morphisms side by side, is a feedback
of their composition: the first whiskered past the delayed memory, the second
past the memory, which comes out on the left. -/
theorem feedback_loop (A B A' B' A'' B'' : C.Ob) (a b : C.Hom)
    (dom_a : C.dom a = A ⊗ ∂B') (cod_a : C.cod a = B ⊗ A')
    (dom_b : C.dom b = A' ⊗ ∂B'') (cod_b : C.cod b = B' ⊗ A'') :
    C.feedback (A ⊗ ∂B'') (B ⊗ A'') B'
        (((A ◁ σ (∂B'') (∂B') ≫ a ▷ ∂B'') ≫ (B ◁ b ≫ σ B B' ▷ A'')) ≫ σ B' (B ⊗ A''))
      = C.feedbackMid A (∂B'') B A'' B' (a ▷ ∂B'' ≫ B ◁ b) := by
  unfold feedbackMid
  congr 1
  rw [C.swap_tensor']
  reassoc
  rw [C.cancel_left (C.swap_swap_whiskerRight B B' A'') (by typing) (by typing) (by typing)]

end DisCoLean.Feedback.SymmetricFeedback
