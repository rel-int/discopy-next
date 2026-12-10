import DisCoLean.Feedback.Category

/-!
# Symmetric feedback categories

A symmetric feedback category is a feedback category with a symmetry
`swap X Y : X ⊗ Y ⟶ Y ⊗ X`, natural, its own inverse and compatible with the
tensor, that the delay preserves. One naturality and one hexagon are asked:
the others follow, `swap_natural'` and `swap_tensor'`, and the symmetry with
the unit is an identity, `swap_unit_left` and `swap_unit_right`.

With a symmetry the memory of a feedback need not be on the right. The
feedback over a tensor is the feedback over the tensor the other way round,
`feedback_swap`, an instance of sliding, and a feedback is whiskered on the
right as well as on the left, `feedback_whiskerRight`.
-/

namespace DisCoLean.Feedback

universe u v

open DisCoLean.Cat DisCoLean.Monoidal

/-- A symmetric strict feedback category: the symmetry is natural, its own
inverse, compatible with the tensor and preserved by the delay. -/
structure SymmetricFeedback extends StrictFeedback.{u, v} where
  swap : Ob → Ob → Hom
  dom_swap : ∀ X Y, dom (swap X Y) = tensor X Y
  cod_swap : ∀ X Y, cod (swap X Y) = tensor Y X
  swap_swap : ∀ X Y, comp (swap X Y) (swap Y X) = id (tensor X Y)
  /-- The symmetry is natural in its first object. -/
  swap_natural : ∀ f Z, comp (whiskerRight f Z) (swap (cod f) Z)
    = comp (swap (dom f) Z) (whiskerLeft Z f)
  /-- The hexagon: the symmetry of a tensor is two symmetries. -/
  swap_tensor : ∀ X Y Z, swap (tensor X Y) Z
    = comp (whiskerLeft X (swap Y Z)) (whiskerRight (swap X Z) Y)
  delay_swap : ∀ X Y, delay (swap X Y) = swap (delayOb X) (delayOb Y)

macro_rules
  | `(tactic| typing) => `(tactic| simp (maxDischargeDepth := 12) [*, Category.dom_id, Category.cod_id,
    Category.dom_comp, Category.cod_comp, StrictPremonoidal.dom_whiskerLeft,
    StrictPremonoidal.cod_whiskerLeft, StrictPremonoidal.dom_whiskerRight,
    StrictPremonoidal.cod_whiskerRight, StrictPremonoidal.unit_tensor,
    StrictPremonoidal.tensor_unit, StrictPremonoidal.tensor_assoc,
    StrictFeedback.dom_delay, StrictFeedback.cod_delay, StrictFeedback.delayOb_unit,
    StrictFeedback.delayOb_tensor, StrictFeedback.dom_feedback,
    StrictFeedback.cod_feedback, SymmetricFeedback.dom_swap,
    SymmetricFeedback.cod_swap])

/-- Nest every composition to the right, composable by the typing rules. -/
macro "reassoc" : tactic => `(tactic| simp (disch := typing) only [Category.assoc])

/-- Two morphisms that compose to an identity cancel before a third. -/
theorem StrictFeedback.cancel_left (C : StrictFeedback.{u, v}) {a b t : C.Hom} {X : C.Ob}
    (inverse : C.comp a b = C.id X) (dom_t : C.dom t = X)
    (composable : C.cod a = C.dom b) (cod_b : C.cod b = C.dom t) :
    C.comp a (C.comp b t) = t := by
  rw [← C.assoc _ _ _ composable cod_b, inverse, C.id_comp_of dom_t]

/-- Feeding back two memories in turn is feeding back their tensor, whatever
names the objects in between go by. -/
theorem StrictFeedback.joining_of (C : StrictFeedback.{u, v}) (X Y M N W W' : C.Ob)
    (f : C.Hom) (dom_W : W = C.tensor X (C.delayOb M)) (cod_W : W' = C.tensor Y M)
    (dom_f : C.dom f = C.tensor X (C.delayOb (C.tensor M N)))
    (cod_f : C.cod f = C.tensor Y (C.tensor M N)) :
    C.feedback X Y M (C.feedback W W' N f) = C.feedback X Y (C.tensor M N) f := by
  subst dom_W cod_W
  exact (C.joining X Y M N f dom_f cod_f).symm

namespace SymmetricFeedback

variable (C : SymmetricFeedback.{u, v})

local infixr:80 " ≫ " => C.comp
local infixr:90 " ⊗ " => C.tensor
local infixr:81 " ◁ " => C.whiskerLeft
local infixl:81 " ▷ " => C.whiskerRight
local prefix:max "∂" => C.delayOb
local notation "σ" => C.swap

/-- The symmetry is natural in its second object. -/
theorem swap_natural' (f : C.Hom) (Z : C.Ob) :
    Z ◁ f ≫ σ Z (C.cod f) = σ Z (C.dom f) ≫ f ▷ Z := by
  have step : σ Z (C.dom f) ≫ (f ▷ Z ≫ σ (C.cod f) Z) = Z ◁ f := by
    rw [C.swap_natural f Z]
    exact C.cancel_left (C.swap_swap Z (C.dom f)) (by typing) (by typing) (by typing)
  rw [← step]
  reassoc
  rw [C.swap_swap, C.comp_id_of (by typing)]

theorem whiskerLeft_swap_swap (X Y Z : C.Ob) :
    X ◁ σ Y Z ≫ X ◁ σ Z Y = C.id (X ⊗ Y ⊗ Z) := by
  rw [← C.whiskerLeft_comp _ _ _ (by typing), C.swap_swap, C.whiskerLeft_id]

theorem swap_swap_whiskerRight (X Y Z : C.Ob) :
    σ X Y ▷ Z ≫ σ Y X ▷ Z = C.id (X ⊗ Y ⊗ Z) := by
  rw [← C.comp_whiskerRight _ _ _ (by typing), C.swap_swap, C.id_whiskerRight,
    C.tensor_assoc]

/-- The other hexagon: the symmetry with a tensor is two symmetries. -/
theorem swap_tensor' (X Y Z : C.Ob) : σ X (Y ⊗ Z) = σ X Y ▷ Z ≫ Y ◁ σ X Z := by
  have cancel : σ X Y ▷ Z ≫ (Y ◁ σ X Z ≫ σ (Y ⊗ Z) X) = C.id (X ⊗ Y ⊗ Z) := by
    rw [C.swap_tensor, C.cancel_left (C.whiskerLeft_swap_swap Y X Z) (by typing)
      (by typing) (by typing), C.swap_swap_whiskerRight]
  have step : (σ X Y ▷ Z ≫ Y ◁ σ X Z) ≫ (σ (Y ⊗ Z) X ≫ σ X (Y ⊗ Z)) = σ X (Y ⊗ Z) := by
    reassoc
    rw [← C.assoc (Y ◁ σ X Z) _ _ (by typing) (by typing),
      ← C.assoc _ _ _ (by typing) (by typing), cancel, C.id_comp_of (by typing)]
  rw [← step, C.swap_swap, C.comp_id_of (by typing)]

/-- The symmetry with the unit on the left is an identity. -/
theorem swap_unit_left (Z : C.Ob) : σ C.unit Z = C.id Z := by
  have idempotent : σ C.unit Z ≫ σ C.unit Z = σ C.unit Z := by
    have key := C.swap_tensor C.unit C.unit Z
    rw [C.unit_tensor, C.unit_whiskerLeft, C.whiskerRight_unit] at key
    exact key.symm
  have inverse := C.swap_swap C.unit Z
  rw [C.unit_tensor] at inverse
  have step : σ C.unit Z ≫ (σ C.unit Z ≫ σ Z C.unit) = σ C.unit Z := by
    rw [inverse, C.comp_id_of (by typing)]
  rw [← step, ← C.assoc _ _ _ (by typing) (by typing), idempotent, inverse]

/-- The symmetry with the unit on the right is an identity. -/
theorem swap_unit_right (Z : C.Ob) : σ Z C.unit = C.id Z := by
  have inverse := C.swap_swap Z C.unit
  rw [C.swap_unit_left, C.comp_id_of (by typing), C.tensor_unit] at inverse
  exact inverse

/-- The feedback over a tensor is the feedback over the tensor the other way
round, the memory swapped on its way in and on its way out. -/
theorem feedback_swap (X Y M N : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = X ⊗ ∂(M ⊗ N)) (cod_f : C.cod f = Y ⊗ M ⊗ N) :
    C.feedback X Y (M ⊗ N) f
      = C.feedback X Y (N ⊗ M) ((X ◁ σ (∂N) (∂M) ≫ f) ≫ Y ◁ σ M N) := by
  have key := C.sliding X Y (M ⊗ N) (N ⊗ M) (f ≫ Y ◁ σ M N) (σ N M) (by typing)
    (by typing) (by typing) (by typing)
  rw [C.assoc _ _ _ (by typing) (by typing), C.whiskerLeft_swap_swap,
    C.comp_id_of (by typing), C.delay_swap, ← C.assoc _ _ _ (by typing) (by typing)] at key
  exact key

/-- A feedback is whiskered on the right: the object passes the memory on its
way in and on its way out. -/
theorem feedback_whiskerRight (X Y M U : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = X ⊗ ∂M) (cod_f : C.cod f = Y ⊗ M) :
    C.feedback X Y M f ▷ U
      = C.feedback (X ⊗ U) (Y ⊗ U) M ((X ◁ σ U (∂M) ≫ f ▷ U) ≫ Y ◁ σ M U) := by
  have dom_feedback := C.dom_feedback X Y M f dom_f cod_f
  have cod_feedback := C.cod_feedback X Y M f dom_f cod_f
  have natural := C.swap_natural (C.feedback X Y M f) U
  rw [dom_feedback, cod_feedback, C.strength U X Y M f dom_f cod_f] at natural
  have tight := C.tightening (U ⊗ X) (U ⊗ Y) M (U ◁ f) (σ X U) (σ U Y) (by typing)
    (by typing) (by typing) (by typing)
  rw [C.dom_swap, C.cod_swap] at tight
  have inner : (σ X U ▷ ∂M ≫ U ◁ f) ≫ σ U Y ▷ M
      = (X ◁ σ U (∂M) ≫ f ▷ U) ≫ Y ◁ σ M U := by
    have natural_f := C.swap_natural f U
    rw [dom_f, cod_f, C.swap_tensor, C.swap_tensor] at natural_f
    have step : X ◁ σ U (∂M) ≫ (f ▷ U ≫ (Y ◁ σ M U ≫ σ Y U ▷ M))
        = σ X U ▷ ∂M ≫ U ◁ f := by
      rw [natural_f, C.assoc _ _ _ (by typing) (by typing)]
      exact C.cancel_left (C.whiskerLeft_swap_swap X U (∂M)) (by typing) (by typing)
        (by typing)
    rw [← step]
    reassoc
    rw [C.swap_swap_whiskerRight, C.comp_id_of (by typing)]
  have step : (C.feedback X Y M f ▷ U ≫ σ Y U) ≫ σ U Y = C.feedback X Y M f ▷ U := by
    rw [C.assoc _ _ _ (by typing) (by typing), C.swap_swap, C.comp_id_of (by typing)]
  rw [← step, natural, ← tight, inner]

/-- Two objects pass a third one after the other, or their symmetry does
first: the two ways to bring two memories in from the right. -/
theorem swap_exchange_dom (B P Q : C.Ob) :
    B ◁ σ P Q ≫ (σ B Q ▷ P ≫ σ (Q ⊗ B) P) = σ B P ▷ Q ≫ P ◁ σ B Q := by
  have natural := C.swap_natural' (σ P Q) B
  rw [C.dom_swap, C.cod_swap] at natural
  rw [C.swap_tensor, ← C.assoc (σ B Q ▷ P) _ _ (by typing) (by typing), ← C.swap_tensor',
    ← C.assoc _ _ _ (by typing) (by typing), natural, C.assoc _ _ _ (by typing) (by typing),
    C.swap_swap_whiskerRight, C.comp_id_of (by typing), C.swap_tensor']

/-- The two ways to take two memories out to the right. -/
theorem swap_exchange_cod (B P Q : C.Ob) :
    σ P (Q ⊗ B) ≫ (σ Q B ▷ P ≫ B ◁ σ Q P) = P ◁ σ Q B ≫ σ P B ▷ Q := by
  have natural := C.swap_natural (σ P Q) B
  rw [C.dom_swap, C.cod_swap] at natural
  rw [C.swap_tensor', C.assoc _ _ _ (by typing) (by typing),
    ← C.assoc (Q ◁ σ P B) _ _ (by typing) (by typing), ← C.swap_tensor,
    ← C.assoc _ _ _ (by typing) (by typing), natural, C.assoc _ _ _ (by typing) (by typing),
    C.whiskerLeft_swap_swap, C.comp_id_of (by typing), C.swap_tensor]

theorem whiskerLeft_swap_exchange_dom (A B P Q : C.Ob) :
    (A ⊗ B) ◁ σ P Q ≫ ((A ◁ σ B Q) ▷ P ≫ A ◁ σ (Q ⊗ B) P)
      = (A ◁ σ B P) ▷ Q ≫ (A ⊗ P) ◁ σ B Q := by
  rw [C.tensor_whiskerLeft, C.tensor_whiskerLeft, C.whisker_assoc, C.whisker_assoc,
    ← C.whiskerLeft_comp _ _ _ (by typing), ← C.whiskerLeft_comp _ _ _ (by typing),
    ← C.whiskerLeft_comp _ _ _ (by typing), C.swap_exchange_dom]

theorem whiskerLeft_swap_exchange_cod (A B P Q : C.Ob) :
    A ◁ σ P (Q ⊗ B) ≫ ((A ◁ σ Q B) ▷ P ≫ (A ⊗ B) ◁ σ Q P)
      = (A ⊗ P) ◁ σ Q B ≫ (A ◁ σ P B) ▷ Q := by
  rw [C.tensor_whiskerLeft, C.tensor_whiskerLeft, C.whisker_assoc, C.whisker_assoc,
    ← C.whiskerLeft_comp _ _ _ (by typing), ← C.whiskerLeft_comp _ _ _ (by typing),
    ← C.whiskerLeft_comp _ _ _ (by typing), C.swap_exchange_cod]

end SymmetricFeedback

end DisCoLean.Feedback
