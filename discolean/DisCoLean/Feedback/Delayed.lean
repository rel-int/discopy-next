import DisCoLean.Feedback.Category

/-!
# Symmetric categories with a delay

What a symmetric feedback category is before its feedback: a strict monoidal
category with a symmetry `swap X Y : X ⊗ Y ⟶ Y ⊗ X`, natural, its own inverse
and compatible with the tensor, and a delay, a strict monoidal functor that
preserves the symmetry. One naturality and one hexagon are asked: the others
follow, `swap_natural'` and `swap_tensor'`, and the symmetry with the unit is
an identity, `swap_unit_left` and `swap_unit_right`.

A compact semicategory is stated over one, and gives it a feedback, see
`DisCoLean.Feedback.Abstract` and `DisCoLean.Feedback.Loop`.
-/

namespace DisCoLean.Feedback

universe u v

open DisCoLean.Cat DisCoLean.Monoidal

/-- A symmetric strict monoidal category with a delay: a strict premonoidal
category whose whiskerings commute, a strict monoidal endofunctor, and a
symmetry the delay preserves. -/
structure SymmetricDelay extends StrictPremonoidal.{u, v} where
  /-- The interchange law, on whiskerings. -/
  exchange : ∀ f g, comp (whiskerRight f (dom g)) (whiskerLeft (cod f) g)
    = comp (whiskerLeft (dom f) g) (whiskerRight f (cod g))
  delayOb : Ob → Ob
  delay : Hom → Hom
  delayOb_unit : delayOb unit = unit
  delayOb_tensor : ∀ X Y, delayOb (tensor X Y) = tensor (delayOb X) (delayOb Y)
  dom_delay : ∀ f, dom (delay f) = delayOb (dom f)
  cod_delay : ∀ f, cod (delay f) = delayOb (cod f)
  delay_id : ∀ X, delay (id X) = id (delayOb X)
  delay_comp : ∀ f g, cod f = dom g → delay (comp f g) = comp (delay f) (delay g)
  delay_whiskerLeft : ∀ X f,
    delay (whiskerLeft X f) = whiskerLeft (delayOb X) (delay f)
  delay_whiskerRight : ∀ f X,
    delay (whiskerRight f X) = whiskerRight (delay f) (delayOb X)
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
  | `(tactic| typing) => `(tactic| simp (maxDischargeDepth := 12) [*, Category.dom_id,
    Category.cod_id, Category.dom_comp, Category.cod_comp, StrictPremonoidal.dom_whiskerLeft,
    StrictPremonoidal.cod_whiskerLeft, StrictPremonoidal.dom_whiskerRight,
    StrictPremonoidal.cod_whiskerRight, StrictPremonoidal.unit_tensor,
    StrictPremonoidal.tensor_unit, StrictPremonoidal.tensor_assoc,
    SymmetricDelay.dom_delay, SymmetricDelay.cod_delay, SymmetricDelay.delayOb_unit,
    SymmetricDelay.delayOb_tensor, SymmetricDelay.dom_swap, SymmetricDelay.cod_swap])

/-- Nest every composition to the right, composable by the typing rules. -/
macro "reassoc" : tactic => `(tactic| simp (disch := typing) only [Category.assoc])

namespace SymmetricDelay

variable (P : SymmetricDelay.{u, v})

local infixr:80 " ≫ " => P.comp
local infixr:90 " ⊗ " => P.tensor
local infixr:81 " ◁ " => P.whiskerLeft
local infixl:81 " ▷ " => P.whiskerRight
local prefix:max "∂" => P.delayOb
local notation "σ" => P.swap

/-- Composing with an identity on the left, given the domain. -/
theorem id_comp_of {X : P.Ob} {f : P.Hom} (dom_f : P.dom f = X) : P.id X ≫ f = f := by
  rw [← dom_f, P.id_comp]

/-- Composing with an identity on the right, given the codomain. -/
theorem comp_id_of {X : P.Ob} {f : P.Hom} (cod_f : P.cod f = X) : f ≫ P.id X = f := by
  rw [← cod_f, P.comp_id]

/-- Two morphisms that compose to an identity cancel before a third. -/
theorem cancel_left {a b t : P.Hom} {X : P.Ob} (inverse : a ≫ b = P.id X)
    (dom_t : P.dom t = X) (composable : P.cod a = P.dom b) (cod_b : P.cod b = P.dom t) :
    a ≫ (b ≫ t) = t := by
  rw [← P.assoc _ _ _ composable cod_b, inverse, P.id_comp_of dom_t]

/-- The symmetry is natural in its second object. -/
theorem swap_natural' (f : P.Hom) (Z : P.Ob) :
    Z ◁ f ≫ σ Z (P.cod f) = σ Z (P.dom f) ≫ f ▷ Z := by
  have step : σ Z (P.dom f) ≫ (f ▷ Z ≫ σ (P.cod f) Z) = Z ◁ f := by
    rw [P.swap_natural f Z]
    exact P.cancel_left (P.swap_swap Z (P.dom f)) (by typing) (by typing) (by typing)
  rw [← step]
  reassoc
  rw [P.swap_swap, P.comp_id_of (by typing)]

theorem whiskerLeft_swap_swap (X Y Z : P.Ob) :
    X ◁ σ Y Z ≫ X ◁ σ Z Y = P.id (X ⊗ Y ⊗ Z) := by
  rw [← P.whiskerLeft_comp _ _ _ (by typing), P.swap_swap, P.whiskerLeft_id]

theorem swap_swap_whiskerRight (X Y Z : P.Ob) :
    σ X Y ▷ Z ≫ σ Y X ▷ Z = P.id (X ⊗ Y ⊗ Z) := by
  rw [← P.comp_whiskerRight _ _ _ (by typing), P.swap_swap, P.id_whiskerRight,
    P.tensor_assoc]

/-- The other hexagon: the symmetry with a tensor is two symmetries. -/
theorem swap_tensor' (X Y Z : P.Ob) : σ X (Y ⊗ Z) = σ X Y ▷ Z ≫ Y ◁ σ X Z := by
  have cancel : σ X Y ▷ Z ≫ (Y ◁ σ X Z ≫ σ (Y ⊗ Z) X) = P.id (X ⊗ Y ⊗ Z) := by
    rw [P.swap_tensor, P.cancel_left (P.whiskerLeft_swap_swap Y X Z) (by typing)
      (by typing) (by typing), P.swap_swap_whiskerRight]
  have step : (σ X Y ▷ Z ≫ Y ◁ σ X Z) ≫ (σ (Y ⊗ Z) X ≫ σ X (Y ⊗ Z)) = σ X (Y ⊗ Z) := by
    reassoc
    rw [← P.assoc (Y ◁ σ X Z) _ _ (by typing) (by typing),
      ← P.assoc _ _ _ (by typing) (by typing), cancel, P.id_comp_of (by typing)]
  rw [← step, P.swap_swap, P.comp_id_of (by typing)]

/-- The symmetry with the unit on the left is an identity. -/
theorem swap_unit_left (Z : P.Ob) : σ P.unit Z = P.id Z := by
  have idempotent : σ P.unit Z ≫ σ P.unit Z = σ P.unit Z := by
    have key := P.swap_tensor P.unit P.unit Z
    rw [P.unit_tensor, P.unit_whiskerLeft, P.whiskerRight_unit] at key
    exact key.symm
  have inverse := P.swap_swap P.unit Z
  rw [P.unit_tensor] at inverse
  have step : σ P.unit Z ≫ (σ P.unit Z ≫ σ Z P.unit) = σ P.unit Z := by
    rw [inverse, P.comp_id_of (by typing)]
  rw [← step, ← P.assoc _ _ _ (by typing) (by typing), idempotent, inverse]

/-- The symmetry with the unit on the right is an identity. -/
theorem swap_unit_right (Z : P.Ob) : σ Z P.unit = P.id Z := by
  have inverse := P.swap_swap Z P.unit
  rw [P.swap_unit_left, P.comp_id_of (by typing), P.tensor_unit] at inverse
  exact inverse

/-- A tensor passes an object, then its factors pass each other: the object
passes the first factor, then the second factor passes the two. -/
theorem swap_tensor_swap (U B B' : P.Ob) :
    σ (U ⊗ B) B' ≫ B' ◁ σ U B = σ U (B ⊗ B') ≫ σ B B' ▷ U := by
  have natural := P.swap_natural (σ U B) B'
  rw [P.dom_swap, P.cod_swap] at natural
  rw [← natural, P.swap_tensor B U B', P.swap_tensor',
    P.assoc _ _ _ (by typing) (by typing)]

/-- The symmetry of a tensor with an object, one factor at a time from the
other side. -/
theorem swap_swap_tensor (M N Z : P.Ob) :
    σ M N ▷ Z ≫ (σ N (M ⊗ Z) ≫ σ M Z ▷ N) = σ (M ⊗ N) Z := by
  rw [P.swap_tensor', P.swap_tensor M N Z, P.assoc _ _ _ (by typing) (by typing),
    P.cancel_left (P.swap_swap_whiskerRight M N Z) (by typing) (by typing) (by typing)]

end SymmetricDelay

end DisCoLean.Feedback
