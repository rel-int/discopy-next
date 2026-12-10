import DisCoLean.Feedback.Abstract
import DisCoLean.Feedback.Symmetric

/-!
# The feedback of a compact semicategory

Joyal, Street and Verity get the trace of `P` back from its Int: the trace of
a morphism is its composition with a cap and a cup. In a compact semicategory
`D` over a symmetric category `P` with a delay, the same composition is the
loop: a morphism `g : X ⊗ ∂M ⟶ M ⊗ Z` of `P` with its delayed input bent into
its codomain, then the cup of `M`, is a positive morphism, so one of `P`,
`AbstractCompact.loop X Z M g : X ⟶ Z`. With the memory on the right it is
`AbstractCompact.feedback`.

The feedback has the six laws of a feedback category:

- `vanishing`, since the bends do nothing to the unit;
- `tightening`, by the naturality of each bend on the side it leaves alone,
  and `balance` on the right;
- `strength`, since whiskering on the left preserves composition and commutes
  with both bends, and `balance`;
- `sliding`, `joining` and `delay_feedback`, each of which is a law of the
  loop, `AbstractCompact.sliding`, `joining` and `delay_loop`. They are asked
  and not derived: no other law has a morphism act on the object that is
  bent, bends a tensor, or delays a morphism.

So `P` is a symmetric feedback category, `AbstractCompact.feedbackCategory`,
and its feedback is the only one that the loop of `D` is, `IsLoop.unique`.

The cup and the cap of `D` are not dinatural transformations: `ob A B` is not
a functor of `B`, a morphism `k : N ⟶ M` giving none from `M*` to `N*`, and
neither `k ⊗ M*` nor `N ⊗ k*` is a morphism of `D`. What is dinatural is the
composition through a negative object, `comp_dinatural`, where `k` acts on
the morphisms on either side of it and not on the object: this is `sliding`
with `balance`.
-/

namespace DisCoLean.Feedback

universe u v u' v'

open DisCoLean.Cat DisCoLean.Monoidal

namespace AbstractCompact

section loop

variable {P : SymmetricDelay.{u, v}} (D : AbstractCompact.{u, v, u', v'} P)

local infixr:80 " ≫ " => P.comp
local infixr:90 " ⊗ " => P.tensor
local infixr:81 " ◁ " => P.whiskerLeft
local infixl:81 " ▷ " => P.whiskerRight
local prefix:max "∂" => P.delayOb
local notation "σ" => P.swap
local notation "I" => P.unit

/-- The loop of `g : X ⊗ ∂M ⟶ M ⊗ Z`, as a morphism of `D`: its delayed input
bent into its codomain, then the cup of `M` beside `Z`. -/
def loopHom (X Z M : P.Ob) (g : P.Hom) : D.Hom :=
  D.comp (D.bendCod X M (D.pos g)) (D.bendDom M Z (D.pos (P.id (M ⊗ Z))))

variable {X Z M : P.Ob} {g : P.Hom}

theorem composable_loopHom (dom_g : P.dom g = X ⊗ ∂M) (cod_g : P.cod g = M ⊗ Z) :
    D.cod (D.bendCod X M (D.pos g)) = D.dom (D.bendDom M Z (D.pos (P.id (M ⊗ Z)))) := by
  rw [D.cod_bendCod_pos dom_g cod_g, D.dom_bendDom_pos (P.dom_id _) (P.cod_id _)]

/-- The loop is a positive morphism. -/
theorem exists_loop (dom_g : P.dom g = X ⊗ ∂M) (cod_g : P.cod g = M ⊗ Z) :
    ∃ c, P.dom c = X ∧ P.cod c = Z ∧ D.pos c = D.loopHom X Z M g := by
  have composable := D.composable_loopHom dom_g cod_g
  exact D.pos_full _ X Z
    (by rw [loopHom, D.dom_comp _ _ composable, D.dom_bendCod_pos dom_g cod_g])
    (by rw [loopHom, D.cod_comp _ _ composable, D.cod_bendDom_pos (P.dom_id _) (P.cod_id _)])

open Classical in
/-- The loop of `g : X ⊗ ∂M ⟶ M ⊗ Z`, a morphism of `P` from `X` to `Z`: `g`
itself when it has another type, of which nothing is said. -/
noncomputable def loop (X Z M : P.Ob) (g : P.Hom) : P.Hom :=
  if typed : P.dom g = X ⊗ ∂M ∧ P.cod g = M ⊗ Z then
    Classical.choose (D.exists_loop typed.1 typed.2)
  else g

theorem loop_spec (dom_g : P.dom g = X ⊗ ∂M) (cod_g : P.cod g = M ⊗ Z) :
    P.dom (D.loop X Z M g) = X ∧ P.cod (D.loop X Z M g) = Z
    ∧ D.pos (D.loop X Z M g) = D.loopHom X Z M g := by
  unfold loop
  rw [dite_eq_left ⟨dom_g, cod_g⟩]
  exact Classical.choose_spec (D.exists_loop dom_g cod_g)

/-- The loop is the only morphism of `P` that the loop of `D` is. -/
theorem loop_eq {c : P.Hom} (dom_g : P.dom g = X ⊗ ∂M) (cod_g : P.cod g = M ⊗ Z)
    (equal : D.loopHom X Z M g = D.pos c) : D.loop X Z M g = c :=
  D.pos_injective _ _ ((D.loop_spec dom_g cod_g).2.2.trans equal)

variable (X Z M)

/-- The loop over the unit does nothing. -/
theorem loop_unit (g : P.Hom) (dom_g : P.dom g = X) (cod_g : P.cod g = Z) :
    D.loop X Z I g = g := by
  have key : D.loopHom X Z I g = D.pos g := by
    unfold loopHom
    rw [D.bendCod_unit X I Z _ (by rw [D.dom_pos, dom_g]) (by rw [D.cod_pos, cod_g]),
      P.unit_tensor,
      D.bendDom_unit Z Z I _ (by rw [D.dom_pos, P.dom_id]) (by rw [D.cod_pos, P.cod_id]),
      ← D.pos_comp _ _ (by typing), P.comp_id_of cod_g]
  exact D.loop_eq (by typing) (by typing) key

/-- The loop is natural in its domain. -/
theorem pos_comp_loop (a g : P.Hom) (dom_a : P.dom a = X ⊗ ∂M) (cod_a : P.cod a = M ⊗ Z)
    (cod_g : P.cod g = X) :
    g ≫ D.loop X Z M a = D.loop (P.dom g) Z M (g ▷ ∂M ≫ a) := by
  have spec := D.loop_spec dom_a cod_a
  have composable : D.cod (D.pos g) = D.dom (D.bendCod X M (D.pos a)) := by
    rw [D.cod_pos, cod_g, D.dom_bendCod_pos dom_a cod_a]
  have key : D.loopHom (P.dom g) Z M (g ▷ ∂M ≫ a) = D.pos (g ≫ D.loop X Z M a) := by
    rw [D.pos_comp _ _ (cod_g.trans spec.1.symm), spec.2.2]
    unfold loopHom
    rw [← D.assoc _ _ _ composable (D.composable_loopHom dom_a cod_a),
      D.comp_bendCod M (P.dom g) I X I (M ⊗ Z) (D.pos g) (D.pos a) (D.dom_pos g)
        (by rw [D.cod_pos, cod_g]) (by rw [D.dom_pos, dom_a]) (by rw [D.cod_pos, cod_a]),
      D.pos_whiskerRight, ← D.pos_comp _ _ (by typing)]
  exact (D.loop_eq (by typing) (by typing) key).symm

/-- The loop is natural in its codomain. -/
theorem loop_comp_pos (a h : P.Hom) (dom_a : P.dom a = X ⊗ ∂M) (cod_a : P.cod a = M ⊗ Z)
    (dom_h : P.dom h = Z) :
    D.loop X Z M a ≫ h = D.loop X (P.cod h) M (a ≫ M ◁ h) := by
  have spec := D.loop_spec dom_a cod_a
  have composable : D.cod (D.bendDom M Z (D.pos (P.id (M ⊗ Z)))) = D.dom (D.pos h) := by
    rw [D.cod_bendDom_pos (P.dom_id _) (P.cod_id _), D.dom_pos, dom_h]
  have key : D.loopHom X (P.cod h) M (a ≫ M ◁ h) = D.pos (D.loop X Z M a ≫ h) := by
    rw [D.pos_comp _ _ (spec.2.1.trans dom_h.symm), spec.2.2]
    unfold loopHom
    rw [D.assoc _ _ _ (D.composable_loopHom dom_a cod_a) composable,
      D.bendDom_comp M (M ⊗ Z) Z I (P.cod h) I (D.pos (P.id (M ⊗ Z))) (D.pos h)
        (by rw [D.dom_pos, P.dom_id]) (by rw [D.cod_pos, P.cod_id])
        (by rw [D.dom_pos, dom_h]) (D.cod_pos h),
      D.whiskerLeft_pos, ← D.pos_comp _ _ (by typing), P.id_comp_of (by typing),
      D.balance X (M ⊗ Z) (P.cod h) M a (M ◁ h) dom_a cod_a (by typing) (by typing)]
  exact (D.loop_eq (by typing) (by typing) key).symm

/-- The loop is whiskered on the left: the object passes the memory on its
way out. -/
theorem whiskerLeft_loop (U : P.Ob) (a : P.Hom) (dom_a : P.dom a = X ⊗ ∂M)
    (cod_a : P.cod a = M ⊗ Z) :
    U ◁ D.loop X Z M a = D.loop (U ⊗ X) (U ⊗ Z) M (U ◁ a ≫ σ U M ▷ Z) := by
  have spec := D.loop_spec dom_a cod_a
  have key : D.loopHom (U ⊗ X) (U ⊗ Z) M (U ◁ a ≫ σ U M ▷ Z)
      = D.pos (U ◁ D.loop X Z M a) := by
    rw [← D.whiskerLeft_pos, spec.2.2]
    unfold loopHom
    rw [D.whiskerLeft_comp U _ _ (D.composable_loopHom dom_a cod_a),
      D.whiskerLeft_bendCod U X M I (M ⊗ Z) _ (by rw [D.dom_pos, dom_a])
        (by rw [D.cod_pos, cod_a]),
      D.whiskerLeft_pos,
      D.whiskerLeft_bendDom U (M ⊗ Z) M Z (P.id (M ⊗ Z)) (P.dom_id _) (P.cod_id _),
      P.whiskerLeft_id, P.id_comp_of (by typing),
      D.balance (U ⊗ X) (U ⊗ M ⊗ Z) (U ⊗ Z) M (U ◁ a) (σ U M ▷ Z) (by typing) (by typing)
        (by typing) (by typing)]
  exact (D.loop_eq (by typing) (by typing) key).symm

/-- A morphism slides around the loop, delayed on its way back in. -/
theorem loop_sliding (N : P.Ob) (a k : P.Hom) (dom_a : P.dom a = X ⊗ ∂M)
    (cod_a : P.cod a = N ⊗ Z) (dom_k : P.dom k = N) (cod_k : P.cod k = M) :
    D.loop X Z M (a ≫ k ▷ Z) = D.loop X Z N (X ◁ P.delay k ≫ a) := by
  have spec := D.loop_spec (X := X) (Z := Z) (M := N) (g := X ◁ P.delay k ≫ a) (by typing)
    (by typing)
  exact D.loop_eq (by typing) (by typing)
    ((D.sliding X Z M N a k dom_a cod_a dom_k cod_k).trans spec.2.2.symm)

/-- The loop over a tensor is the loop over its second factor inside that
over its first. -/
theorem loop_joining (N : P.Ob) (g : P.Hom) (dom_g : P.dom g = X ⊗ ∂(M ⊗ N))
    (cod_g : P.cod g = (M ⊗ N) ⊗ Z) :
    D.loop X Z (M ⊗ N) g
      = D.loop X Z M (D.loop (X ⊗ ∂M) (M ⊗ Z) N (g ≫ σ M N ▷ Z)) := by
  have inner := D.loop_spec (X := X ⊗ ∂M) (Z := M ⊗ Z) (M := N) (g := g ≫ σ M N ▷ Z)
    (by typing) (by typing)
  have outer := D.loop_spec (X := X) (Z := Z) (M := M) inner.1 inner.2.1
  have key : D.loopHom X Z (M ⊗ N) g
      = D.comp (D.bendCod X M (D.pos (D.loop (X ⊗ ∂M) (M ⊗ Z) N (g ≫ σ M N ▷ Z))))
        (D.bendDom M Z (D.pos (P.id (M ⊗ Z)))) := by
    rw [inner.2.2]
    exact D.joining X Z M N g dom_g cod_g
  exact D.loop_eq dom_g cod_g (key.trans outer.2.2.symm)

/-- The delay preserves the loop. -/
theorem delay_loop' (g : P.Hom) (dom_g : P.dom g = X ⊗ ∂M) (cod_g : P.cod g = M ⊗ Z) :
    P.delay (D.loop X Z M g) = D.loop (∂X) (∂Z) (∂M) (P.delay g) :=
  (D.loop_eq (by typing) (by typing)
    (D.delay_loop X Z M g _ dom_g cod_g (D.loop_spec dom_g cod_g).2.2.symm)).symm

/-- The feedback of `f : X ⊗ ∂M ⟶ Y ⊗ M`, the memory on the right: the loop
of `f` with the memory swapped to the left. -/
noncomputable def feedback (X Y M : P.Ob) (f : P.Hom) : P.Hom :=
  D.loop X Y M (f ≫ σ Y M)

variable (Y : P.Ob) (f : P.Hom)

theorem dom_feedback (dom_f : P.dom f = X ⊗ ∂M) (cod_f : P.cod f = Y ⊗ M) :
    P.dom (D.feedback X Y M f) = X :=
  (D.loop_spec (by typing) (by typing)).1

theorem cod_feedback (dom_f : P.dom f = X ⊗ ∂M) (cod_f : P.cod f = Y ⊗ M) :
    P.cod (D.feedback X Y M f) = Y :=
  (D.loop_spec (by typing) (by typing)).2.1

/-- Composing through the negative object `M*` is the feedback over `M`. -/
theorem comp_bends (X Y Z M : P.Ob) (a b : P.Hom) (dom_a : P.dom a = X ⊗ ∂M)
    (cod_a : P.cod a = Y) (dom_b : P.dom b = Y) (cod_b : P.cod b = M ⊗ Z) :
    D.comp (D.bendCod X M (D.pos a)) (D.bendDom M Z (D.pos b))
      = D.pos (D.feedback X Z M ((a ≫ b) ≫ σ M Z)) := by
  unfold feedback
  rw [P.assoc (a ≫ b) (σ M Z) (σ Z M) (by typing) (by typing), P.swap_swap,
    P.comp_id_of (by typing), D.balance X Y Z M a b dom_a cod_a dom_b cod_b]
  exact (D.loop_spec (X := X) (Z := Z) (M := M) (g := a ≫ b) (by typing) (by typing)).2.2.symm

/-- Composition through a negative object is dinatural in it: a morphism
`k : N ⟶ M` acts on the output that the second morphism bends, or, delayed, on
the input that the first one bends. -/
theorem comp_dinatural (X Y Z M N : P.Ob) (a b k : P.Hom) (dom_a : P.dom a = X ⊗ ∂M)
    (cod_a : P.cod a = Y) (dom_b : P.dom b = Y) (cod_b : P.cod b = N ⊗ Z)
    (dom_k : P.dom k = N) (cod_k : P.cod k = M) :
    D.comp (D.bendCod X M (D.pos a)) (D.bendDom M Z (D.pos (b ≫ k ▷ Z)))
      = D.comp (D.bendCod X N (D.pos (X ◁ P.delay k ≫ a))) (D.bendDom N Z (D.pos b)) := by
  rw [D.balance X Y Z M a (b ≫ k ▷ Z) dom_a cod_a (by typing) (by typing),
    D.balance X Y Z N (X ◁ P.delay k ≫ a) b (by typing) (by typing) dom_b cod_b,
    ← P.assoc a b (k ▷ Z) (by typing) (by typing),
    D.sliding X Z M N (a ≫ b) k (by typing) (by typing) dom_k cod_k,
    P.assoc (X ◁ P.delay k) a b (by typing) (by typing)]

/-- Feeding back the unit does nothing. -/
theorem vanishing (dom_f : P.dom f = X) (cod_f : P.cod f = Y) : D.feedback X Y I f = f := by
  unfold feedback
  rw [P.swap_unit_right, P.comp_id_of cod_f]
  exact D.loop_unit X Y f dom_f cod_f

/-- Feeding back a tensor is feeding back its factors in turn. -/
theorem feedback_joining (N : P.Ob) (dom_f : P.dom f = X ⊗ ∂(M ⊗ N))
    (cod_f : P.cod f = Y ⊗ (M ⊗ N)) :
    D.feedback X Y (M ⊗ N) f = D.feedback X Y M (D.feedback (X ⊗ ∂M) (Y ⊗ M) N f) := by
  unfold feedback
  rw [D.loop_joining X Y M N _ (by typing) (by typing),
    D.loop_comp_pos (X ⊗ ∂M) (Y ⊗ M) N _ (σ Y M) (by typing) (by typing) (by typing),
    P.cod_swap, P.assoc f (σ Y (M ⊗ N)) (σ M N ▷ Y) (by typing) (by typing),
    P.assoc f (σ (Y ⊗ M) N) (N ◁ σ Y M) (by typing) (by typing), P.swap_tensor_swap]

/-- Feedback commutes with whiskering on the left. -/
theorem strength (U : P.Ob) (dom_f : P.dom f = X ⊗ ∂M) (cod_f : P.cod f = Y ⊗ M) :
    U ◁ D.feedback X Y M f = D.feedback (U ⊗ X) (U ⊗ Y) M (U ◁ f) := by
  unfold feedback
  rw [D.whiskerLeft_loop X Y M U _ (by typing) (by typing),
    P.whiskerLeft_comp _ _ _ (by typing), P.assoc _ _ _ (by typing) (by typing),
    ← P.swap_tensor]

/-- Feedback is natural in its domain and its codomain. -/
theorem tightening (g h : P.Hom) (dom_f : P.dom f = X ⊗ ∂M) (cod_f : P.cod f = Y ⊗ M)
    (cod_g : P.cod g = X) (dom_h : P.dom h = Y) :
    D.feedback (P.dom g) (P.cod h) M ((g ▷ ∂M ≫ f) ≫ h ▷ M)
      = (g ≫ D.feedback X Y M f) ≫ h := by
  unfold feedback
  have natural := P.swap_natural h M
  rw [dom_h] at natural
  rw [D.pos_comp_loop X Y M _ g (by typing) (by typing) cod_g,
    D.loop_comp_pos (P.dom g) Y M _ h (by typing) (by typing) dom_h]
  congr 1
  reassoc
  rw [natural]

/-- A morphism slides around the feedback, delayed on its way back in. -/
theorem feedback_sliding (N : P.Ob) (k : P.Hom) (dom_f : P.dom f = X ⊗ ∂M)
    (cod_f : P.cod f = Y ⊗ N) (dom_k : P.dom k = N) (cod_k : P.cod k = M) :
    D.feedback X Y M (f ≫ Y ◁ k) = D.feedback X Y N (X ◁ P.delay k ≫ f) := by
  unfold feedback
  have natural := P.swap_natural' k Y
  rw [dom_k, cod_k] at natural
  have inner : (f ≫ Y ◁ k) ≫ σ Y M = (f ≫ σ Y N) ≫ k ▷ Y := by
    reassoc
    rw [natural]
  rw [inner, D.loop_sliding X Y M N (f ≫ σ Y N) k (by typing) (by typing) dom_k cod_k,
    P.assoc _ _ _ (by typing) (by typing)]

/-- The delay preserves the feedback. -/
theorem delay_feedback (dom_f : P.dom f = X ⊗ ∂M) (cod_f : P.cod f = Y ⊗ M) :
    P.delay (D.feedback X Y M f) = D.feedback (∂X) (∂Y) (∂M) (P.delay f) := by
  unfold feedback
  rw [D.delay_loop' X Y M _ (by typing) (by typing), P.delay_comp _ _ (by typing),
    P.delay_swap]

/-- The feedback category a compact semicategory makes of `P`. -/
noncomputable def strictFeedback : StrictFeedback.{u, v} :=
  { P.toStrictPremonoidal with
    exchange := P.exchange
    delayOb := P.delayOb
    delay := P.delay
    delayOb_unit := P.delayOb_unit
    delayOb_tensor := P.delayOb_tensor
    dom_delay := P.dom_delay
    cod_delay := P.cod_delay
    delay_id := P.delay_id
    delay_comp := P.delay_comp
    delay_whiskerLeft := P.delay_whiskerLeft
    delay_whiskerRight := P.delay_whiskerRight
    feedback := D.feedback
    dom_feedback := fun X Y M f => D.dom_feedback X M Y f
    cod_feedback := fun X Y M f => D.cod_feedback X M Y f
    vanishing := fun X Y f => D.vanishing X Y f
    joining := fun X Y M N f => D.feedback_joining X M Y f N
    strength := fun U X Y M f => D.strength X M Y f U
    tightening := fun X Y M f g h => D.tightening X M Y f g h
    sliding := fun X Y M N f k => D.feedback_sliding X M Y f N k
    delay_feedback := fun X Y M f => D.delay_feedback X M Y f }

/-- The symmetric feedback category a compact semicategory makes of `P`: `P`
with the loop for its feedback. -/
noncomputable def feedbackCategory : SymmetricFeedback.{u, v} :=
  { D.strictFeedback, P with }

/-- Nothing of `P` changes. -/
theorem toSymmetricDelay_feedbackCategory : D.feedbackCategory.toSymmetricDelay = P := rfl

end loop

section isLoop

variable {C : SymmetricFeedback.{u, v}}
  (D : AbstractCompact.{u, v, u', v'} C.toSymmetricDelay)

local infixr:80 " ≫ " => C.comp
local infixr:90 " ⊗ " => C.tensor
local prefix:max "∂" => C.delayOb
local notation "σ" => C.swap

/-- The feedback of `C` is the loop of a compact semicategory over it:
composing through the negative object `M*` is the feedback over `M`. -/
def IsLoop : Prop :=
  ∀ X Y Z M a b, C.dom a = X ⊗ ∂M → C.cod a = Y → C.dom b = Y → C.cod b = M ⊗ Z →
    D.comp (D.bendCod X M (D.pos a)) (D.bendDom M Z (D.pos b))
      = D.pos (C.feedback X Z M ((a ≫ b) ≫ σ M Z))

/-- A compact semicategory decides the feedback: the one that its loop is, is
the one it makes. -/
theorem IsLoop.unique (loop : D.IsLoop) (X Y M : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = X ⊗ ∂M) (cod_f : C.cod f = Y ⊗ M) :
    C.feedback X Y M f = D.feedback X Y M f := by
  have cancel : (f ≫ σ Y M) ≫ σ M Y = f := by
    rw [C.assoc _ _ _ (by typing) (by typing), C.swap_swap, C.comp_id_of cod_f]
  have left := loop X (Y ⊗ M) Y M f (σ Y M) dom_f cod_f (by typing) (by typing)
  have right := D.comp_bends X (Y ⊗ M) Y M f (σ Y M) dom_f cod_f (C.dom_swap Y M)
    (C.cod_swap Y M)
  have equal := D.pos_injective _ _ (left.symm.trans right)
  rw [cancel] at equal
  exact equal

end isLoop

section over

variable {P : SymmetricDelay.{u, v}} (D : AbstractCompact.{u, v, u', v'} P)

/-- The same compact semicategory, over the feedback category it makes. -/
noncomputable def over : AbstractCompact.{u, v, u', v'} D.feedbackCategory.toSymmetricDelay :=
  D

/-- The feedback a compact semicategory makes is its loop. -/
theorem isLoop_over : D.over.IsLoop := fun X Y Z M a b dom_a cod_a dom_b cod_b =>
  D.comp_bends X Y Z M a b dom_a cod_a dom_b cod_b

end over

end AbstractCompact

end DisCoLean.Feedback
