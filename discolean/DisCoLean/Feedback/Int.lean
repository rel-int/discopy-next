import DisCoLean.Feedback.Middle
import DisCoLean.Feedback.Semicategory

/-!
# The Int of a feedback category

The Int construction of Joyal, Street and Verity (1996) with a feedback where
they have a trace. An object is a pair `(X⁺, X⁻)` of objects of a symmetric
feedback category `C`, and a morphism from `(X⁺, X⁻)` to `(Y⁺, Y⁻)` is one of
`C`,

    X⁺ ⊗ ∂Y⁻ ⟶ X⁻ ⊗ Y⁺

with the negative object of the codomain delayed. The composition of `f` and
`g` feeds back the negative object they share: `f` then `g` side by side, with
no symmetry between them, under a feedback over the memory in the middle,
`IntHom.compHom`. It is associative, `IntHom.assoc`, since two feedbacks
commute, so that the Int is a semicategory, `SymmetricFeedback.int`.

It is not a category: an identity on `(X⁺, X⁻)` would be a morphism
`X⁺ ⊗ ∂X⁻ ⟶ X⁻ ⊗ X⁺`, and nothing goes from an object to itself undelayed.
On the positive objects `(X, I)` it is one, and it is `C`: a morphism between
them is a morphism of `C`, `IntHom.full`, composed as in `C`,
`IntHom.pos_comp`, whose identities are units for every morphism from or to
them, `IntHom.pos_id_comp` and `IntHom.comp_pos_id`. A morphism between
negative objects, from `(I, B)` to `(I, A)`, is one of `C` from the delay of
`A` to `B`, `IntHom.negative`.

The feedback of `C` is a composition of its Int, `IntHom.pos_feedback`: a
morphism `f : X ⊗ ∂M ⟶ Y ⊗ M` with its memory bent into a negative output,
`IntHom.bend`, then the cup of the memory, `IntHom.cup`. The cup goes from
`(M, M)` to the unit and the cap, `IntHom.cap`, from the unit to `(∂M, M)`:
the two do not compose into a snake unless the delay is the identity.
-/

namespace DisCoLean.Feedback

universe u v

open DisCoLean.Cat DisCoLean.Monoidal

/-- A morphism of the Int of a symmetric feedback category: a morphism
`X⁺ ⊗ ∂Y⁻ ⟶ X⁻ ⊗ Y⁺` from the pair `(X⁺, X⁻)` to the pair `(Y⁺, Y⁻)`. -/
structure IntHom (C : SymmetricFeedback.{u, v}) where
  dom : C.Ob × C.Ob
  cod : C.Ob × C.Ob
  hom : C.Hom
  dom_hom : C.dom hom = C.tensor dom.1 (C.delayOb cod.2)
  cod_hom : C.cod hom = C.tensor dom.2 cod.1

namespace IntHom

variable {C : SymmetricFeedback.{u, v}}

local infixr:80 " ≫ " => C.comp
local infixr:90 " ⊗ " => C.tensor
local infixr:81 " ◁ " => C.whiskerLeft
local infixl:81 " ▷ " => C.whiskerRight
local prefix:max "∂" => C.delayOb

theorem ext {f g : IntHom C} (dom : f.dom = g.dom) (cod : f.cod = g.cod)
    (hom : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases dom
  cases cod
  cases hom
  rfl

/-- The morphism of a composition: the two side by side, the negative object
they share fed back from the middle. -/
def compHom (f g : IntHom C) : C.Hom :=
  C.feedbackMid f.dom.1 (∂g.cod.2) f.dom.2 g.cod.1 f.cod.2
    (f.hom ▷ ∂g.cod.2 ≫ f.dom.2 ◁ g.hom)

theorem dom_compHom {f g : IntHom C} (composable : f.cod = g.dom) :
    C.dom (f.compHom g) = f.dom.1 ⊗ ∂g.cod.2 := by
  have dom_f := f.dom_hom
  have cod_f := f.cod_hom
  have dom_g := g.dom_hom
  have cod_g := g.cod_hom
  rw [← composable] at dom_g cod_g
  exact C.dom_feedbackMid _ _ _ _ _ _ (by typing) (by typing)

theorem cod_compHom {f g : IntHom C} (composable : f.cod = g.dom) :
    C.cod (f.compHom g) = f.dom.2 ⊗ g.cod.1 := by
  have dom_f := f.dom_hom
  have cod_f := f.cod_hom
  have dom_g := g.dom_hom
  have cod_g := g.cod_hom
  rw [← composable] at dom_g cod_g
  exact C.cod_feedbackMid _ _ _ _ _ _ (by typing) (by typing)

open Classical in
/-- The composition of two morphisms: the first one when they do not compose,
of which nothing is said. -/
noncomputable def comp (f g : IntHom C) : IntHom C :=
  if composable : f.cod = g.dom then
    ⟨f.dom, g.cod, f.compHom g, dom_compHom composable, cod_compHom composable⟩
  else f

variable {f g : IntHom C}

theorem dom_comp (composable : f.cod = g.dom) : (f.comp g).dom = f.dom := by
  rw [comp, dite_eq_left composable]

theorem cod_comp (composable : f.cod = g.dom) : (f.comp g).cod = g.cod := by
  rw [comp, dite_eq_left composable]

theorem hom_comp (composable : f.cod = g.dom) : (f.comp g).hom = f.compHom g := by
  rw [comp, dite_eq_left composable]

/-- Composition is associative, on the morphisms of the feedback category:
either way, the three are side by side under two feedbacks, which commute. -/
theorem compHom_assoc (Xp Xn Yp Yn Zp Zn Wp Wn : C.Ob) (f g k : C.Hom)
    (dom_f : C.dom f = Xp ⊗ ∂Yn) (cod_f : C.cod f = Xn ⊗ Yp)
    (dom_g : C.dom g = Yp ⊗ ∂Zn) (cod_g : C.cod g = Yn ⊗ Zp)
    (dom_k : C.dom k = Zp ⊗ ∂Wn) (cod_k : C.cod k = Zn ⊗ Wp) :
    C.feedbackMid Xp (∂Wn) Xn Wp Zn
        (C.feedbackMid Xp (∂Zn) Xn Zp Yn (f ▷ ∂Zn ≫ Xn ◁ g) ▷ ∂Wn ≫ Xn ◁ k)
      = C.feedbackMid Xp (∂Wn) Xn Wp Yn
        (f ▷ ∂Wn ≫ Xn ◁ C.feedbackMid Yp (∂Wn) Yn Wp Zn (g ▷ ∂Wn ≫ Yn ◁ k)) := by
  have core : (f ▷ ∂Zn ≫ Xn ◁ g) ▷ ∂Wn ≫ (Xn ⊗ Yn) ◁ k
      = f ▷ (∂Zn ⊗ ∂Wn) ≫ Xn ◁ (g ▷ ∂Wn ≫ Yn ◁ k) := by
    rw [C.comp_whiskerRight _ _ _ (by typing), ← C.whiskerRight_tensor, C.whisker_assoc,
      C.tensor_whiskerLeft, C.whiskerLeft_comp _ _ _ (by typing),
      C.assoc _ _ _ (by typing) (by typing)]
  have left := C.feedbackMid_comp_whiskerLeft Xp (∂Zn ⊗ ∂Wn) Xn (Zp ⊗ ∂Wn) Yn
    ((f ▷ ∂Zn ≫ Xn ◁ g) ▷ ∂Wn) k (by typing) (by typing) dom_k
  rw [cod_k] at left
  have right := C.whiskerRight_comp_feedbackMid (Xn ⊗ Yp) (∂Wn) (Xn ⊗ Yn) Wp Zn
    (Xn ◁ (g ▷ ∂Wn ≫ Yn ◁ k)) f (by typing) (by typing) cod_f
  rw [dom_f] at right
  rw [C.feedbackMid_whiskerRight Xp (∂Zn) Xn Zp Yn _ (∂Wn) (by typing) (by typing), ← left,
    C.whiskerLeft_feedbackMid Yp (∂Wn) Yn Wp Zn _ Xn (by typing) (by typing), ← right,
    C.feedbackMid_comm Xp (∂Wn) Xn Wp Yn Zn _ (by typing) (by typing), core]

/-- Composition is associative. -/
theorem assoc (f g k : IntHom C) (composable : f.cod = g.dom)
    (composable' : g.cod = k.dom) : (f.comp g).comp k = f.comp (g.comp k) := by
  have left : (f.comp g).cod = k.dom := (cod_comp composable).trans composable'
  have right : f.cod = (g.comp k).dom := composable.trans (dom_comp composable').symm
  apply ext
  · rw [dom_comp left, dom_comp composable, dom_comp right]
  · rw [cod_comp left, cod_comp right, cod_comp composable']
  · have core := compHom_assoc f.dom.1 f.dom.2 g.dom.1 g.dom.2 k.dom.1 k.dom.2 k.cod.1
      k.cod.2 f.hom g.hom k.hom (by rw [f.dom_hom, composable])
      (by rw [f.cod_hom, composable]) (by rw [g.dom_hom, composable'])
      (by rw [g.cod_hom, composable']) k.dom_hom k.cod_hom
    rw [hom_comp left, hom_comp right]
    unfold compHom
    rw [dom_comp composable, cod_comp composable, hom_comp composable,
      cod_comp composable', hom_comp composable']
    unfold compHom
    rw [composable, composable']
    exact core

/-- A morphism of the feedback category as one of its Int, between positive
objects. -/
def pos (f : C.Hom) : IntHom C where
  dom := (C.dom f, C.unit)
  cod := (C.cod f, C.unit)
  hom := f
  dom_hom := by typing
  cod_hom := by typing

/-- The inclusion is faithful. -/
theorem pos_injective {f g : C.Hom} (equal : pos f = pos g) : f = g :=
  congrArg hom equal

/-- The inclusion preserves composition: between positive objects, the
feedback of a composition is over the unit. -/
theorem pos_comp (f g : C.Hom) (composable : C.cod f = C.dom g) :
    pos (f ≫ g) = (pos f).comp (pos g) := by
  have composable' : (pos f).cod = (pos g).dom := by simp only [pos, composable]
  apply ext
  · rw [dom_comp composable']
    simp only [pos, C.dom_comp f g composable]
  · rw [cod_comp composable']
    simp only [pos, C.cod_comp f g composable]
  · rw [hom_comp composable']
    simp only [compHom, pos, C.delayOb_unit, C.whiskerRight_unit, C.unit_whiskerLeft]
    exact (C.feedbackMid_unit _ _ _ _ _ (by typing) (by typing)).symm

/-- The identity of a positive object is one for every morphism from it. -/
theorem pos_id_comp (t : IntHom C) (X : C.Ob) (dom_t : t.dom = (X, C.unit)) :
    (pos (C.id X)).comp t = t := by
  have composable : (pos (C.id X)).cod = t.dom := by simp only [pos, dom_t, C.cod_id]
  have dom_hom := t.dom_hom
  have cod_hom := t.cod_hom
  rw [dom_t] at dom_hom cod_hom
  apply ext
  · rw [dom_comp composable, dom_t]
    simp only [pos, C.dom_id]
  · rw [cod_comp composable]
  · rw [hom_comp composable]
    simp only [compHom, pos, C.dom_id, C.id_whiskerRight, C.unit_whiskerLeft]
    rw [C.id_comp_of (by typing), C.feedbackMid_unit _ _ _ _ _ (by typing) (by typing)]

/-- The identity of a positive object is one for every morphism to it. -/
theorem comp_pos_id (t : IntHom C) (Y : C.Ob) (cod_t : t.cod = (Y, C.unit)) :
    t.comp (pos (C.id Y)) = t := by
  have composable : t.cod = (pos (C.id Y)).dom := by simp only [pos, cod_t, C.dom_id]
  have dom_hom := t.dom_hom
  have cod_hom := t.cod_hom
  rw [cod_t] at dom_hom cod_hom
  apply ext
  · rw [dom_comp composable]
  · rw [cod_comp composable, cod_t]
    simp only [pos, C.cod_id]
  · rw [hom_comp composable]
    simp only [compHom, pos, cod_t, C.cod_id, C.delayOb_unit, C.whiskerRight_unit,
      C.whiskerLeft_id]
    rw [C.comp_id_of (by typing), C.feedbackMid_unit _ _ _ _ _ (by typing) (by typing)]

/-- The inclusion is full: a morphism between positive objects is a morphism
of the feedback category between them. -/
theorem full (t : IntHom C) (X Y : C.Ob) (dom_t : t.dom = (X, C.unit))
    (cod_t : t.cod = (Y, C.unit)) : C.dom t.hom = X ∧ C.cod t.hom = Y ∧ t = pos t.hom := by
  have dom_hom := t.dom_hom
  have cod_hom := t.cod_hom
  rw [dom_t, cod_t] at dom_hom cod_hom
  have dom_hom' : C.dom t.hom = X := by typing
  have cod_hom' : C.cod t.hom = Y := by typing
  refine ⟨dom_hom', cod_hom', ext ?_ ?_ rfl⟩
  · simp only [pos, dom_t, dom_hom']
  · simp only [pos, cod_t, cod_hom']

/-- A morphism between negative objects, from `(I, B)` to `(I, A)`, is a
morphism from the delay of `A` to `B`: composing two of them costs a delay,
and none is an identity unless the delay is. -/
theorem negative (t : IntHom C) (A B : C.Ob) (dom_t : t.dom = (C.unit, B))
    (cod_t : t.cod = (C.unit, A)) : C.dom t.hom = ∂A ∧ C.cod t.hom = B := by
  have dom_hom := t.dom_hom
  have cod_hom := t.cod_hom
  rw [dom_t, cod_t] at dom_hom cod_hom
  exact ⟨by typing, by typing⟩

/-- A morphism `f : X ⊗ ∂M ⟶ P` with its delayed input bent into a negative
output: a morphism from `(X, I)` to `(P, M)`. -/
def bend (X P M : C.Ob) (f : C.Hom) (dom_f : C.dom f = X ⊗ ∂M) (cod_f : C.cod f = P) :
    IntHom C where
  dom := (X, C.unit)
  cod := (P, M)
  hom := f
  dom_hom := dom_f
  cod_hom := by typing

/-- The cup of `M` beside `Y`, from `(Y ⊗ M, M)` to `(Y, I)`: the symmetry of
`Y` and `M`, which is the identity of `M` when `Y` is the unit. -/
def cup (Y M : C.Ob) : IntHom C where
  dom := (Y ⊗ M, M)
  cod := (Y, C.unit)
  hom := C.swap Y M
  dom_hom := by typing
  cod_hom := by typing

/-- The cap of `M`, from `(I, I)` to `(∂M, M)`: the identity of its delay. -/
def cap (M : C.Ob) : IntHom C := bend C.unit (∂M) M (C.id (∂M)) (by typing) (by typing)

/-- The cup of `M` beside the unit is the identity of `M`. -/
theorem hom_cup_unit (M : C.Ob) : (cup C.unit M).hom = C.id M := C.swap_unit_left M

/-- The feedback of the feedback category is a composition of its Int: the
morphism with its memory bent, then the cup of the memory. -/
theorem pos_feedback (X Y M : C.Ob) (f : C.Hom) (dom_f : C.dom f = X ⊗ ∂M)
    (cod_f : C.cod f = Y ⊗ M) :
    pos (C.feedback X Y M f) = (bend X (Y ⊗ M) M f dom_f cod_f).comp (cup Y M) := by
  have composable : (bend X (Y ⊗ M) M f dom_f cod_f).cod = (cup Y M).dom := rfl
  apply ext
  · rw [dom_comp composable]
    simp only [pos, bend, C.dom_feedback X Y M f dom_f cod_f]
  · rw [cod_comp composable]
    simp only [pos, cup, C.cod_feedback X Y M f dom_f cod_f]
  · rw [hom_comp composable]
    simp only [compHom, SymmetricFeedback.feedbackMid, pos, bend, cup, C.delayOb_unit,
      C.whiskerRight_unit, C.unit_whiskerLeft, C.swap_unit_left, C.whiskerLeft_id,
      C.tensor_unit, C.unit_tensor]
    rw [C.id_comp_of (by typing), C.assoc _ _ _ (by typing) (by typing), C.swap_swap,
      C.comp_id_of cod_f]

end IntHom

/-- The Int of a symmetric feedback category, composed by feedback: a
semicategory. -/
noncomputable def SymmetricFeedback.int (C : SymmetricFeedback.{u, v}) :
    Semicategory.{u, max u v} where
  Ob := C.Ob × C.Ob
  Hom := IntHom C
  dom := IntHom.dom
  cod := IntHom.cod
  comp := IntHom.comp
  dom_comp _ _ := IntHom.dom_comp
  cod_comp _ _ := IntHom.cod_comp
  assoc := IntHom.assoc

end DisCoLean.Feedback
