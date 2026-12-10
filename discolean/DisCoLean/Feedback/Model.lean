import DisCoLean.Feedback.Int
import DisCoLean.Feedback.Loop

/-!
# The Int is a compact semicategory

The Int of a symmetric feedback category `C` is a compact semicategory over
`C` without its feedback, `IntHom.abstractCompact`, with the pair `(A, B)`
for the object `A ⊗ B*`. A morphism from `(X⁺, X⁻)` to `(Y⁺, Y⁻)` being one of
`C` from `X⁺ ⊗ ∂Y⁻` to `X⁻ ⊗ Y⁺`, both bends keep the morphism of `C` and move
an object between the two pairs, `IntHom.reshape`: neither needs a symmetry.
An object of `C` whiskers a morphism on the left past its negative domain,
`IntHom.whiskerLeft`, and on the right past its delayed negative codomain,
`IntHom.whiskerRight`.

The two naturalities of the bends are the two ways an object beside the
memory of a feedback passes it, `feedbackMid_shift_dom` and
`feedbackMid_shift_cod`. The four laws of the loop are four laws of the
feedback of `C`: `balance` is tightening, and `sliding`, `joining` and
`delay_loop` the laws of the same names. The feedback of `C` is the loop of
its Int, `IntHom.isLoop`, so the feedback its Int makes is its own.
-/

namespace DisCoLean.Feedback

universe u v

open DisCoLean.Cat DisCoLean.Monoidal

namespace IntHom

variable {C : SymmetricFeedback.{u, v}}

local infixr:80 " ≫ " => C.comp
local infixr:90 " ⊗ " => C.tensor
local infixr:81 " ◁ " => C.whiskerLeft
local infixl:81 " ▷ " => C.whiskerRight
local prefix:max "∂" => C.delayOb
local notation "σ" => C.swap
local notation "I" => C.unit

open Classical in
/-- The same morphism of `C` between two other pairs, when it has their type:
the morphism itself otherwise, of which nothing is said. -/
noncomputable def reshape (f : IntHom C) (X Y : C.Ob × C.Ob) : IntHom C :=
  if typed : C.dom f.hom = X.1 ⊗ ∂Y.2 ∧ C.cod f.hom = X.2 ⊗ Y.1 then
    ⟨X, Y, f.hom, typed.1, typed.2⟩
  else f

theorem hom_reshape (f : IntHom C) (X Y : C.Ob × C.Ob) : (f.reshape X Y).hom = f.hom := by
  unfold reshape
  split <;> rfl

theorem dom_reshape {f : IntHom C} {X Y : C.Ob × C.Ob}
    (dom_hom : C.dom f.hom = X.1 ⊗ ∂Y.2) (cod_hom : C.cod f.hom = X.2 ⊗ Y.1) :
    (f.reshape X Y).dom = X := by
  rw [reshape, dite_eq_left ⟨dom_hom, cod_hom⟩]

theorem cod_reshape {f : IntHom C} {X Y : C.Ob × C.Ob}
    (dom_hom : C.dom f.hom = X.1 ⊗ ∂Y.2) (cod_hom : C.cod f.hom = X.2 ⊗ Y.1) :
    (f.reshape X Y).cod = Y := by
  rw [reshape, dite_eq_left ⟨dom_hom, cod_hom⟩]

/-- A morphism whiskered by an object of `C` on the left, which passes its
negative domain. -/
def whiskerLeft (U : C.Ob) (f : IntHom C) : IntHom C where
  dom := (U ⊗ f.dom.1, f.dom.2)
  cod := (U ⊗ f.cod.1, f.cod.2)
  hom := U ◁ f.hom ≫ σ U f.dom.2 ▷ f.cod.1
  dom_hom := by
    have dom_f := f.dom_hom
    have cod_f := f.cod_hom
    typing
  cod_hom := by
    have dom_f := f.dom_hom
    have cod_f := f.cod_hom
    typing

/-- A morphism whiskered by an object of `C` on the right, which passes its
delayed negative codomain. -/
def whiskerRight (f : IntHom C) (U : C.Ob) : IntHom C where
  dom := (f.dom.1 ⊗ U, f.dom.2)
  cod := (f.cod.1 ⊗ U, f.cod.2)
  hom := f.dom.1 ◁ σ U (∂f.cod.2) ≫ f.hom ▷ U
  dom_hom := by
    have dom_f := f.dom_hom
    have cod_f := f.cod_hom
    typing
  cod_hom := by
    have dom_f := f.dom_hom
    have cod_f := f.cod_hom
    typing

/-- `bendCod A M f : (A, B) ⟶ (A', M)` for `f : (A ⊗ ∂M, B) ⟶ (A', I)`: the
same morphism of `C`. -/
noncomputable def bendCod (A M : C.Ob) (f : IntHom C) : IntHom C :=
  f.reshape (A, f.dom.2) (f.cod.1, M)

/-- `bendDom M A' f : (A, M) ⟶ (A', B')` for `f : (A, I) ⟶ (M ⊗ A', B')`: the
same morphism of `C`. -/
noncomputable def bendDom (M A' : C.Ob) (f : IntHom C) : IntHom C :=
  f.reshape (f.dom.1, M) (A', f.cod.2)

theorem dom_whiskerLeft (U : C.Ob) (f : IntHom C) :
    (whiskerLeft U f).dom = (U ⊗ f.dom.1, f.dom.2) := rfl

theorem cod_whiskerLeft (U : C.Ob) (f : IntHom C) :
    (whiskerLeft U f).cod = (U ⊗ f.cod.1, f.cod.2) := rfl

theorem dom_whiskerRight (f : IntHom C) (U : C.Ob) :
    (whiskerRight f U).dom = (f.dom.1 ⊗ U, f.dom.2) := rfl

theorem cod_whiskerRight (f : IntHom C) (U : C.Ob) :
    (whiskerRight f U).cod = (f.cod.1 ⊗ U, f.cod.2) := rfl

theorem hom_bendCod (A M : C.Ob) (f : IntHom C) : (bendCod A M f).hom = f.hom :=
  hom_reshape _ _ _

theorem hom_bendDom (M A' : C.Ob) (f : IntHom C) : (bendDom M A' f).hom = f.hom :=
  hom_reshape _ _ _

section bends

variable {A M B A' B' : C.Ob} {f : IntHom C}

theorem typed_bendCod (dom_f : f.dom = (A ⊗ ∂M, B)) (cod_f : f.cod = (A', I)) :
    C.dom f.hom = A ⊗ ∂M := by
  have dom_hom := f.dom_hom
  rw [dom_f, cod_f] at dom_hom
  typing

theorem dom_bendCod (dom_f : f.dom = (A ⊗ ∂M, B)) (cod_f : f.cod = (A', I)) :
    (bendCod A M f).dom = (A, B) := by
  rw [bendCod, dom_reshape (X := (A, f.dom.2)) (Y := (f.cod.1, M))
    (typed_bendCod dom_f cod_f) f.cod_hom, dom_f]

theorem cod_bendCod (dom_f : f.dom = (A ⊗ ∂M, B)) (cod_f : f.cod = (A', I)) :
    (bendCod A M f).cod = (A', M) := by
  rw [bendCod, cod_reshape (X := (A, f.dom.2)) (Y := (f.cod.1, M))
    (typed_bendCod dom_f cod_f) f.cod_hom, cod_f]

theorem typed_bendDom (dom_f : f.dom = (A, I)) (cod_f : f.cod = (M ⊗ A', B')) :
    C.cod f.hom = M ⊗ A' := by
  have cod_hom := f.cod_hom
  rw [dom_f, cod_f] at cod_hom
  typing

theorem dom_bendDom (dom_f : f.dom = (A, I)) (cod_f : f.cod = (M ⊗ A', B')) :
    (bendDom M A' f).dom = (A, M) := by
  rw [bendDom, dom_reshape (X := (f.dom.1, M)) (Y := (A', f.cod.2)) f.dom_hom
    (typed_bendDom dom_f cod_f), dom_f]

theorem cod_bendDom (dom_f : f.dom = (A, I)) (cod_f : f.cod = (M ⊗ A', B')) :
    (bendDom M A' f).cod = (A', B') := by
  rw [bendDom, cod_reshape (X := (f.dom.1, M)) (Y := (A', f.cod.2)) f.dom_hom
    (typed_bendDom dom_f cod_f), cod_f]

/-- Every morphism with a negative codomain is a bend. -/
theorem bendCod_surjective (dom_f : f.dom = (A, B)) (cod_f : f.cod = (A', M)) :
    ∃ s : IntHom C, s.dom = (A ⊗ ∂M, B) ∧ s.cod = (A', I) ∧ bendCod A M s = f := by
  have dom_hom := f.dom_hom
  have cod_hom := f.cod_hom
  rw [dom_f, cod_f] at dom_hom cod_hom
  have dom_s : (f.reshape (A ⊗ ∂M, B) (A', I)).dom = (A ⊗ ∂M, B) :=
    dom_reshape (by typing) (by typing)
  have cod_s : (f.reshape (A ⊗ ∂M, B) (A', I)).cod = (A', I) :=
    cod_reshape (by typing) (by typing)
  refine ⟨_, dom_s, cod_s, ext ?_ ?_ ?_⟩
  · rw [dom_bendCod dom_s cod_s, dom_f]
  · rw [cod_bendCod dom_s cod_s, cod_f]
  · rw [hom_bendCod, hom_reshape]

/-- Every morphism with a negative domain is a bend. -/
theorem bendDom_surjective (dom_f : f.dom = (A, M)) (cod_f : f.cod = (A', B')) :
    ∃ s : IntHom C, s.dom = (A, I) ∧ s.cod = (M ⊗ A', B') ∧ bendDom M A' s = f := by
  have dom_hom := f.dom_hom
  have cod_hom := f.cod_hom
  rw [dom_f, cod_f] at dom_hom cod_hom
  have dom_s : (f.reshape (A, I) (M ⊗ A', B')).dom = (A, I) :=
    dom_reshape (by typing) (by typing)
  have cod_s : (f.reshape (A, I) (M ⊗ A', B')).cod = (M ⊗ A', B') :=
    cod_reshape (by typing) (by typing)
  refine ⟨_, dom_s, cod_s, ext ?_ ?_ ?_⟩
  · rw [dom_bendDom dom_s cod_s, dom_f]
  · rw [cod_bendDom dom_s cod_s, cod_f]
  · rw [hom_bendDom, hom_reshape]

end bends

/-- Two parallel morphisms with the same bend are equal. -/
theorem bendCod_injective (A M : C.Ob) {s t : IntHom C} (dom : s.dom = t.dom)
    (cod : s.cod = t.cod) (equal : bendCod A M s = bendCod A M t) : s = t :=
  ext dom cod ((hom_bendCod A M s).symm.trans ((congrArg hom equal).trans (hom_bendCod A M t)))

/-- Two parallel morphisms with the same bend are equal. -/
theorem bendDom_injective (M A' : C.Ob) {s t : IntHom C} (dom : s.dom = t.dom)
    (cod : s.cod = t.cod) (equal : bendDom M A' s = bendDom M A' t) : s = t :=
  ext dom cod
    ((hom_bendDom M A' s).symm.trans ((congrArg hom equal).trans (hom_bendDom M A' t)))

/-- Bending the codomain is natural in the domain: the delayed input passes
the memory of the composition. -/
theorem comp_bendCod (M A₀ B₀ A B A' : C.Ob) (g f : IntHom C) (dom_g : g.dom = (A₀, B₀))
    (cod_g : g.cod = (A, B)) (dom_f : f.dom = (A ⊗ ∂M, B)) (cod_f : f.cod = (A', I)) :
    g.comp (bendCod A M f) = bendCod A₀ M ((whiskerRight g (∂M)).comp f) := by
  have dom_bend := dom_bendCod dom_f cod_f
  have cod_bend := cod_bendCod dom_f cod_f
  have composable : g.cod = (bendCod A M f).dom := cod_g.trans dom_bend.symm
  have composable' : (whiskerRight g (∂M)).cod = f.dom := by
    simp only [whiskerRight, cod_g, dom_f]
  have dom_comp' : ((whiskerRight g (∂M)).comp f).dom = (A₀ ⊗ ∂M, B₀) := by
    rw [dom_comp composable']
    simp only [whiskerRight, dom_g]
  have cod_comp' : ((whiskerRight g (∂M)).comp f).cod = (A', I) := by
    rw [cod_comp composable', cod_f]
  have dom_hom_g := g.dom_hom
  have cod_hom_g := g.cod_hom
  have dom_hom_f := f.dom_hom
  have cod_hom_f := f.cod_hom
  rw [dom_g, cod_g] at dom_hom_g cod_hom_g
  rw [dom_f, cod_f] at dom_hom_f cod_hom_f
  apply ext
  · rw [dom_comp composable, dom_bendCod dom_comp' cod_comp', dom_g]
  · rw [cod_comp composable, cod_bend, cod_bendCod dom_comp' cod_comp']
  · rw [hom_comp composable, hom_bendCod, hom_comp composable']
    simp only [compHom, whiskerRight, hom_bendCod, cod_bend, dom_g, cod_g, cod_f,
      C.delayOb_unit, C.whiskerRight_unit]
    have key := C.feedbackMid_shift_dom A₀ I B₀ A' B (g.hom ▷ ∂M ≫ B₀ ◁ f.hom) (∂M)
      (by typing) (by typing)
    rw [C.whiskerRight_unit, C.tensor_unit] at key
    rw [← key, C.assoc _ _ _ (by typing) (by typing)]

/-- Bending the domain is natural in the codomain: the output passes the
memory of the composition. -/
theorem bendDom_comp (M A A' B' A'' B'' : C.Ob) (p h : IntHom C) (dom_p : p.dom = (A, I))
    (cod_p : p.cod = (M ⊗ A', B')) (dom_h : h.dom = (A', B')) (cod_h : h.cod = (A'', B'')) :
    (bendDom M A' p).comp h = bendDom M A'' (p.comp (whiskerLeft M h)) := by
  have dom_bend := dom_bendDom dom_p cod_p
  have cod_bend := cod_bendDom dom_p cod_p
  have composable : (bendDom M A' p).cod = h.dom := cod_bend.trans dom_h.symm
  have composable' : p.cod = (whiskerLeft M h).dom := by
    simp only [whiskerLeft, cod_p, dom_h]
  have dom_comp' : (p.comp (whiskerLeft M h)).dom = (A, I) := by
    rw [dom_comp composable', dom_p]
  have cod_comp' : (p.comp (whiskerLeft M h)).cod = (M ⊗ A'', B'') := by
    rw [cod_comp composable']
    simp only [whiskerLeft, cod_h]
  have dom_hom_p := p.dom_hom
  have cod_hom_p := p.cod_hom
  have dom_hom_h := h.dom_hom
  have cod_hom_h := h.cod_hom
  rw [dom_p, cod_p] at dom_hom_p cod_hom_p
  rw [dom_h, cod_h] at dom_hom_h cod_hom_h
  apply ext
  · rw [dom_comp composable, dom_bend, dom_bendDom dom_comp' cod_comp']
  · rw [cod_comp composable, cod_bendDom dom_comp' cod_comp', cod_h]
  · rw [hom_comp composable, hom_bendDom, hom_comp composable']
    simp only [compHom, whiskerLeft, hom_bendDom, dom_bend, cod_bend, dom_p, dom_h, cod_h,
      cod_p, C.unit_whiskerLeft]
    have key := C.feedbackMid_shift_cod A (∂B'') I A'' B' (p.hom ▷ ∂B'' ≫ M ◁ h.hom) M
      (by typing) (by typing)
    rw [C.unit_tensor, C.unit_whiskerLeft] at key
    rw [key, C.assoc _ _ _ (by typing) (by typing)]

/-- The two bends commute. -/
theorem bendCod_bendDom (A N M A' : C.Ob) (p : IntHom C) (dom_p : p.dom = (A ⊗ ∂N, I))
    (cod_p : p.cod = (M ⊗ A', I)) :
    bendCod A N (bendDom M A' p) = bendDom M A' (bendCod A N p) := by
  have dom_dom := dom_bendDom dom_p cod_p
  have cod_dom := cod_bendDom dom_p cod_p
  have dom_cod := dom_bendCod dom_p cod_p
  have cod_cod := cod_bendCod dom_p cod_p
  apply ext
  · rw [dom_bendCod dom_dom cod_dom, dom_bendDom dom_cod cod_cod]
  · rw [cod_bendCod dom_dom cod_dom, cod_bendDom dom_cod cod_cod]
  · simp only [hom_bendCod, hom_bendDom]

/-- Whiskering on the left commutes with bending the codomain. -/
theorem whiskerLeft_bendCod (U A M B A' : C.Ob) (f : IntHom C)
    (dom_f : f.dom = (A ⊗ ∂M, B)) (cod_f : f.cod = (A', I)) :
    whiskerLeft U (bendCod A M f) = bendCod (U ⊗ A) M (whiskerLeft U f) := by
  have dom_bend := dom_bendCod dom_f cod_f
  have cod_bend := cod_bendCod dom_f cod_f
  have dom_whisker : (whiskerLeft U f).dom = ((U ⊗ A) ⊗ ∂M, B) := by
    simp only [whiskerLeft, dom_f, C.tensor_assoc]
  have cod_whisker : (whiskerLeft U f).cod = (U ⊗ A', I) := by
    simp only [whiskerLeft, cod_f]
  apply ext
  · rw [dom_bendCod dom_whisker cod_whisker]
    simp only [whiskerLeft, dom_bend]
  · rw [cod_bendCod dom_whisker cod_whisker]
    simp only [whiskerLeft, cod_bend]
  · simp only [whiskerLeft, hom_bendCod, dom_bend, cod_bend, dom_f, cod_f]

/-- Bending the unit into the codomain does nothing. -/
theorem bendCod_unit (A B A' : C.Ob) (f : IntHom C) (dom_f : f.dom = (A, B))
    (cod_f : f.cod = (A', I)) : bendCod A I f = f := by
  have dom_f' : f.dom = (A ⊗ ∂I, B) := by rw [dom_f, C.delayOb_unit, C.tensor_unit]
  apply ext
  · rw [dom_bendCod dom_f' cod_f, dom_f]
  · rw [cod_bendCod dom_f' cod_f, cod_f]
  · rw [hom_bendCod]

/-- Bending the unit into the domain does nothing. -/
theorem bendDom_unit (A A' B' : C.Ob) (f : IntHom C) (dom_f : f.dom = (A, I))
    (cod_f : f.cod = (A', B')) : bendDom I A' f = f := by
  have cod_f' : f.cod = (I ⊗ A', B') := by rw [cod_f, C.unit_tensor]
  apply ext
  · rw [dom_bendDom dom_f cod_f', dom_f]
  · rw [cod_bendDom dom_f cod_f', cod_f]
  · rw [hom_bendDom]

/-- Whiskering on the right commutes with bending the domain. -/
theorem bendDom_whiskerRight (M A' A B' U : C.Ob) (p : IntHom C) (dom_p : p.dom = (A, I))
    (cod_p : p.cod = (M ⊗ A', B')) :
    whiskerRight (bendDom M A' p) U = bendDom M (A' ⊗ U) (whiskerRight p U) := by
  have dom_bend := dom_bendDom dom_p cod_p
  have cod_bend := cod_bendDom dom_p cod_p
  have dom_whisker : (whiskerRight p U).dom = (A ⊗ U, I) := by
    simp only [whiskerRight, dom_p]
  have cod_whisker : (whiskerRight p U).cod = (M ⊗ A' ⊗ U, B') := by
    simp only [whiskerRight, cod_p, C.tensor_assoc]
  apply ext
  · rw [dom_bendDom dom_whisker cod_whisker]
    simp only [whiskerRight, dom_bend]
  · rw [cod_bendDom dom_whisker cod_whisker]
    simp only [whiskerRight, cod_bend]
  · simp only [whiskerRight, hom_bendDom, dom_bend, cod_bend, dom_p, cod_p]

/-- Whiskering on the right passes the delayed input that is bent. -/
theorem bendCod_whiskerRight (A M A' U : C.Ob) (a : C.Hom) (dom_a : C.dom a = A ⊗ ∂M)
    (cod_a : C.cod a = A') : whiskerRight (bendCod A M (pos a)) U
      = bendCod (A ⊗ U) M (pos (A ◁ σ U (∂M) ≫ a ▷ U)) := by
  have dom_pos : (pos a).dom = (A ⊗ ∂M, I) := by simp only [pos, dom_a]
  have cod_pos : (pos a).cod = (A', I) := by simp only [pos, cod_a]
  have dom_bend := dom_bendCod dom_pos cod_pos
  have cod_bend := cod_bendCod dom_pos cod_pos
  have dom_pos' : (pos (A ◁ σ U (∂M) ≫ a ▷ U)).dom = ((A ⊗ U) ⊗ ∂M, I) := by
    simp only [pos]
    congr 1
    typing
  have cod_pos' : (pos (A ◁ σ U (∂M) ≫ a ▷ U)).cod = (A' ⊗ U, I) := by
    simp only [pos]
    congr 1
    typing
  apply ext
  · rw [dom_bendCod dom_pos' cod_pos']
    simp only [whiskerRight, dom_bend]
  · rw [cod_bendCod dom_pos' cod_pos']
    simp only [whiskerRight, cod_bend]
  · simp only [whiskerRight, hom_bendCod, dom_bend, cod_bend]
    rfl

/-- Whiskering on the left passes the output that is bent. -/
theorem whiskerLeft_bendDom (U A M Z : C.Ob) (b : C.Hom) (dom_b : C.dom b = A)
    (cod_b : C.cod b = M ⊗ Z) : whiskerLeft U (bendDom M Z (pos b))
      = bendDom M (U ⊗ Z) (pos (U ◁ b ≫ σ U M ▷ Z)) := by
  have dom_pos : (pos b).dom = (A, I) := by simp only [pos, dom_b]
  have cod_pos : (pos b).cod = (M ⊗ Z, I) := by simp only [pos, cod_b]
  have dom_bend := dom_bendDom dom_pos cod_pos
  have cod_bend := cod_bendDom dom_pos cod_pos
  have dom_pos' : (pos (U ◁ b ≫ σ U M ▷ Z)).dom = (U ⊗ A, I) := by
    simp only [pos]
    congr 1
    typing
  have cod_pos' : (pos (U ◁ b ≫ σ U M ▷ Z)).cod = (M ⊗ U ⊗ Z, I) := by
    simp only [pos]
    congr 1
    typing
  apply ext
  · rw [dom_bendDom dom_pos' cod_pos']
    simp only [whiskerLeft, dom_bend]
  · rw [cod_bendDom dom_pos' cod_pos']
    simp only [whiskerLeft, cod_bend]
  · simp only [whiskerLeft, hom_bendDom, dom_bend, cod_bend]
    rfl

/-- Composing through the negative object `M*` is the feedback over `M`. -/
theorem loop (X Y Z M : C.Ob) (a b : C.Hom) (dom_a : C.dom a = X ⊗ ∂M) (cod_a : C.cod a = Y)
    (dom_b : C.dom b = Y) (cod_b : C.cod b = M ⊗ Z) :
    (bendCod X M (pos a)).comp (bendDom M Z (pos b))
      = pos (C.feedback X Z M ((a ≫ b) ≫ σ M Z)) := by
  have dom_pos_a : (pos a).dom = (X ⊗ ∂M, I) := by simp only [pos, dom_a]
  have cod_pos_a : (pos a).cod = (Y, I) := by simp only [pos, cod_a]
  have dom_pos_b : (pos b).dom = (Y, I) := by simp only [pos, dom_b]
  have cod_pos_b : (pos b).cod = (M ⊗ Z, I) := by simp only [pos, cod_b]
  have dom_cod := dom_bendCod dom_pos_a cod_pos_a
  have cod_cod := cod_bendCod dom_pos_a cod_pos_a
  have dom_dom := dom_bendDom dom_pos_b cod_pos_b
  have cod_dom := cod_bendDom dom_pos_b cod_pos_b
  have composable : (bendCod X M (pos a)).cod = (bendDom M Z (pos b)).dom :=
    cod_cod.trans dom_dom.symm
  have dom_feedback := C.dom_feedback X Z M ((a ≫ b) ≫ σ M Z) (by typing) (by typing)
  have cod_feedback := C.cod_feedback X Z M ((a ≫ b) ≫ σ M Z) (by typing) (by typing)
  apply ext
  · rw [dom_comp composable, dom_cod]
    exact congrArg (fun W => (W, I)) dom_feedback.symm
  · rw [cod_comp composable, cod_dom]
    exact congrArg (fun W => (W, I)) cod_feedback.symm
  · rw [hom_comp composable]
    simp only [compHom, hom_bendCod, hom_bendDom, dom_cod, cod_cod, cod_dom]
    simp only [SymmetricFeedback.feedbackMid, pos, C.delayOb_unit, C.whiskerRight_unit,
      C.unit_whiskerLeft, C.swap_unit_left, C.whiskerLeft_id, C.tensor_unit, C.unit_tensor]
    rw [C.id_comp_of (by typing)]

/-- The loop of a morphism with the cup is its feedback, the memory swapped
to the right. -/
theorem loop_id (X Z M : C.Ob) (g : C.Hom) (dom_g : C.dom g = X ⊗ ∂M)
    (cod_g : C.cod g = M ⊗ Z) :
    (bendCod X M (pos g)).comp (bendDom M Z (pos (C.id (M ⊗ Z))))
      = pos (C.feedback X Z M (g ≫ σ M Z)) := by
  rw [loop X (M ⊗ Z) Z M g (C.id (M ⊗ Z)) dom_g cod_g (C.dom_id _) (C.cod_id _),
    C.comp_id_of cod_g]

/-- The loop of two morphisms is that of their composition with the cup. -/
theorem balance (X Y Z M : C.Ob) (a b : C.Hom) (dom_a : C.dom a = X ⊗ ∂M)
    (cod_a : C.cod a = Y) (dom_b : C.dom b = Y) (cod_b : C.cod b = M ⊗ Z) :
    (bendCod X M (pos a)).comp (bendDom M Z (pos b))
      = (bendCod X M (pos (a ≫ b))).comp (bendDom M Z (pos (C.id (M ⊗ Z)))) := by
  rw [loop X Y Z M a b dom_a cod_a dom_b cod_b, loop_id X Z M (a ≫ b) (by typing) (by typing)]

/-- A morphism slides around the loop, delayed on its way back in: the
sliding of the feedback. -/
theorem sliding (X Z M N : C.Ob) (a k : C.Hom) (dom_a : C.dom a = X ⊗ ∂M)
    (cod_a : C.cod a = N ⊗ Z) (dom_k : C.dom k = N) (cod_k : C.cod k = M) :
    (bendCod X M (pos (a ≫ k ▷ Z))).comp (bendDom M Z (pos (C.id (M ⊗ Z))))
      = (bendCod X N (pos (X ◁ C.delay k ≫ a))).comp
        (bendDom N Z (pos (C.id (N ⊗ Z)))) := by
  have natural := C.swap_natural k Z
  rw [dom_k, cod_k] at natural
  have key := C.sliding X Z M N (a ≫ σ N Z) k (by typing) (by typing) dom_k cod_k
  rw [loop_id X Z M _ (by typing) (by typing), loop_id X Z N _ (by typing) (by typing),
    C.assoc a (k ▷ Z) (σ M Z) (by typing) (by typing), natural,
    ← C.assoc a _ _ (by typing) (by typing), key, C.assoc _ a _ (by typing) (by typing)]

/-- The loop of a tensor is the loop of its second factor inside that of its
first: the joining of the feedback. -/
theorem joining (X Z M N : C.Ob) (g : C.Hom) (dom_g : C.dom g = X ⊗ ∂(M ⊗ N))
    (cod_g : C.cod g = (M ⊗ N) ⊗ Z) :
    (bendCod X (M ⊗ N) (pos g)).comp (bendDom (M ⊗ N) Z (pos (C.id ((M ⊗ N) ⊗ Z))))
      = (bendCod X M ((bendCod (X ⊗ ∂M) N (pos (g ≫ σ M N ▷ Z))).comp
          (bendDom N (M ⊗ Z) (pos (C.id (N ⊗ M ⊗ Z)))))).comp
        (bendDom M Z (pos (C.id (M ⊗ Z)))) := by
  have inner : C.feedback (X ⊗ ∂M) (M ⊗ Z) N ((g ≫ σ M N ▷ Z) ≫ σ N (M ⊗ Z)) ≫ σ M Z
      = C.feedback (X ⊗ ∂M) (Z ⊗ M) N (g ≫ σ (M ⊗ N) Z) := by
    have tight := C.tightening_right (X ⊗ ∂M) (M ⊗ Z) N
      ((g ≫ σ M N ▷ Z) ≫ σ N (M ⊗ Z)) (σ M Z) (by typing) (by typing) (by typing)
    rw [C.cod_swap] at tight
    rw [← tight]
    congr 1
    reassoc
    rw [C.swap_swap_tensor]
  rw [loop_id X Z (M ⊗ N) g dom_g cod_g,
    loop_id (X ⊗ ∂M) (M ⊗ Z) N _ (by typing) (by typing),
    loop_id X Z M _ (by typing) (by typing), inner,
    C.joining X Z M N _ (by typing) (by typing)]

/-- The delay preserves the loop, as it does the feedback. -/
theorem delay_loop (X Z M : C.Ob) (g c : C.Hom) (dom_g : C.dom g = X ⊗ ∂M)
    (cod_g : C.cod g = M ⊗ Z)
    (equal : (bendCod X M (pos g)).comp (bendDom M Z (pos (C.id (M ⊗ Z)))) = pos c) :
    (bendCod (∂X) (∂M) (pos (C.delay g))).comp
        (bendDom (∂M) (∂Z) (pos (C.id (∂M ⊗ ∂Z))))
      = pos (C.delay c) := by
  rw [loop_id X Z M g dom_g cod_g] at equal
  rw [← pos_injective equal, loop_id (∂X) (∂Z) (∂M) _ (by typing) (by typing),
    C.delay_feedback X Z M _ (by typing) (by typing), C.delay_comp _ _ (by typing),
    C.delay_swap]

/-- Whiskering on the left preserves composition, on the morphisms of the
feedback category: the object passes the memory on its way out. -/
theorem whiskerLeft_compHom (U A B A' B' A'' B'' : C.Ob) (s t : C.Hom)
    (dom_s : C.dom s = A ⊗ ∂B') (cod_s : C.cod s = B ⊗ A')
    (dom_t : C.dom t = A' ⊗ ∂B'') (cod_t : C.cod t = B' ⊗ A'') :
    U ◁ C.feedbackMid A (∂B'') B A'' B' (s ▷ ∂B'' ≫ B ◁ t) ≫ σ U B ▷ A''
      = C.feedbackMid (U ⊗ A) (∂B'') B (U ⊗ A'') B'
        ((U ◁ s ≫ σ U B ▷ A') ▷ ∂B'' ≫ B ◁ (U ◁ t ≫ σ U B' ▷ A'')) := by
  have exchange := C.exchange (σ U B) t
  rw [C.dom_swap, C.cod_swap, dom_t, cod_t] at exchange
  have natural := C.feedbackMid_comp_whiskerRight (U ⊗ A) (∂B'') (U ⊗ B) A'' B'
    (U ◁ (s ▷ ∂B'' ≫ B ◁ t)) (σ U B) (by typing) (by typing) (by typing)
  rw [C.cod_swap] at natural
  have shift := C.feedbackMid_shift_cod (U ⊗ A) (∂B'') B A'' B'
    (U ◁ (s ▷ ∂B'' ≫ B ◁ t) ≫ σ U B ▷ (B' ⊗ A'')) U (by typing) (by typing)
  rw [C.whiskerLeft_feedbackMid A (∂B'') B A'' B' _ U (by typing) (by typing), ← natural,
    shift]
  congr 1
  rw [C.whiskerLeft_comp U _ _ (by typing), C.comp_whiskerRight _ _ _ (by typing),
    C.whiskerLeft_comp B _ _ (by typing), ← C.tensor_whiskerLeft, ← C.tensor_whiskerLeft,
    ← C.whiskerRight_tensor, C.whisker_assoc]
  reassoc
  rw [← C.assoc ((U ⊗ B) ◁ t) _ _ (by typing) (by typing), ← exchange,
    C.assoc _ _ _ (by typing) (by typing)]

/-- Whiskering on the left preserves composition. -/
theorem whiskerLeft_comp (U : C.Ob) (s t : IntHom C) (composable : s.cod = t.dom) :
    whiskerLeft U (s.comp t) = (whiskerLeft U s).comp (whiskerLeft U t) := by
  have composable' : (whiskerLeft U s).cod = (whiskerLeft U t).dom := by
    simp only [whiskerLeft, composable]
  have dom_t := t.dom_hom
  have cod_t := t.cod_hom
  rw [← composable] at dom_t cod_t
  apply ext
  · rw [dom_comp composable']
    simp only [whiskerLeft, dom_comp composable]
  · rw [cod_comp composable']
    simp only [whiskerLeft, cod_comp composable]
  · rw [hom_comp composable']
    simp only [whiskerLeft, compHom, dom_comp composable, cod_comp composable,
      hom_comp composable, ← composable]
    exact whiskerLeft_compHom U _ _ _ _ _ _ s.hom t.hom s.dom_hom s.cod_hom dom_t cod_t

/-- Every morphism is a positive one, bent twice. -/
theorem bend_pos (t : IntHom C) :
    bendDom t.dom.2 t.cod.1 (bendCod t.dom.1 t.cod.2 (pos t.hom)) = t := by
  have dom_pos : (pos t.hom).dom = (t.dom.1 ⊗ ∂t.cod.2, I) := by simp only [pos, t.dom_hom]
  have cod_pos : (pos t.hom).cod = (t.dom.2 ⊗ t.cod.1, I) := by simp only [pos, t.cod_hom]
  have dom_bend := dom_bendCod dom_pos cod_pos
  have cod_bend := cod_bendCod dom_pos cod_pos
  apply ext
  · rw [dom_bendDom dom_bend cod_bend]
  · rw [cod_bendDom dom_bend cod_bend]
  · rw [hom_bendDom, hom_bendCod]
    rfl

/-- The Int of a symmetric feedback category is a compact semicategory over
it, its feedback forgotten, the pair `(A, B)` being the object `A ⊗ B*`. -/
noncomputable def abstractCompact (C : SymmetricFeedback.{u, v}) :
    AbstractCompact.{u, v, u, max u v} C.toSymmetricDelay :=
  { C.int with
    ob := fun A B => (A, B)
    pos := pos
    dom_pos := fun _ => rfl
    cod_pos := fun _ => rfl
    pos_comp := pos_comp
    whiskerLeft_comp := whiskerLeft_comp
    pos_injective := fun _ _ => pos_injective
    pos_full := fun t X Y dom_t cod_t =>
      let ⟨dom_hom, cod_hom, equal⟩ := full t X Y dom_t cod_t
      ⟨t.hom, dom_hom, cod_hom, equal.symm⟩
    whiskerLeft := whiskerLeft
    whiskerRight := whiskerRight
    dom_whiskerLeft := fun U t A B (dom_t : t.dom = (A, B)) =>
      (dom_whiskerLeft U t).trans (by rw [dom_t])
    cod_whiskerLeft := fun U t A B (cod_t : t.cod = (A, B)) =>
      (cod_whiskerLeft U t).trans (by rw [cod_t])
    dom_whiskerRight := fun t U A B (dom_t : t.dom = (A, B)) =>
      (dom_whiskerRight t U).trans (by rw [dom_t])
    cod_whiskerRight := fun t U A B (cod_t : t.cod = (A, B)) =>
      (cod_whiskerRight t U).trans (by rw [cod_t])
    bendCod := bendCod
    dom_bendCod := fun _ _ _ _ _ => dom_bendCod
    cod_bendCod := fun _ _ _ _ _ => cod_bendCod
    bendCod_injective := fun A M _ _ _ _ dom_s cod_s dom_t cod_t =>
      bendCod_injective A M (dom_s.trans dom_t.symm) (cod_s.trans cod_t.symm)
    bendCod_surjective := fun _ _ _ _ _ => bendCod_surjective
    bendDom := bendDom
    dom_bendDom := fun _ _ _ _ _ => dom_bendDom
    cod_bendDom := fun _ _ _ _ _ => cod_bendDom
    bendDom_injective := fun M A' _ _ _ _ dom_s cod_s dom_t cod_t =>
      bendDom_injective M A' (dom_s.trans dom_t.symm) (cod_s.trans cod_t.symm)
    bendDom_surjective := fun _ _ _ _ _ => bendDom_surjective
    bendCod_unit := bendCod_unit
    bendDom_unit := bendDom_unit
    bendDom_whiskerRight := bendDom_whiskerRight
    comp_bendCod := comp_bendCod
    bendDom_comp := bendDom_comp
    bendCod_bendDom := bendCod_bendDom
    whiskerLeft_bendCod := whiskerLeft_bendCod
    bendCod_whiskerRight := bendCod_whiskerRight
    whiskerLeft_bendDom := whiskerLeft_bendDom
    balance := balance
    sliding := sliding
    joining := joining
    delay_loop := delay_loop }

/-- The feedback of `C` is the loop of its Int. -/
theorem isLoop (C : SymmetricFeedback.{u, v}) : (abstractCompact C).IsLoop := loop

end IntHom

end DisCoLean.Feedback
