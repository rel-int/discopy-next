import DisCoLean.Feedback.Functor
import DisCoLean.Feedback.Pairs

/-!
# The Int is the free compact semicategory

A symmetric feedback functor `F` from `C` to `P` sends the Int of `C` to that
of `P`, `IntHom.map`, a semifunctor since `F` preserves a feedback over the
middle. Composed with the inclusion of the Int of `P` in a compact
semicategory `D` whose loop is the feedback of `P`, it is the lift of `F`,
`AbstractCompact.lift`: a semifunctor from the Int of `C` to `D`,
`lift_comp`, which is `F` on the positive morphisms, `lift_pos`, preserves the
bends, `lift_bendCod` and `lift_bendDom`, and is the only map that does,
`lift_unique`.

Every compact semicategory is one whose loop is the feedback of a feedback
category, the one it makes, `AbstractCompact.isLoop_over`. With
`IntHom.full` and `IntHom.pos_injective`, this is the theorem of Joyal,
Street and Verity for a feedback in place of a trace: a symmetric feedback
category is a full subcategory of the free compact semicategory it generates.
-/

namespace DisCoLean.Feedback

universe u v u' v' u'' v''

open DisCoLean.Cat DisCoLean.Monoidal

namespace SymmetricFeedback

/-- A symmetric feedback functor: a feedback functor that preserves the
symmetry. -/
structure Functor (C : SymmetricFeedback.{u, v}) (P : SymmetricFeedback.{u', v'}) extends
    toFeedbackFunctor : StrictFeedback.Functor C.toStrictFeedback P.toStrictFeedback where
  map_swap : ∀ X Y, map (C.swap X Y) = P.swap (ob X) (ob Y)

variable {C : SymmetricFeedback.{u, v}} {P : SymmetricFeedback.{u', v'}} (F : Functor C P)

local infixr:80 " ≫ " => C.comp
local infixr:90 " ⊗ " => C.tensor
local infixr:81 " ◁ " => C.whiskerLeft
local infixl:81 " ▷ " => C.whiskerRight
local prefix:max "∂" => C.delayOb
local notation "σ" => C.swap

/-- A symmetric feedback functor preserves the feedback over the middle. -/
theorem Functor.map_feedbackMid (X X' Y Y' M : C.Ob) (f : C.Hom)
    (dom_f : C.dom f = X ⊗ ∂M ⊗ X') (cod_f : C.cod f = Y ⊗ M ⊗ Y') :
    F.map (C.feedbackMid X X' Y Y' M f)
      = P.feedbackMid (F.ob X) (F.ob X') (F.ob Y) (F.ob Y') (F.ob M) (F.map f) := by
  unfold feedbackMid
  rw [F.map_feedback _ _ _ _ (by typing) (by typing), F.map_comp _ _ (by typing),
    F.map_comp _ _ (by typing), F.map_whiskerLeft, F.map_whiskerLeft, F.map_swap,
    F.map_swap, F.ob_tensor, F.ob_tensor, F.ob_delayOb]

end SymmetricFeedback

namespace IntHom

variable {C : SymmetricFeedback.{u, v}} {P : SymmetricFeedback.{u', v'}}
  (F : SymmetricFeedback.Functor C P)

local infixr:90 " ⊗ " => C.tensor
local prefix:max "∂" => C.delayOb
local notation "I" => C.unit

/-- The Int of a symmetric feedback functor: the functor on both objects of
a pair, and on the morphism between them. -/
def map (t : IntHom C) : IntHom P where
  dom := (F.ob t.dom.1, F.ob t.dom.2)
  cod := (F.ob t.cod.1, F.ob t.cod.2)
  hom := F.map t.hom
  dom_hom := by rw [F.dom_map, t.dom_hom, F.ob_tensor, F.ob_delayOb]
  cod_hom := by rw [F.cod_map, t.cod_hom, F.ob_tensor]

/-- The Int of a functor is a semifunctor. -/
theorem map_comp (s t : IntHom C) (composable : s.cod = t.dom) :
    map F (s.comp t) = (map F s).comp (map F t) := by
  have composable' : (map F s).cod = (map F t).dom := by simp only [map, composable]
  have dom_s := s.dom_hom
  have cod_s := s.cod_hom
  have dom_t := t.dom_hom
  have cod_t := t.cod_hom
  rw [← composable] at dom_t cod_t
  apply ext
  · rw [dom_comp composable']
    simp only [map, dom_comp composable]
  · rw [cod_comp composable']
    simp only [map, cod_comp composable]
  · rw [hom_comp composable']
    simp only [map, hom_comp composable, compHom]
    rw [F.map_feedbackMid _ _ _ _ _ _ (by typing) (by typing), F.map_comp _ _ (by typing),
      F.map_whiskerRight, F.map_whiskerLeft, F.ob_delayOb]

theorem map_pos (a : C.Hom) : map F (pos a) = pos (F.map a) := by
  apply ext
  · simp only [map, pos, F.dom_map, F.ob_unit]
  · simp only [map, pos, F.cod_map, F.ob_unit]
  · rfl

theorem map_bendCod (A M B A' : C.Ob) (f : IntHom C) (dom_f : f.dom = (A ⊗ ∂M, B))
    (cod_f : f.cod = (A', I)) :
    map F (bendCod A M f) = bendCod (F.ob A) (F.ob M) (map F f) := by
  have dom_map : (map F f).dom = (P.tensor (F.ob A) (P.delayOb (F.ob M)), F.ob B) := by
    simp only [map, dom_f, F.ob_tensor, F.ob_delayOb]
  have cod_map : (map F f).cod = (F.ob A', P.unit) := by
    simp only [map, cod_f, F.ob_unit]
  apply ext
  · rw [dom_bendCod dom_map cod_map]
    simp only [map, dom_bendCod dom_f cod_f]
  · rw [cod_bendCod dom_map cod_map]
    simp only [map, cod_bendCod dom_f cod_f]
  · rw [hom_bendCod]
    simp only [map, hom_bendCod]

theorem map_bendDom (M A' A B' : C.Ob) (f : IntHom C) (dom_f : f.dom = (A, I))
    (cod_f : f.cod = (M ⊗ A', B')) :
    map F (bendDom M A' f) = bendDom (F.ob M) (F.ob A') (map F f) := by
  have dom_map : (map F f).dom = (F.ob A, P.unit) := by
    simp only [map, dom_f, F.ob_unit]
  have cod_map : (map F f).cod = (P.tensor (F.ob M) (F.ob A'), F.ob B') := by
    simp only [map, cod_f, F.ob_tensor]
  apply ext
  · rw [dom_bendDom dom_map cod_map]
    simp only [map, dom_bendDom dom_f cod_f]
  · rw [cod_bendDom dom_map cod_map]
    simp only [map, cod_bendDom dom_f cod_f]
  · rw [hom_bendDom]
    simp only [map, hom_bendDom]

end IntHom

namespace AbstractCompact

variable {C : SymmetricFeedback.{u, v}} {P : SymmetricFeedback.{u', v'}}
  (D : AbstractCompact.{u', v', u'', v''} P.toSymmetricDelay)
  (F : SymmetricFeedback.Functor C P)

local infixr:90 " ⊗ " => C.tensor
local prefix:max "∂" => C.delayOb
local notation "I" => C.unit

/-- The lift of a symmetric feedback functor from `C` to the positive
morphisms of `D`, to the Int of `C`. -/
def lift (t : IntHom C) : D.Hom := D.ofInt (IntHom.map F t)

theorem dom_lift (t : IntHom C) :
    D.dom (D.lift F t) = D.ob (F.ob t.dom.1) (F.ob t.dom.2) := D.dom_ofInt _

theorem cod_lift (t : IntHom C) :
    D.cod (D.lift F t) = D.ob (F.ob t.cod.1) (F.ob t.cod.2) := D.cod_ofInt _

/-- The lift is a semifunctor. -/
theorem lift_comp (loop : D.IsLoop) (s t : IntHom C) (composable : s.cod = t.dom) :
    D.lift F (s.comp t) = D.comp (D.lift F s) (D.lift F t) := by
  rw [lift, IntHom.map_comp F s t composable]
  exact D.ofInt_comp loop _ _ (by simp only [IntHom.map, composable])

/-- The lift is the functor on the positive morphisms. -/
theorem lift_pos (a : C.Hom) : D.lift F (IntHom.pos a) = D.pos (F.map a) := by
  rw [lift, IntHom.map_pos, D.ofInt_pos]

/-- The lift preserves the bend of the codomain. -/
theorem lift_bendCod (A M B A' : C.Ob) (f : IntHom C) (dom_f : f.dom = (A ⊗ ∂M, B))
    (cod_f : f.cod = (A', I)) :
    D.lift F (IntHom.bendCod A M f) = D.bendCod (F.ob A) (F.ob M) (D.lift F f) := by
  rw [lift, IntHom.map_bendCod F A M B A' f dom_f cod_f]
  exact D.ofInt_bendCod _ _ (F.ob B) (F.ob A') _
    (by simp only [IntHom.map, dom_f, F.ob_tensor, F.ob_delayOb])
    (by simp only [IntHom.map, cod_f, F.ob_unit])

/-- The lift preserves the bend of the domain. -/
theorem lift_bendDom (M A' A B' : C.Ob) (f : IntHom C) (dom_f : f.dom = (A, I))
    (cod_f : f.cod = (M ⊗ A', B')) :
    D.lift F (IntHom.bendDom M A' f) = D.bendDom (F.ob M) (F.ob A') (D.lift F f) := by
  rw [lift, IntHom.map_bendDom F M A' A B' f dom_f cod_f]
  exact D.ofInt_bendDom _ _ (F.ob A) (F.ob B') _
    (by simp only [IntHom.map, dom_f, F.ob_unit])
    (by simp only [IntHom.map, cod_f, F.ob_tensor])

/-- Free: a map from the Int of `C` to `D` that is the functor on the
positive morphisms and preserves the two bends is its lift. -/
theorem lift_unique (G : IntHom C → D.Hom) (pos : ∀ a, G (IntHom.pos a) = D.pos (F.map a))
    (bendCod : ∀ A M B A' f, f.dom = (A ⊗ ∂M, B) → f.cod = (A', I) →
      G (IntHom.bendCod A M f) = D.bendCod (F.ob A) (F.ob M) (G f))
    (bendDom : ∀ M A' A B' f, f.dom = (A, I) → f.cod = (M ⊗ A', B') →
      G (IntHom.bendDom M A' f) = D.bendDom (F.ob M) (F.ob A') (G f))
    (t : IntHom C) : G t = D.lift F t := by
  have dom_pos : (IntHom.pos t.hom).dom = (t.dom.1 ⊗ ∂t.cod.2, I) := by
    simp only [IntHom.pos, t.dom_hom]
  have cod_pos : (IntHom.pos t.hom).cod = (t.dom.2 ⊗ t.cod.1, I) := by
    simp only [IntHom.pos, t.cod_hom]
  have key := congrArg G (IntHom.bend_pos t)
  rw [bendDom t.dom.2 t.cod.1 t.dom.1 t.cod.2 _ (IntHom.dom_bendCod dom_pos cod_pos)
    (IntHom.cod_bendCod dom_pos cod_pos),
    bendCod t.dom.1 t.cod.2 I (t.dom.2 ⊗ t.cod.1) _ dom_pos cod_pos, pos] at key
  exact key.symm

end AbstractCompact

end DisCoLean.Feedback
