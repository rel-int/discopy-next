import DisCoLean.Monoidal.Diagram
import DisCoLean.Cat.Congruence
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Monoidal

/-!
# Diagrams up to interchange

A level compares its diagrams up to local steps on consecutive layers, see
`Cat.Congruence`. `monoidal` has one, the interchange law, as
`monoidal.InterchangeEquation`: a layer `l ⊗ m` is `l` then `m`, and `m` then
`l`. A level below adds its own steps and inherits the instance of this file:
the laws of `abc.MonoidalCategory` are proved once, from the interchange step
alone, for every level.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

/-- The interchange law, as steps on layers. -/
inductive Layer.Interchange : List (Layer S P) → List (Layer S P) → Prop
  | left (l m : Layer S P) : Interchange [l.tensor m] [l.whisker 1 m.dom, m.whisker l.cod 1]
  | right (l m : Layer S P) : Interchange [l.tensor m] [m.whisker l.dom 1, l.whisker 1 m.cod]

/-- An interchange whiskered is an interchange, of the left layer whiskered
on the left and the right one on the right. -/
theorem Layer.Interchange.whisker {ls ls' : List (Layer S P)} (h : Interchange ls ls')
    (X Y : Ty S) :
    Interchange (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | left l m =>
    have e := Interchange.left (l.whisker X 1) (m.whisker 1 Y)
    rw [← Layer.whisker_tensor] at e
    simpa [Layer.whisker_whisker, Layer.dom_whisker, Layer.cod_whisker, mul_assoc] using e
  | right l m =>
    have e := Interchange.right (l.whisker X 1) (m.whisker 1 Y)
    rw [← Layer.whisker_tensor] at e
    simpa [Layer.whisker_whisker, Layer.dom_whisker, Layer.cod_whisker, mul_assoc] using e

/-- The steps a level compares its diagrams up to, the interchange law among
them: the axioms its plumbing does not absorb. A step holds in any context,
below and above by `Cat.Arrow.Rel` and on both sides by `whisker`. -/
class Congruence (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq P] extends
    Cat.Congruence (Layer S P) where
  interchange {ls ls' : List (Layer S P)} : Layer.Interchange ls ls' → Step ls ls'
  /-- A step whiskered is a step. -/
  whisker {ls ls' : List (Layer S P)} (X Y : Ty S) : Step ls ls' →
    Step (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y))

/-- The steps of a level whose plumbing absorbs none of its axioms: the
interchange law, and each axiom evaluated and whiskered. -/
inductive Layer.Step [Free.Axioms S] : List (Layer S P) → List (Layer S P) → Prop
  | interchange {ls ls' : List (Layer S P)} : Interchange ls ls' → Step ls ls'
  | ax {A B : Ty S} {t u : Free.Hom S A B} (X Y : Ty S) : Free.Axioms.Ax t u →
      Step (t.val.toDiagram.inside.map (Layer.whisker X · Y))
        (u.val.toDiagram.inside.map (Layer.whisker X · Y))

theorem Layer.Step.whisker [Free.Axioms S] {ls ls' : List (Layer S P)} (h : Step ls ls')
    (X Y : Ty S) : Step (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | interchange h => exact .interchange (h.whisker X Y)
  | ax X' Y' h =>
    have e : ∀ ms : List (Layer S P), (ms.map (Layer.whisker X' · Y')).map (Layer.whisker X · Y) =
        ms.map (Layer.whisker (X * X') · (Y' * Y)) := fun ms => by
      simp [List.map_map, Function.comp_def, Layer.whisker_whisker]
    rw [e, e]
    exact .ax _ _ h

/-- A level compares its diagrams up to interchange and its axioms: up to
interchange alone for `monoidal`, which has none. -/
@[reducible] def Congruence.ofAxioms (S : Signature) (P : Type) [Monoid P] [Plumbing S P]
    [DecidableEq P] [Free.Axioms S] : Congruence S P where
  Step := Layer.Step
  interchange := .interchange
  whisker X Y h := h.whisker X Y

instance [DecidableEq S.Ob] [Free.Axioms S] : Congruence S (Ty S) := .ofAxioms S (Ty S)

namespace Diagram

  variable [Congruence S P]

  /-! ### Bifunctoriality

  Two diagrams side by side go in either order: by the interchange law for
  two layers, then by induction on the typing of each diagram. -/

  /-- The tensor of two layers is the left one then the right one. -/
  theorem rel_tensor_left {l m : Layer S P} {A B C D : Ty S} (hl : ExtrinsicQuiver.Typing l A B)
      (hm : ExtrinsicQuiver.Typing m C D) :
      Cat.Arrow.Rel (⟨[l.tensor m], A * C, B * D⟩ : Diagram S P)
        ⟨[l.whisker 1 C, m.whisker B 1], A * C, B * D⟩ := by
    have ht : Cat.Arrow.Typing (⟨[l.tensor m], A * C, B * D⟩ : Diagram S P) (A * C) (B * D) :=
      .cons (Layer.typing_tensor hl hm) (.id _)
    have h : Cat.Arrow.Typing (⟨[l.whisker 1 C, m.whisker B 1], A * C, B * D⟩ : Diagram S P)
        (A * C) (B * D) :=
      .cons (Layer.typing_whisker_right hl C) (.cons (Layer.typing_whisker_left B hm) (.id _))
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hl.2
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hm.2
    exact .step (pre := []) (post := []) (Congruence.interchange (.left l m)) ht h

  /-- The tensor of two layers is the right one then the left one. -/
  theorem rel_tensor_right {l m : Layer S P} {A B C D : Ty S} (hl : ExtrinsicQuiver.Typing l A B)
      (hm : ExtrinsicQuiver.Typing m C D) :
      Cat.Arrow.Rel (⟨[l.tensor m], A * C, B * D⟩ : Diagram S P)
        ⟨[m.whisker A 1, l.whisker 1 D], A * C, B * D⟩ := by
    have ht : Cat.Arrow.Typing (⟨[l.tensor m], A * C, B * D⟩ : Diagram S P) (A * C) (B * D) :=
      .cons (Layer.typing_tensor hl hm) (.id _)
    have h : Cat.Arrow.Typing (⟨[m.whisker A 1, l.whisker 1 D], A * C, B * D⟩ : Diagram S P)
        (A * C) (B * D) :=
      .cons (Layer.typing_whisker_left A hm) (.cons (Layer.typing_whisker_right hl D) (.id _))
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hl.2
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hm.2
    exact .step (pre := []) (post := []) (Congruence.interchange (.right l m)) ht h

  /-- Two layers side by side go in either order: the interchange law, twice. -/
  theorem rel_interchange {l m : Layer S P} {A B C D : Ty S} (hl : ExtrinsicQuiver.Typing l A B)
      (hm : ExtrinsicQuiver.Typing m C D) :
      Cat.Arrow.Rel (⟨[l.whisker 1 C, m.whisker B 1], A * C, B * D⟩ : Diagram S P)
        ⟨[m.whisker A 1, l.whisker 1 D], A * C, B * D⟩ :=
    (rel_tensor_left hl hm).symm.trans (rel_tensor_right hl hm)

  /-- A layer goes past a diagram beside it, by induction on the typing of
  the diagram. -/
  theorem rel_exchange_layer {l : Layer S P} {ms : List (Layer S P)} {A B C D : Ty S}
      (hl : ExtrinsicQuiver.Typing l A B) (hm : Cat.Arrow.Typing ⟨ms, C, D⟩ C D) :
      Cat.Arrow.Rel (⟨l.whisker 1 C :: ms.map (Layer.whisker B · 1), A * C, B * D⟩ : Diagram S P)
        ⟨ms.map (Layer.whisker A · 1) ++ [l.whisker 1 D], A * C, B * D⟩ := by
    induction ms generalizing C with
    | nil => cases hm; exact .refl _
    | cons m ms ih =>
      cases hm with
      | @cons _ _ _ N _ hm hms =>
        have h1 := Cat.Arrow.Rel.context (.id (A * C))
          (.cons (Layer.typing_whisker_right hl C) (.cons (Layer.typing_whisker_left B hm) (.id _)))
          (typing_whisker_left B hms) (rel_interchange hl hm)
        have h2 := Cat.Arrow.Rel.context
          (.cons (Layer.typing_whisker_left A hm) (.id (A * N)))
          (.cons (Layer.typing_whisker_right hl N) (typing_whisker_left B hms))
          (.id (B * D)) (ih hms)
        simp only [List.nil_append, List.append_nil, List.cons_append, List.map_cons] at h1 h2 ⊢
        exact h1.trans h2

  /-- A diagram goes past a diagram beside it, by induction on its typing. -/
  theorem rel_exchange {ls ms : List (Layer S P)} {A B C D : Ty S}
      (hl : Cat.Arrow.Typing ⟨ls, A, B⟩ A B) (hm : Cat.Arrow.Typing ⟨ms, C, D⟩ C D) :
      Cat.Arrow.Rel
        (⟨ls.map (Layer.whisker 1 · C) ++ ms.map (Layer.whisker B · 1), A * C, B * D⟩ : Diagram S P)
        ⟨ms.map (Layer.whisker A · 1) ++ ls.map (Layer.whisker 1 · D), A * C, B * D⟩ := by
    induction ls generalizing A with
    | nil =>
      cases hl
      simp only [List.map_nil, List.nil_append, List.append_nil]
      exact .refl _
    | cons l ls ih =>
      cases hl with
      | @cons _ _ _ M _ hl hls =>
        have h1 := Cat.Arrow.Rel.context
          (.cons (Layer.typing_whisker_right hl C) (.id (M * C)))
          ((typing_whisker_right hls C).append (typing_whisker_left B hm))
          (.id (B * D)) (ih hls)
        have h2 := Cat.Arrow.Rel.context (.id (A * C))
          (.cons (Layer.typing_whisker_right hl C) (typing_whisker_left M hm))
          (typing_whisker_right hls D) (rel_exchange_layer hl hm)
        simp only [List.nil_append, List.append_nil, List.cons_append, List.map_cons,
          List.append_assoc] at h1 h2 ⊢
        exact h1.trans h2

  /-- The interchange law, on the layers of four diagrams. -/
  theorem rel_tensor_comp {fs gs hs ks : List (Layer S P)} {A B C A' B' C' : Ty S}
      (hf : Cat.Arrow.Typing ⟨fs, A, B⟩ A B) (hg : Cat.Arrow.Typing ⟨gs, B, C⟩ B C)
      (hh : Cat.Arrow.Typing ⟨hs, A', B'⟩ A' B') (hk : Cat.Arrow.Typing ⟨ks, B', C'⟩ B' C') :
      Cat.Arrow.Rel
        (⟨(fs ++ gs).map (Layer.whisker 1 · A') ++ (hs ++ ks).map (Layer.whisker C · 1),
          A * A', C * C'⟩ : Diagram S P)
        ⟨(fs.map (Layer.whisker 1 · A') ++ hs.map (Layer.whisker B · 1)) ++
          (gs.map (Layer.whisker 1 · B') ++ ks.map (Layer.whisker C · 1)), A * A', C * C'⟩ := by
    have h := Cat.Arrow.Rel.context (typing_whisker_right hf A')
      ((typing_whisker_right hg A').append (typing_whisker_left C hh))
      (typing_whisker_left C hk) (rel_exchange hg hh)
    simpa only [List.map_append, List.append_assoc] using h

  /-- The tensor is a congruence: a step whiskered is a step, by induction on
  the relation. -/
  theorem rel_tensor {f f' g g' : Diagram S P} {A B C D : Ty S} (hf : Cat.Arrow.Typing f A B)
      (hf' : Cat.Arrow.Typing f' A B) (hg : Cat.Arrow.Typing g C D)
      (hg' : Cat.Arrow.Typing g' C D) (h : Cat.Arrow.Rel f f') (h' : Cat.Arrow.Rel g g') :
      Cat.Arrow.Rel (tensor f g) (tensor f' g') := by
    have e := Cat.Arrow.Rel.map (· * C) (Layer.whisker 1 · C)
      (fun hl => Layer.typing_whisker_right hl C) (fun s => Congruence.whisker 1 C s) h
    have e' := Cat.Arrow.Rel.map (B * ·) (Layer.whisker B · 1)
      (fun hl => Layer.typing_whisker_left B hl) (fun s => Congruence.whisker B 1 s) h'
    rw [hf.dom_eq, hf.cod_eq, hf'.dom_eq, hf'.cod_eq] at e
    rw [hg.dom_eq, hg.cod_eq, hg'.dom_eq, hg'.cod_eq] at e'
    rw [tensor_eq hf hg, tensor_eq hf' hg']
    exact (Cat.Arrow.Rel.comp_right (f := ⟨_, typing_whisker_right hf.self C⟩)
        (f' := ⟨_, typing_whisker_right hf'.self C⟩) e ⟨_, typing_whisker_left B hg.self⟩).trans
      (Cat.Arrow.Rel.comp_left ⟨_, typing_whisker_right hf'.self C⟩
        (g := ⟨_, typing_whisker_left B hg.self⟩) (g' := ⟨_, typing_whisker_left B hg'.self⟩) e')

  omit [Congruence S P] in
  /-- The tensor is associative on the nose, as whiskering twice is
  whiskering by the tensors. -/
  theorem tensor_assoc {f g h : Diagram S P} {A B C D E F : Ty S} (hf : Cat.Arrow.Typing f A B)
      (hg : Cat.Arrow.Typing g C D) (hh : Cat.Arrow.Typing h E F) :
      tensor (tensor f g) h = tensor f (tensor g h) := by
    rw [tensor_eq (Typing.tensor hf hg) hh, tensor_eq hf (Typing.tensor hg hh), tensor_eq hf hg,
      tensor_eq hg hh]
    simp [List.map_map, Function.comp_def, Layer.whisker_whisker, mul_assoc]

  /-- The laws of `abc.MonoidalCategory` up to the steps of the level. Those of
  `abc.Category` are `Cat.Arrow.category`; `tensor_comp` is the interchange
  law, and the others hold on the nose. -/
  instance category : ExtrinsicMonoidalCategory (Ty S) (Diagram S P) where
    toExtrinsicCategory := Cat.Arrow.category
    tensor f g := ⟨tensor f.val g.val, Typing.tensor f.property g.property⟩
    tensor_congr {_ _ _ _ f f' g g'} hf hg :=
      rel_tensor f.property f'.property g.property g'.property hf hg
    tensor_id A B := Cat.Arrow.Rel.of_eq <| by
      show (⟨[] ++ [], 1 * A * B, A * B * 1⟩ : Diagram S P) = ⟨[], A * B, A * B⟩
      rw [List.append_nil, one_mul, mul_one]
    tensor_comp f g h k := by
      obtain ⟨⟨fs, _, _⟩, hf⟩ := f
      obtain rfl := hf.dom_eq
      obtain rfl := hf.cod_eq
      obtain ⟨⟨gs, _, _⟩, hg⟩ := g
      obtain rfl := hg.dom_eq
      obtain rfl := hg.cod_eq
      obtain ⟨⟨hs, _, _⟩, hh⟩ := h
      obtain rfl := hh.dom_eq
      obtain rfl := hh.cod_eq
      obtain ⟨⟨ks, _, _⟩, hk⟩ := k
      obtain rfl := hk.dom_eq
      obtain rfl := hk.cod_eq
      show Cat.Arrow.Rel (tensor ⟨fs ++ gs, _, _⟩ ⟨hs ++ ks, _, _⟩)
        ⟨(tensor ⟨fs, _, _⟩ ⟨hs, _, _⟩).inside ++ (tensor ⟨gs, _, _⟩ ⟨ks, _, _⟩).inside,
          (tensor ⟨fs, _, _⟩ ⟨hs, _, _⟩).dom, (tensor ⟨gs, _, _⟩ ⟨ks, _, _⟩).cod⟩
      rw [tensor_eq (hf.append hg) (hh.append hk), tensor_eq hf hh, tensor_eq hg hk]
      exact rel_tensor_comp hf hg hh hk
    tensor_assoc f g h := Cat.Arrow.Rel.of_eq (tensor_assoc f.property g.property h.property)
    one_tensor f := Cat.Arrow.Rel.of_eq <| by
      obtain ⟨f, hf⟩ := f
      show Cat.Arrow.mk ([] ++ (whisker 1 f 1).inside) (1 * 1 * f.dom) (whisker 1 f 1).cod = f
      rw [whisker_one_one hf, List.nil_append, one_mul, one_mul]
    tensor_one f := Cat.Arrow.Rel.of_eq <| by
      obtain ⟨f, hf⟩ := f
      show Cat.Arrow.mk ((whisker 1 f 1).inside ++ []) (whisker 1 f 1).dom (f.cod * 1 * 1) = f
      rw [whisker_one_one hf, List.append_nil, mul_one, mul_one]

end Diagram

end DisCoLean.Monoidal
