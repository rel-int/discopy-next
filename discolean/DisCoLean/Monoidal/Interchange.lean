import DisCoLean.Monoidal.Congruence
import DisCoLean.Monoidal.Doctrine

/-!
# Python's steps: `monoidal.Interchange` and `Layer.merge`

The steps Lean compares diagrams up to, `Layer.Interchange`, split a layer
into its left part then its right part, or, at a level with the interchange
law, its right part then its left. Python's step class, `monoidal.Interchange(top, bottom, left)`, swaps
two consecutive layers instead, and two layers become one by
`Layer.merge`, as `Diagram.foliation` does. Both generate the same relation
of diagrams, `Cat.Arrow.Rel`, with the axioms of the level: a swap is a merge
undone then a split, and a split is a merge undone.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

namespace Layer

  /-- `normalise` keeps no box that the word does not have. -/
  theorem boxes_ne_nil_of_normalise {cs : List (Component S P)}
      (h : boxes ⟨normalise cs⟩ ≠ []) : boxes ⟨cs⟩ ≠ [] := by
    intro hc
    apply h
    rw [normalise_eq_of_boxes_eq_nil hc, Component.ty]
    by_cases h1 : Plumbing.id (S := S) (P := P) (dom ⟨cs⟩) = 1
    · simp [normalise, h1, boxes]
    · simp [normalise, h1, boxes, Layer.push, Component.isBox, Plumbing.dom_id]

  /-- A layer has a box when its whiskering does. -/
  theorem boxes_ne_nil_of_whisker {l : Layer S P} {X Y : Ty S}
      (h : (l.whisker X Y).boxes ≠ []) : l.boxes ≠ [] := by
    obtain ⟨c, hc, hb⟩ := boxes_ne_nil_iff.1 (boxes_ne_nil_of_normalise h)
    refine boxes_ne_nil_iff.2 ⟨c, ?_, hb⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | hc | rfl
    · exact absurd hb (by simp [Component.isBox, Component.ty, Plumbing.dom_id])
    · exact hc
    · exact absurd hb (by simp [Component.isBox, Component.ty, Plumbing.dom_id])

  /-- A layer with a box, whiskered, is a layer. -/
  theorem typing_whisker_of_boxes {l : Layer S P} (hl : l.boxes ≠ []) (X Y : Ty S) :
      ExtrinsicQuiver.Typing (l.whisker X Y) (X * l.dom * Y) (X * l.cod * Y) :=
    ⟨valid_whisker X l Y (boxes_whisker_ne_nil hl X Y),
      typing_iff.2 ⟨dom_whisker X l Y, cod_whisker X l Y⟩⟩

  /-- Two layers with a box, side by side, are a layer. -/
  theorem typing_tensor_of_boxes {l : Layer S P} (hl : l.boxes ≠ []) (m : Layer S P) :
      ExtrinsicQuiver.Typing (l.tensor m) (l.dom * m.dom) (l.cod * m.cod) :=
    ⟨⟨normalise_normalise _, boxes_tensor_ne_nil hl m⟩,
      typing_iff.2 ⟨dom_tensor l m, cod_tensor l m⟩⟩

  /-- A typed list of two layers whiskered has a box in each. -/
  theorem boxes_of_pair {l m : Layer S P} {X Y X' Y' : Ty S} {A B : Ty S}
      (h : Cat.Arrow.Typing (⟨[l.whisker X Y, m.whisker X' Y'], A, B⟩ : Cat.Arrow (Layer S P)) A B) :
      l.boxes ≠ [] ∧ m.boxes ≠ [] := by
    cases h with
    | cons hl h =>
      cases h with
      | cons hm _ => exact ⟨boxes_ne_nil_of_whisker hl.1.2, boxes_ne_nil_of_whisker hm.1.2⟩

  /-- Two layers whiskered, typed in context, have a box each. -/
  theorem boxes_of_context {l m : Layer S P} {X Y X' Y' A B : Ty S}
      {pre post : List (Layer S P)}
      (h : Cat.Arrow.Typing (⟨pre ++ [l.whisker X Y, m.whisker X' Y'] ++ post, A, B⟩ :
        Cat.Arrow (Layer S P)) A B) : l.boxes ≠ [] ∧ m.boxes ≠ [] := by
    obtain ⟨_, h, _⟩ := Cat.Arrow.Typing.split h
    obtain ⟨_, _, h⟩ := Cat.Arrow.Typing.split h
    exact boxes_of_pair h

end Layer

/-- `monoidal.Interchange(top, bottom, left)`: the box `top` with the box
`bottom` under it, moved above it, on the side `left` says. Python's boxes are
layers with a box here, whiskered, so that the wires beside both are part of
them. -/
inductive Interchange : List (Layer S P) → List (Layer S P) → Type
  /-- `Interchange(top, bottom, left=True)`: `top` on the left. -/
  | left (top bottom : Layer S P) : top.boxes ≠ [] → bottom.boxes ≠ [] →
      Interchange [top.whisker 1 bottom.dom, bottom.whisker top.cod 1]
        [bottom.whisker top.dom 1, top.whisker 1 bottom.cod]
  /-- `Interchange(top, bottom)`: `top` on the right. -/
  | right (top bottom : Layer S P) : top.boxes ≠ [] → bottom.boxes ≠ [] →
      Interchange [top.whisker bottom.dom 1, bottom.whisker 1 top.cod]
        [bottom.whisker 1 top.dom, top.whisker bottom.cod 1]

/-- `Layer.merge`: a layer then a layer on its right, as one layer, the step
of `Diagram.foliation`. -/
inductive Merge : List (Layer S P) → List (Layer S P) → Type
  | mk (l m : Layer S P) : l.boxes ≠ [] → m.boxes ≠ [] →
      Merge [l.whisker 1 m.dom, m.whisker l.cod 1] [l.tensor m]

/-- The steps of Python on the diagrams of a level: `Layer.merge`,
`Interchange` at a level with the interchange law, and each axiom of the
level evaluated and whiskered. -/
inductive Layer.PythonStep [Free.Axioms S] : List (Layer S P) → List (Layer S P) → Type
  | interchange {ls ls' : List (Layer S P)} : Free.Axioms.Interchange S →
      Monoidal.Interchange ls ls' → PythonStep ls ls'
  | merge {ls ls' : List (Layer S P)} : Monoidal.Merge ls ls' → PythonStep ls ls'
  | ax {A B : Ty S} {t u : Free.Hom S A B} (X Y : Ty S) : Free.Axioms.Ax t u →
      PythonStep (t.val.toDiagram.inside.map (Layer.whisker X · Y))
        (u.val.toDiagram.inside.map (Layer.whisker X · Y))

namespace Interchange

  open Cat.Arrow (InContext Rel)

  /-- The layer and the two halves of a merge, typed alike. -/
  theorem typing_halves {l m : Layer S P} (hl : l.boxes ≠ []) (hm : m.boxes ≠ []) :
      Cat.Arrow.Typing (⟨[l.whisker 1 m.dom, m.whisker l.cod 1], l.dom * m.dom,
        l.cod * m.cod⟩ : Cat.Arrow (Layer S P)) (l.dom * m.dom) (l.cod * m.cod) ∧
      Cat.Arrow.Typing (⟨[l.tensor m], l.dom * m.dom, l.cod * m.cod⟩ : Cat.Arrow (Layer S P))
        (l.dom * m.dom) (l.cod * m.cod) := by
    have a := Layer.typing_whisker_of_boxes hl 1 m.dom
    have b := Layer.typing_whisker_of_boxes hm l.cod 1
    simp only [one_mul, mul_one] at a b
    exact ⟨.cons a (.cons b (.id _)), .cons (Layer.typing_tensor_of_boxes hl m) (.id _)⟩

  /-- The other two halves of a layer: the right part first. -/
  theorem typing_halves_right {l m : Layer S P} (hl : l.boxes ≠ []) (hm : m.boxes ≠ []) :
      Cat.Arrow.Typing (⟨[m.whisker l.dom 1, l.whisker 1 m.cod], l.dom * m.dom,
        l.cod * m.cod⟩ : Cat.Arrow (Layer S P)) (l.dom * m.dom) (l.cod * m.cod) := by
    have a := Layer.typing_whisker_of_boxes hm l.dom 1
    have b := Layer.typing_whisker_of_boxes hl 1 m.cod
    simp only [one_mul, mul_one] at a b
    exact .cons a (.cons b (.id _))

  /-- A list of layers inside a typed diagram, replaced by another of the same
  type, leaves it typed. -/
  theorem replace {pre ls ls' post : List (Layer S P)} {X Y U V : Ty S} (hne : ls ≠ [])
      (h : Cat.Arrow.Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
      (hls : Cat.Arrow.Typing ⟨ls, U, V⟩ U V) (hls' : Cat.Arrow.Typing ⟨ls', U, V⟩ U V) :
      Cat.Arrow.Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y :=
    Cat.Arrow.Typing.replace Layer.typing_unique hne h hls hls'

  variable [Free.Axioms S]

  attribute [local instance] Congruence.ofAxioms

  local notation "Python" => Relation.EqvGen (InContext (Layer.PythonStep (S := S) (P := P)))

  /-- A step of Lean in context is steps of Python: a split is a merge undone,
  and the split with the right part first a merge undone then a swap. -/
  theorem python_of_step {pre ls ls' post : List (Layer S P)} {X Y : Ty S}
      (s : Layer.Step ls ls') (hl : Cat.Arrow.Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
      (hr : Cat.Arrow.Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y) :
      Python ⟨pre ++ ls ++ post, X, Y⟩ ⟨pre ++ ls' ++ post, X, Y⟩ := by
    cases s with
    | interchange s =>
      cases s with
      | left l m =>
        obtain ⟨hl', hm'⟩ := Layer.boxes_of_context hr
        exact .symm _ _ (.rel _ _ (.mk (.merge (.mk l m hl' hm')) hr hl))
      | right hi l m =>
        obtain ⟨hm', hl'⟩ := Layer.boxes_of_context hr
        have hmid := replace (List.cons_ne_nil _ _) hl (typing_halves hl' hm').2
          (typing_halves hl' hm').1
        exact .trans _ _ _ (.symm _ _ (.rel _ _ (.mk (.merge (.mk l m hl' hm')) hmid hl)))
          (.rel _ _ (.mk (.interchange hi (.left l m hl' hm')) hmid hr))
    | ax X' Y' h => exact .rel _ _ (.mk (.ax X' Y' h) hl hr)

  /-- A step of Python in context is steps of Lean: a merge is a split undone,
  and a swap a split undone then the split with the other part first. -/
  theorem rel_of_python {pre ls ls' post : List (Layer S P)} {X Y : Ty S}
      (s : Layer.PythonStep ls ls') (hl : Cat.Arrow.Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
      (hr : Cat.Arrow.Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y) :
      Rel (⟨pre ++ ls ++ post, X, Y⟩ : Cat.Arrow (Layer S P)) ⟨pre ++ ls' ++ post, X, Y⟩ := by
    cases s with
    | merge s =>
      cases s with
      | mk l m _ _ => exact (Rel.step (.forward (Layer.Step.interchange (.left l m))) hr hl).symm
    | interchange hi s =>
      cases s with
      | left t b ht hb =>
        have hmid := replace (List.cons_ne_nil _ _) hl (typing_halves ht hb).1
          (typing_halves ht hb).2
        exact (Rel.step (.forward (Layer.Step.interchange (.left t b))) hmid hl).symm.trans
          (Rel.step (.forward (Layer.Step.interchange (.right hi t b))) hmid hr)
      | right t b ht hb =>
        have hmid := replace (List.cons_ne_nil _ _) hl (typing_halves_right hb ht)
          (typing_halves hb ht).2
        exact (Rel.step (.forward (Layer.Step.interchange (.right hi b t))) hmid hl).symm.trans
          (Rel.step (.forward (Layer.Step.interchange (.left b t))) hmid hr)
    | ax X' Y' h => exact Rel.step (.forward (Layer.Step.ax X' Y' h)) hl hr

  /-- **Python's steps generate the relation**: two diagrams are related
  exactly when interchangers, merges and the axioms of the level, in context
  and either way, go from one to the other, which is what
  `InterchangeEquation` searches. -/
  theorem rel_iff_python {f g : Cat.Arrow (Layer S P)} : Rel f g ↔ Python f g := by
    constructor
    · intro h
      induction h with
      | rel _ _ h =>
        cases h with
        | mk s hl hr =>
          cases s with
          | forward s => exact python_of_step s hl hr
          | backward s => exact .symm _ _ (python_of_step s hr hl)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    · intro h
      induction h with
      | rel _ _ h => cases h with | mk s hl hr => exact rel_of_python s hl hr
      | refl => exact Rel.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Interchange

namespace Level

  open Doctrine

  variable {σ : Type 1} [Level σ]

  attribute [local instance] instAxioms signature decEqOb decEqBox doctrine diagrams

  /-- **The rewrites of a level**: Python's steps, `Interchange`,
  `Layer.merge` and the axioms of the level, which generate its relation by
  `Interchange.rel_iff_python`, given `Diagram.normalization`. -/
  @[reducible] def rewriting [Doctrine.Normalising σ Theory.monoidal]
      (normalization : ∀ {S : σ} [Signature.Hashable S] (f : Doctrine.Diagrams.Diagram S),
        Normalising.Normalisable f → Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f)) :
      Doctrine.Rewriting σ Theory.monoidal where
    Step S _ := Layer.PythonStep (S := toMonoidal S) (P := Ty (toMonoidal S))
    generates := Interchange.rel_iff_python
    normalization := normalization

end Level

end DisCoLean.Monoidal
