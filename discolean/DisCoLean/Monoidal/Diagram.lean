import DisCoLean.Monoidal.Layer
import DisCoLean.Monoidal.Free

/-!
# Diagrams

`monoidal.Diagram(inside, dom, cod)` is a `cat.Arrow` whose boxes are layers,
in Python as here: the identity, the composition, the typing judgement and its
checker are those of `Cat.Arrow`. This file adds what `monoidal` adds, the
boxes, whiskering and the tensor, and that they keep the judgement.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

/-- `monoidal.Diagram(inside, dom, cod)`: an arrow of layers. -/
abbrev Diagram (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq P] :=
  Cat.Arrow (Layer S P)

namespace Diagram

  /-- `Diagram.id`. -/
  abbrev id (X : Ty S) : Diagram S P := Cat.Arrow.id X

  /-- `Diagram.then`, which raises unless the diagrams compose. -/
  abbrev comp (f g : Diagram S P) (composable : f.cod = g.dom) : Diagram S P :=
    Cat.Arrow.comp f g composable

  /-- A box, as the diagram of one layer. -/
  def box (b : S.Box) : Diagram S P := ⟨[⟨[.box b]⟩], S.dom b, S.cod b⟩

  /-- `X @ diagram @ Y`: each layer whiskered, and dropped when it has no box
  left, since the identity is the empty list of layers. -/
  def whisker (X : Ty S) (f : Diagram S P) (Y : Ty S) : Diagram S P :=
    ⟨(f.inside.map (Layer.whisker X · Y)).filter (!·.boxes.isEmpty),
      X * f.dom * Y, X * f.cod * Y⟩

  /-- `Diagram.tensor`, biased to the left:
  `f @ g == f @ g.dom >> f.cod @ g`. -/
  def tensor (f g : Diagram S P) : Diagram S P :=
    comp (whisker 1 f g.dom) (whisker f.cod g 1) (by simp [whisker])

  theorem Typing.box (b : S.Box) :
      Cat.Arrow.Typing (box b : Diagram S P) (S.dom b) (S.cod b) :=
    .cons (Layer.typing_box b) (.id _)

  /-- A typed diagram keeps its layers when it is whiskered, as a layer keeps
  its boxes: the filter of `whisker` is there for the layers of types alone
  that `Diagram.__init__` refuses. -/
  theorem whisker_eq {f : Diagram S P} {A B : Ty S} (h : Cat.Arrow.Typing f A B) (X Y : Ty S) :
      whisker X f Y = ⟨f.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩ := by
    have hk : (f.inside.map (Layer.whisker X · Y)).filter (!·.boxes.isEmpty) =
        f.inside.map (Layer.whisker X · Y) := by
      refine List.filter_eq_self.2 fun l hl => ?_
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      obtain ⟨U, V, hl''⟩ := Cat.Arrow.Typing.forall_mem h.self l' hl'
      simpa using Layer.boxes_whisker_ne_nil hl''.1.2 X Y
    obtain rfl := h.dom_eq
    obtain rfl := h.cod_eq
    show Cat.Arrow.mk _ _ _ = _
    rw [hk]

  /-- The rule `whisker`: a map of typed layers. -/
  theorem Typing.whisker {f : Diagram S P} {A B : Ty S} (h : Cat.Arrow.Typing f A B)
      (X Y : Ty S) : Cat.Arrow.Typing (whisker X f Y) (X * A * Y) (X * B * Y) := by
    rw [whisker_eq h]
    exact Cat.Arrow.Typing.map (X * · * Y) (Layer.whisker X · Y)
      (fun hl => Layer.typing_whisker hl X Y) h.self

  theorem typing_whisker_inside {f : Diagram S P} {A B : Ty S} (h : Cat.Arrow.Typing f A B)
      (X Y : Ty S) :
      Cat.Arrow.Typing ⟨f.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩ (X * A * Y)
        (X * B * Y) :=
    Cat.Arrow.Typing.map (X * · * Y) (Layer.whisker X · Y)
      (fun hl => Layer.typing_whisker hl X Y) h.self

  /-- What comes after layers of a known type, in a typed diagram. -/
  theorem typing_post {pre ms post : List (Layer S P)} {D C X Y : Ty S} (hne : ms ≠ [])
      (hm : Cat.Arrow.Typing ⟨ms, D, C⟩ D C)
      (h : Cat.Arrow.Typing ⟨pre ++ ms ++ post, X, Y⟩ X Y) :
      Cat.Arrow.Typing ⟨post, C, Y⟩ C Y := by
    rw [List.append_assoc] at h
    obtain ⟨U, -, h⟩ := h.split
    obtain ⟨V, hm', hp⟩ := h.split
    obtain ⟨-, rfl⟩ := Cat.Arrow.Typing.unique (fun h h' => Layer.typing_unique h h') hne hm hm'
    exact hp

  theorem typing_whisker_right {ls : List (Layer S P)} {A B : Ty S}
      (h : Cat.Arrow.Typing ⟨ls, A, B⟩ A B) (Y : Ty S) :
      Cat.Arrow.Typing ⟨ls.map (Layer.whisker 1 · Y), A * Y, B * Y⟩ (A * Y) (B * Y) :=
    Cat.Arrow.Typing.map (· * Y) (Layer.whisker 1 · Y)
      (fun hl => Layer.typing_whisker_right hl Y) h

  theorem typing_whisker_left (X : Ty S) {ls : List (Layer S P)} {A B : Ty S}
      (h : Cat.Arrow.Typing ⟨ls, A, B⟩ A B) :
      Cat.Arrow.Typing ⟨ls.map (Layer.whisker X · 1), X * A, X * B⟩ (X * A) (X * B) :=
    Cat.Arrow.Typing.map (X * ·) (Layer.whisker X · 1)
      (fun hl => Layer.typing_whisker_left X hl) h

  /-- Whiskering by the empty type on both sides does nothing to a diagram, by
  induction on its typing. -/
  theorem whisker_one_one {f : Diagram S P} {A B : Ty S} (h : Cat.Arrow.Typing f A B) :
      whisker 1 f 1 = f := by
    induction h with
    | id A =>
      show (⟨[], 1 * A * 1, 1 * A * 1⟩ : Diagram S P) = ⟨[], A, A⟩
      rw [one_mul, mul_one]
    | @cons l ls A B C hl _ ih =>
      have hi : (ls.map (Layer.whisker 1 · 1)).filter (!·.boxes.isEmpty) = ls :=
        congrArg Cat.Arrow.inside ih
      show (⟨((l :: ls).map (Layer.whisker 1 · 1)).filter (!·.boxes.isEmpty),
        1 * A * 1, 1 * C * 1⟩ : Diagram S P) = ⟨l :: ls, A, C⟩
      have hb : (!l.boxes.isEmpty) = true := by simpa using hl.1.2
      rw [List.map_cons, List.filter_cons, Layer.whisker_one_one hl.1]
      simp only [hb, ↓reduceIte]
      rw [hi, one_mul, mul_one, one_mul, mul_one]

  /-- The rule `mix`: the tensor of typed diagrams is typed. -/
  theorem Typing.tensor {f g : Diagram S P} {A B C D : Ty S} (hf : Cat.Arrow.Typing f A B)
      (hg : Cat.Arrow.Typing g C D) : Cat.Arrow.Typing (tensor f g) (A * C) (B * D) := by
    obtain rfl := hf.cod_eq
    obtain rfl := hg.dom_eq
    have h := Typing.whisker hf 1 g.dom
    have h' := Typing.whisker hg f.cod 1
    rw [one_mul, one_mul] at h
    rw [mul_one, mul_one] at h'
    exact Cat.Arrow.Typing.comp h h' (h.cod_eq.trans h'.dom_eq.symm)

  /-- The tensor of typed diagrams, layer by layer. -/
  theorem tensor_eq {f g : Diagram S P} {A B C D : Ty S} (hf : Cat.Arrow.Typing f A B)
      (hg : Cat.Arrow.Typing g C D) :
      tensor f g = ⟨f.inside.map (Layer.whisker 1 · C) ++ g.inside.map (Layer.whisker B · 1),
        A * C, B * D⟩ := by
    obtain rfl := hf.cod_eq
    obtain rfl := hg.dom_eq
    show Cat.Arrow.mk ((whisker 1 f g.dom).inside ++ (whisker f.cod g 1).inside)
      (whisker 1 f g.dom).dom (whisker f.cod g 1).cod = _
    rw [whisker_eq hf, whisker_eq hg]
    simp only [one_mul, mul_one]

end Diagram

namespace Free

  /-- Evaluate a term as a diagram, by recursion on the term: the functor
  that is the identity on boxes, on raw terms. -/
  def toDiagram : Free S → Diagram S P
    | .id X => Diagram.id X
    | .box b => Diagram.box b
    | .comp f g => ⟨f.toDiagram.inside ++ g.toDiagram.inside, f.toDiagram.dom, g.toDiagram.cod⟩
    | .tensor f g => Diagram.tensor f.toDiagram g.toDiagram

  /-- The diagram of a typed term is typed, by induction on its typing. -/
  theorem toDiagram_typing {t : Free S} {A B : Ty S} (h : t.Typing A B) :
      Cat.Arrow.Typing (t.toDiagram : Diagram S P) A B := by
    induction h with
    | id X => exact .id X
    | box b => exact Diagram.Typing.box b
    | @comp f g A B C _ _ ihf ihg =>
      show Cat.Arrow.Typing (Cat.Arrow.mk (f.toDiagram.inside ++ g.toDiagram.inside)
        f.toDiagram.dom g.toDiagram.cod) A C
      rw [ihf.dom_eq, ihg.cod_eq]
      exact ihf.self.append ihg.self
    | tensor _ _ ihf ihg => exact Diagram.Typing.tensor ihf ihg

  theorem toDiagram_comp {f g : Free S} {A B C : Ty S} (hf : f.Typing A B) (hg : g.Typing B C) :
      ((f.comp g).toDiagram : Diagram S P) =
        ⟨f.toDiagram.inside ++ g.toDiagram.inside, A, C⟩ := by
    show Cat.Arrow.mk _ (f.toDiagram : Diagram S P).dom (g.toDiagram : Diagram S P).cod = _
    rw [(toDiagram_typing hf).dom_eq, (toDiagram_typing hg).cod_eq]

end Free

end DisCoLean.Monoidal
