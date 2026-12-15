import DisCoLean.Monoidal.Layer
import DisCoLean.Monoidal.Free

/-!
# Diagrams

`monoidal.Diagram(inside, dom, cod)` is a `cat.Arrow` whose boxes are layers,
in Python as here: the identity, the composition, the typing judgement and its
checker are those of `Cat.Arrow`. This file adds what `monoidal` adds, the
boxes, the bubbles, whiskering and the tensor, and that they keep the
judgement.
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
  def box (b : S.Box) : Diagram S P := ⟨[⟨[.box (.box b)]⟩], S.dom b, S.cod b⟩

  /-- A bubble around a diagram, `diagram.bubble()`, as the diagram of one
  layer: the bubble holds the words of its layers. -/
  def bubble (b : S.Bubble) (f : Diagram S P) : Diagram S P :=
    ⟨[Layer.bubble b f.inside], S.bubbleDom b, S.bubbleCod b⟩

  /-- `X @ diagram @ Y`: each layer whiskered, and dropped when it has no box
  left, since the identity is the empty list of layers. -/
  def whisker (X : Ty S) (f : Diagram S P) (Y : Ty S) : Diagram S P :=
    ⟨(f.inside.map (Layer.whisker X · Y)).filter (!·.boxes.isEmpty),
      X * f.dom * Y, X * f.cod * Y⟩

  /-- `Diagram.tensor`, biased to the left:
  `f @ g == f @ g.dom >> f.cod @ g`. -/
  def tensor (f g : Diagram S P) : Diagram S P :=
    comp (whisker 1 f g.dom) (whisker f.cod g 1) (by simp [whisker])

  /-- A typed diagram: `testable.Hom`, on diagrams. -/
  abbrev Hom (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq P]
      (A B : Ty S) : Type := Cat.Arrow.Hom (Layer S P) A B

  /-- The words a bubble holds are those of the layers of a typed diagram. -/
  theorem chain_iff {ls : List (Layer S P)} {X Y : Ty S} :
      Layer.Chain (ls.map Layer.inside) X Y ↔ Cat.Arrow.Typing ⟨ls, X, Y⟩ X Y := by
    induction ls generalizing X with
    | nil =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h : X = Y := by simpa [Layer.Chain] using h
        subst h
        exact .id X
      · cases h
        simp [Layer.Chain]
    | cons l ls ih =>
      simp only [List.map_cons, Layer.Chain]
      refine ⟨fun ⟨hl, hd, h⟩ => .cons ⟨hl, Layer.typing_iff.2 ⟨hd, rfl⟩⟩ (ih.1 h), fun h => ?_⟩
      cases h with
      | cons hl h =>
        obtain ⟨hd, rfl⟩ := Layer.typing_iff.1 hl.2
        exact ⟨hl.1, hd, ih.2 h⟩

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

  namespace Hom

    variable {A B C D E F : Ty S}

    /-- A box, typed by the signature: the diagram of one layer. -/
    protected def box (b : S.Box) : Hom S P (S.dom b) (S.cod b) :=
      Cat.Arrow.Hom.box (Layer.Hom.box b)

    /-- A bubble around a typed diagram, typed by the signature: the diagram
    of one layer. -/
    protected def bubble (b : S.Bubble) (f : Hom S P (S.argDom b) (S.argCod b)) :
        Hom S P (S.bubbleDom b) (S.bubbleCod b) :=
      Cat.Arrow.Hom.box ⟨Layer.bubble b f.val.inside,
        Layer.typing_box' (by simpa [Layer.Box.WF] using chain_iff.2 f.property.self)⟩

    /-- The rule `whisker`, `X @ diagram @ Y`: a map of typed layers. -/
    protected def whisker (X : Ty S) (f : Hom S P A B) (Y : Ty S) :
        Hom S P (X * A * Y) (X * B * Y) :=
      Cat.Arrow.Hom.map (X * · * Y) (Layer.whisker X · Y) (fun hl => Layer.typing_whisker hl X Y) f

    /-- `diagram @ Y`. -/
    protected def whisker_right (f : Hom S P A B) (Y : Ty S) : Hom S P (A * Y) (B * Y) :=
      Cat.Arrow.Hom.map (· * Y) (Layer.whisker 1 · Y) (fun hl => Layer.typing_whisker_right hl Y) f

    /-- `X @ diagram`. -/
    protected def whisker_left (X : Ty S) (f : Hom S P A B) : Hom S P (X * A) (X * B) :=
      Cat.Arrow.Hom.map (X * ·) (Layer.whisker X · 1) (fun hl => Layer.typing_whisker_left X hl) f

    /-- The rule `mix`, biased to the left: `f @ g == f @ g.dom >> f.cod @ g`. -/
    protected def tensor (f : Hom S P A B) (g : Hom S P C D) : Hom S P (A * C) (B * D) :=
      (f.whisker_right C).comp (g.whisker_left B)

    @[simp] theorem box_val (b : S.Box) : (Hom.box b : Hom S P _ _).val = Diagram.box b := rfl

    theorem bubble_val (b : S.Bubble) (f : Hom S P (S.argDom b) (S.argCod b)) :
        (Hom.bubble b f).val = Diagram.bubble b f.val := rfl

    @[simp] theorem whisker_val (X : Ty S) (f : Hom S P A B) (Y : Ty S) :
        (f.whisker X Y).val = ⟨f.val.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩ := rfl

    @[simp] theorem whisker_right_val (f : Hom S P A B) (Y : Ty S) :
        (f.whisker_right Y).val = ⟨f.val.inside.map (Layer.whisker 1 · Y), A * Y, B * Y⟩ := rfl

    @[simp] theorem whisker_left_val (X : Ty S) (f : Hom S P A B) :
        (f.whisker_left X).val = ⟨f.val.inside.map (Layer.whisker X · 1), X * A, X * B⟩ := rfl

    @[simp] theorem tensor_val (f : Hom S P A B) (g : Hom S P C D) :
        (f.tensor g).val = ⟨f.val.inside.map (Layer.whisker 1 · C) ++
          g.val.inside.map (Layer.whisker B · 1), A * C, B * D⟩ :=
      Cat.Arrow.Hom.comp_val _ _

    /-- `Diagram.whisker` on a typed diagram is the typed one: it keeps its
    layers, as a layer keeps its boxes. The filter of `Diagram.whisker` is
    there for the layers of types alone that `Diagram.__init__` refuses. -/
    theorem whisker_eq (X : Ty S) (f : Hom S P A B) (Y : Ty S) :
        Diagram.whisker X f.val Y = (f.whisker X Y).val := by
      obtain ⟨f, hf⟩ := f
      have hk : (f.inside.map (Layer.whisker X · Y)).filter (!·.boxes.isEmpty) =
          f.inside.map (Layer.whisker X · Y) := by
        refine List.filter_eq_self.2 fun l hl => ?_
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        obtain ⟨U, V, hl''⟩ := Cat.Arrow.Typing.forall_mem hf.self l' hl'
        simpa using Layer.boxes_whisker_ne_nil hl''.1.2.1 X Y
      obtain rfl := hf.dom_eq
      obtain rfl := hf.cod_eq
      show Cat.Arrow.mk _ _ _ = Cat.Arrow.mk _ _ _
      rw [hk]

    /-- `Diagram.tensor` on typed diagrams is the typed one. -/
    theorem tensor_eq (f : Hom S P A B) (g : Hom S P C D) :
        Diagram.tensor f.val g.val = (f.tensor g).val := by
      obtain ⟨f, hf⟩ := f
      obtain ⟨g, hg⟩ := g
      obtain rfl := hf.cod_eq
      obtain rfl := hg.dom_eq
      have h := whisker_eq 1 ⟨f, hf⟩ g.dom
      have h' := whisker_eq f.cod ⟨g, hg⟩ 1
      show Cat.Arrow.mk ((Diagram.whisker 1 f g.dom).inside ++ (Diagram.whisker f.cod g 1).inside)
        (Diagram.whisker 1 f g.dom).dom (Diagram.whisker f.cod g 1).cod = _
      rw [h, h']
      simp only [whisker_val, tensor_val, one_mul, mul_one]

    /-- Whiskering by the empty type on both sides does nothing to a diagram, by
    induction on the diagram. -/
    theorem whisker_one_one (f : Hom S P A B) : (f.whisker 1 1).val = f.val := by
      induction f using Cat.Arrow.Hom.induction with
      | id X =>
        show (⟨[], 1 * X * 1, 1 * X * 1⟩ : Diagram S P) = ⟨[], X, X⟩
        rw [one_mul, mul_one]
      | @cons A B C l f ih =>
        have hi : f.val.inside.map (Layer.whisker 1 · 1) = f.val.inside :=
          congrArg Cat.Arrow.inside ih
        show (⟨(l.val :: f.val.inside).map (Layer.whisker 1 · 1), 1 * A * 1, 1 * C * 1⟩ :
          Diagram S P) = ⟨l.val :: f.val.inside, A, C⟩
        rw [List.map_cons, Layer.whisker_one_one l.property.1.1, hi, one_mul, mul_one, one_mul,
          mul_one]

    theorem whisker_right_id (X Y : Ty S) :
        Hom.whisker_right (Cat.Arrow.Hom.id X : Hom S P X X) Y = Cat.Arrow.Hom.id (X * Y) := rfl

    theorem whisker_left_id (X Y : Ty S) :
        Hom.whisker_left X (Cat.Arrow.Hom.id Y : Hom S P Y Y) = Cat.Arrow.Hom.id (X * Y) := rfl

    theorem whisker_right_cons (l : Layer.Hom S P A B) (f : Hom S P B C) (Y : Ty S) :
        Hom.whisker_right (Cat.Arrow.Hom.cons l f) Y =
          Cat.Arrow.Hom.cons (l.whisker_right Y) (f.whisker_right Y) := rfl

    theorem whisker_left_cons (X : Ty S) (l : Layer.Hom S P A B) (f : Hom S P B C) :
        Hom.whisker_left X (Cat.Arrow.Hom.cons l f) =
          Cat.Arrow.Hom.cons (l.whisker_left X) (f.whisker_left X) := rfl

    theorem whisker_right_comp (f : Hom S P A B) (g : Hom S P B C) (Y : Ty S) :
        Hom.whisker_right (f.comp g) Y = (f.whisker_right Y).comp (g.whisker_right Y) :=
      Cat.Arrow.Hom.ext (by simp)

    theorem whisker_left_comp (X : Ty S) (f : Hom S P A B) (g : Hom S P B C) :
        Hom.whisker_left X (f.comp g) = (f.whisker_left X).comp (g.whisker_left X) :=
      Cat.Arrow.Hom.ext (by simp)

    /-- Whiskering on the left is a functor, on the nose. -/
    theorem left_whiskering (X : Ty S) (f : Hom S P A B) (g : Hom S P B C) :
        Hom.tensor (Cat.Arrow.Hom.id X) (f.comp g) =
          (Hom.tensor (Cat.Arrow.Hom.id X) f).comp (Hom.tensor (Cat.Arrow.Hom.id X) g) :=
      Cat.Arrow.Hom.ext (by simp)

    /-- Whiskering on the right is a functor, on the nose. -/
    theorem right_whiskering (f : Hom S P A B) (g : Hom S P B C) (X : Ty S) :
        Hom.tensor (f.comp g) (Cat.Arrow.Hom.id X) =
          (Hom.tensor f (Cat.Arrow.Hom.id X)).comp (Hom.tensor g (Cat.Arrow.Hom.id X)) :=
      Cat.Arrow.Hom.ext (by simp)

    /-- The tensor of two diagrams is the first whiskered then the second, on
    the nose: it is defined so. -/
    theorem tensor_whiskering (f : Hom S P A B) (g : Hom S P C D) :
        f.tensor g = (f.tensor (Cat.Arrow.Hom.id C)).comp (Hom.tensor (Cat.Arrow.Hom.id B) g) :=
      Cat.Arrow.Hom.ext (by simp)

    theorem tensor_id (X Y : Ty S) :
        Hom.tensor (Cat.Arrow.Hom.id X : Hom S P X X) (Cat.Arrow.Hom.id Y) =
          Cat.Arrow.Hom.id (X * Y) :=
      Cat.Arrow.Hom.ext rfl

    /-- The empty type is a unit of the tensor on the nose, on the left. A
    strict law: the two sides are the same raw diagram. -/
    theorem one_tensor (f : Hom S P A B) : (Hom.tensor (Cat.Arrow.Hom.id 1) f).val = f.val := by
      have hi : f.val.inside.map (Layer.whisker 1 · 1) = f.val.inside :=
        congrArg Cat.Arrow.inside (whisker_one_one f)
      simp only [tensor_val, Cat.Arrow.Hom.id_val, List.map_nil, List.nil_append, hi, one_mul]
      exact f.val_eq.symm

    /-- The empty type is a unit of the tensor on the nose, on the right. -/
    theorem tensor_one (f : Hom S P A B) : (Hom.tensor f (Cat.Arrow.Hom.id 1)).val = f.val := by
      have hi : f.val.inside.map (Layer.whisker 1 · 1) = f.val.inside :=
        congrArg Cat.Arrow.inside (whisker_one_one f)
      simp only [tensor_val, Cat.Arrow.Hom.id_val, List.map_nil, List.append_nil, hi, mul_one]
      exact f.val_eq.symm

    /-- The tensor is associative on the nose, as whiskering twice is
    whiskering by the tensors. A strict law: the two sides have equal types,
    and are the same raw diagram. -/
    theorem tensor_assoc (f : Hom S P A B) (g : Hom S P C D) (h : Hom S P E F) :
        ((f.tensor g).tensor h).val = (f.tensor (g.tensor h)).val := by
      simp [List.map_map, Function.comp_def, Layer.whisker_whisker, mul_assoc]

  end Hom

end Diagram

namespace Free

  /-- Evaluate a term as a diagram, by recursion on the term: the functor
  that is the identity on boxes, on raw terms. -/
  def toDiagram : Free S → Diagram S P
    | .id X => Diagram.id X
    | .box b => Diagram.box b
    | .comp f g => ⟨f.toDiagram.inside ++ g.toDiagram.inside, f.toDiagram.dom, g.toDiagram.cod⟩
    | .tensor f g => Diagram.tensor f.toDiagram g.toDiagram
    | .bubble b f => Diagram.bubble b f.toDiagram

  namespace Hom

    variable {A B C D : Ty S}

    /-- The diagram of a typed term is typed, by induction on the term. -/
    protected def toDiagram (t : Hom S A B) : Diagram.Hom S P A B :=
      ⟨t.val.toDiagram, by
        induction t using Hom.induction with
        | id A => exact .id A
        | box b => exact (Diagram.Hom.box b).property
        | @comp A B C f g ihf ihg =>
          show Cat.Arrow.Typing (Cat.Arrow.mk (f.val.toDiagram.inside ++ g.val.toDiagram.inside)
            f.val.toDiagram.dom g.val.toDiagram.cod) A C
          rw [ihf.dom_eq, ihg.cod_eq]
          exact ihf.self.append ihg.self
        | tensor f g ihf ihg =>
          show Cat.Arrow.Typing (Diagram.tensor f.val.toDiagram g.val.toDiagram) _ _
          rw [Diagram.Hom.tensor_eq ⟨_, ihf⟩ ⟨_, ihg⟩]
          exact (Diagram.Hom.tensor ⟨_, ihf⟩ ⟨_, ihg⟩).property
        | bubble b f ihf => exact (Diagram.Hom.bubble b ⟨_, ihf⟩).property⟩

    @[simp] theorem toDiagram_val (t : Hom S A B) :
        (t.toDiagram : Diagram.Hom S P A B).val = t.val.toDiagram := rfl

    theorem toDiagram_id (A : Ty S) :
        (Hom.id A).toDiagram = (Cat.Arrow.Hom.id A : Diagram.Hom S P A A) := rfl

    theorem toDiagram_box (b : S.Box) :
        (Hom.box b).toDiagram = (Diagram.Hom.box b : Diagram.Hom S P _ _) := rfl

    theorem toDiagram_bubble (b : S.Bubble) (f : Hom S (S.argDom b) (S.argCod b)) :
        (Hom.bubble b f).toDiagram = (Diagram.Hom.bubble b f.toDiagram : Diagram.Hom S P _ _) :=
      rfl

    theorem toDiagram_comp (f : Hom S A B) (g : Hom S B C) :
        ((f.comp g).toDiagram : Diagram.Hom S P A C) = f.toDiagram.comp g.toDiagram :=
      Cat.Arrow.Hom.ext rfl

    theorem toDiagram_tensor (f : Hom S A B) (g : Hom S C D) :
        ((f.tensor g).toDiagram : Diagram.Hom S P _ _) = f.toDiagram.tensor g.toDiagram :=
      Subtype.ext (Diagram.Hom.tensor_eq f.toDiagram g.toDiagram)

  end Hom

end Free

end DisCoLean.Monoidal
