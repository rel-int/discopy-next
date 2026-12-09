import DisCoLean.Monoidal.Layer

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

  /-- Whiskering keeps the judgement: by induction on the derivation, a layer
  at a time, `Layer.whisker` keeping a layer typed and normalised, and a layer
  with no box left having the same domain and codomain. -/
  theorem Typing.whisker {f : Diagram S P} {A B : Ty S} (h : Cat.Arrow.Typing f A B)
      (X Y : Ty S) : Cat.Arrow.Typing (whisker X f Y) (X * A * Y) (X * B * Y) := sorry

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

end Diagram

end DisCoLean.Monoidal
