import DisCoLean.Monoidal.Diagram

/-!
# Encoding: a diagram as its boxes and their offsets

`Diagram.encode` writes a diagram as its domain and, for each layer, its
boxes with their offsets, and `Diagram.decode` reads it back. Flattening the
layers gives `Diagram.to_staircases`, one box per layer, which is what
`Diagram.interchange` and `Diagram.normalize` compute on.

These are programs on raw diagrams, as in Python: where Python raises, the
answer is `none`.
-/

namespace DisCoLean.Monoidal

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

namespace Layer

  /-- `Layer.boxes_and_offsets`: what is not a type, with its offset, the
  length of the type on its left, the boxes on its left counted by their
  codomain. -/
  def boxes_and_offsets (l : Layer S P) : List (Component S P × Nat) := go 0 l.inside
  where
    go : Nat → List (Component S P) → List (Component S P × Nat)
      | _, [] => []
      | n, c :: cs =>
        if c.isBox then (c, n) :: go (n + c.cod.length) cs else go (n + c.dom.length) cs

end Layer

namespace Diagram

  variable [DecidableEq S.Ob]

  /-- `Diagram.decode_layer`: the layer of these boxes at their offsets on
  the type `dom`, with wires in between. -/
  def decode_layer (dom : Ty S) (boxes_and_offsets : List (Layer.Component S P × Nat)) :
      Option (Layer S P) :=
    (go 0 0 boxes_and_offsets).bind fun inside =>
      let layer : Layer S P := ⟨Layer.normalise inside⟩
      if layer.dom = dom ∧ !layer.boxes.isEmpty then some layer else none
  where
    wires (xs : List S.Ob) : Layer.Component S P := .ty (FreeMonoid.ofList xs)
    go (position stop : Nat) : List (Layer.Component S P × Nat) →
        Option (List (Layer.Component S P))
      | [] => some [wires (dom.toList.drop position)]
      | (c, offset) :: rest =>
        if offset < stop then none else
        (go (position + (offset - stop) + c.dom.length) (offset + c.cod.length) rest).map
          (wires ((dom.toList.drop position).take (offset - stop)) :: c :: ·)

  /-- `Diagram.decode`: the inverse of `encode`, a layer at a time. -/
  def decode (dom : Ty S) (layers : List (List (Layer.Component S P × Nat))) :
      Option (Diagram S P) :=
    (go dom layers).map fun (inside, cod) => ⟨inside, dom, cod⟩
  where
    go (X : Ty S) : List (List (Layer.Component S P × Nat)) → Option (List (Layer S P) × Ty S)
      | [] => some ([], X)
      | boxes_and_offsets :: rest =>
        (decode_layer X boxes_and_offsets).bind fun layer =>
          (go layer.cod rest).map fun (inside, cod) => (layer :: inside, cod)

  omit [DecidableEq S.Ob] in
  /-- `Diagram.encode`: the domain and the boxes of each layer with their offsets. -/
  def encode (f : Diagram S P) : Ty S × List (List (Layer.Component S P × Nat)) :=
    (f.dom, f.inside.map Layer.boxes_and_offsets)

  omit [DecidableEq S.Ob] in
  /-- Every layer has exactly one box. -/
  def isStaircase (f : Diagram S P) : Bool := f.inside.all (·.boxes_and_offsets.length == 1)

  def to_staircases? (f : Diagram S P) : Option (Diagram S P) :=
    decode f.dom ((f.inside.flatMap Layer.boxes_and_offsets).map ([·]))

  /-- `Diagram.to_staircases`: each box in its own layer. The decoding of a
  typed diagram never fails, so the default is never taken. -/
  def to_staircases (f : Diagram S P) : Diagram S P := (to_staircases? f).getD f

  /-- The diagram itself when it is a staircase, as Python leaves it. -/
  def staircase (f : Diagram S P) : Diagram S P := if f.isStaircase then f else f.to_staircases

end Diagram

end DisCoLean.Monoidal
