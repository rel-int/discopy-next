import DisCoLean.Monoidal.Diagram

/-!
# The diagrams of a free pivotal category

The model of `discopy.pivotal.Diagram` with one box per layer: the diagrams of
`DisCoLean.Monoidal` on a signature with cups, caps and a half turn of each
box. A wire is a generating object or its dual, a box of the signature `S` is
upright or turned, as `f` and `f.l == f.r` in the Python, and there is a cup
and a cap on each wire.

`Eqv` is the equality of the free pivotal category: the congruence for the
composition and the whiskering with the interchange law, the two snake
equations and, for each box, `f.l == f.transpose()` on either side.
-/

namespace DisCoLean.Pivotal

open DisCoLean.Monoidal (Signature Layer Composable codFrom)

variable (S : Signature)

/-- A generating object, and whether it is dualised. -/
abbrev Wire := S.Ob × Bool

variable {S}

/-- The dual of a wire, its own dual twice. -/
def Wire.dual (x : Wire S) : Wire S := (x.1, !x.2)

/-- The dual of a list of wires, in the reverse order. -/
def duals (xs : List (Wire S)) : List (Wire S) := (xs.map Wire.dual).reverse

@[simp] theorem Wire.dual_dual (x : Wire S) : x.dual.dual = x := by
  simp [Wire.dual]

@[simp] theorem duals_duals (xs : List (Wire S)) : duals (duals xs) = xs := by
  simp [duals, Function.comp_def]

@[simp] theorem length_duals (xs : List (Wire S)) :
    (duals xs).length = xs.length := by simp [duals]

variable (S) in
/-- A box of `S`, upright or turned by a half turn, a cup or a cap. -/
inductive Box where
  | box (f : S.Box) (turned : Bool)
  | cup (x : Wire S)
  | cap (x : Wire S)

/-- The domain of a box: a turned box has the dual of its codomain. -/
def Box.dom : Box S → List (Wire S)
  | .box f false => (S.dom f).map (·, false)
  | .box f true => duals ((S.cod f).map (·, false))
  | .cup x => [x, x.dual]
  | .cap _ => []

/-- The codomain of a box: a turned box has the dual of its domain. -/
def Box.cod : Box S → List (Wire S)
  | .box f false => (S.cod f).map (·, false)
  | .box f true => duals ((S.dom f).map (·, false))
  | .cup _ => []
  | .cap x => [x, x.dual]

variable (S) in
/-- The monoidal signature of the pivotal diagrams over `S`. -/
abbrev signature : Signature := ⟨Wire S, Box S, Box.dom, Box.cod⟩

variable (S) in
/-- A pivotal diagram over `S`. -/
abbrev Diagram := Monoidal.Diagram (signature S)

variable [DecidableEq S.Ob]

instance : DecidableEq (signature S).Ob :=
  inferInstanceAs (DecidableEq (S.Ob × Bool))

namespace Diagram

open Monoidal.Diagram (id comp whiskerLeft whiskerRight box)

/-- A box, a cup or a cap as a diagram. -/
abbrev of (b : Box S) : Diagram S := Monoidal.Diagram.box (S := signature S) b

/-- The identity on a list of wires. -/
abbrev wires (xs : List (Wire S)) : Diagram S :=
  Monoidal.Diagram.id (S := signature S) xs

/-- The nested cups from `xs ++ duals xs`. -/
def cups : List (Wire S) → Diagram S
  | [] => wires []
  | x :: xs => comp (whiskerLeft (S := signature S) [x]
      (whiskerRight (S := signature S) (cups xs) [x.dual])) (of (.cup x))

/-- The nested caps to `xs ++ duals xs`. -/
def caps : List (Wire S) → Diagram S
  | [] => wires []
  | x :: xs => comp (of (.cap x)) (whiskerLeft (S := signature S) [x]
      (whiskerRight (S := signature S) (caps xs) [x.dual]))

/-- The transpose of a diagram from `X` to `Y` that bends its domain to the
left and its codomain to the right. -/
def leftTranspose (X Y : List (Wire S)) (f : Diagram S) : Diagram S :=
  comp (comp (whiskerRight (S := signature S) (caps (duals X)) (duals Y))
      (whiskerRight (S := signature S)
        (whiskerLeft (S := signature S) (duals X) f) (duals Y)))
    (whiskerLeft (S := signature S) (duals X) (cups Y))

/-- The transpose of a diagram from `X` to `Y` that bends its domain to the
right and its codomain to the left. -/
def rightTranspose (X Y : List (Wire S)) (f : Diagram S) : Diagram S :=
  comp (comp (whiskerLeft (S := signature S) (duals Y) (caps X))
      (whiskerLeft (S := signature S) (duals Y)
        (whiskerRight (S := signature S) f (duals X))))
    (whiskerRight (S := signature S) (cups (duals Y)) (duals X))

/-- The equality of the free pivotal category on `S`. -/
inductive Eqv : Diagram S → Diagram S → Prop where
  | refl (f) : Eqv f f
  | symm {f g} : Eqv f g → Eqv g f
  | trans {f g h} : Eqv f g → Eqv g h → Eqv f h
  | comp {f f' g g'} : Eqv f f' → Eqv g g' → f.cod = g.dom →
      Eqv (comp f g) (comp f' g')
  | whiskerLeft (Z : List (Wire S)) {f g} : Eqv f g →
      Eqv (whiskerLeft (S := signature S) Z f)
        (whiskerLeft (S := signature S) Z g)
  | whiskerRight (Z : List (Wire S)) {f g} : Eqv f g →
      Eqv (whiskerRight (S := signature S) f Z)
        (whiskerRight (S := signature S) g Z)
  | interchange (f g : Diagram S) : Eqv
      (Monoidal.Diagram.comp (Monoidal.Diagram.whiskerRight f g.dom)
        (Monoidal.Diagram.whiskerLeft f.cod g))
      (Monoidal.Diagram.comp (Monoidal.Diagram.whiskerLeft f.dom g)
        (Monoidal.Diagram.whiskerRight f g.cod))
  | snake_left (x : Wire S) : Eqv
      (Monoidal.Diagram.comp
        (Monoidal.Diagram.whiskerRight (S := signature S) (of (.cap x)) [x])
        (Monoidal.Diagram.whiskerLeft (S := signature S) [x]
          (of (.cup x.dual))))
      (wires [x])
  | snake_right (x : Wire S) : Eqv
      (Monoidal.Diagram.comp
        (Monoidal.Diagram.whiskerLeft (S := signature S) [x.dual]
          (of (.cap x)))
        (Monoidal.Diagram.whiskerRight (S := signature S) (of (.cup x.dual))
          [x.dual]))
      (wires [x.dual])
  | rotate_left (f : S.Box) (t : Bool) : Eqv (of (.box f (!t)))
      (leftTranspose (Box.box f t).dom (Box.box f t).cod (of (.box f t)))
  | rotate_right (f : S.Box) (t : Bool) : Eqv (of (.box f (!t)))
      (rightTranspose (Box.box f t).dom (Box.box f t).cod (of (.box f t)))

/-- Whether a box is a cup or a cap. -/
def isBend : Box S → Bool
  | .box _ _ => false
  | _ => true

/-- The number of cups and caps of a diagram. -/
def bends (f : Diagram S) : Nat := f.inside.countP fun l => isBend l.box

end Diagram

end DisCoLean.Pivotal
