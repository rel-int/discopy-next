import Mathlib.Data.Nat.Factorial.Basic
import DisCoLean.Monoidal.Encoding
import DisCoLean.Monoidal.Congruence
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Normalising
import DisCoLean.Mathlib.Logic.Relation

/-!
# Normalisation: deciding equality up to interchange

The programs of `discopy.monoidal` that compare diagrams up to interchange,
on raw diagrams: `Diagram.interchange`, `InterchangeEquation.orbit`,
`Diagram.normalize` and `Diagram.normal_form`. The relation they compute is
`Cat.Arrow.Rel`, the theory of `Monoidal.Congruence`: the normal form is an
instance of `Extrinsic.Normalising`, complete on the boundary-connected
diagrams where no step repeats, by Delpeuch and Vicary, Normalization for
planar string diagrams and a quadratic equivalence algorithm, LMCS 18(1),
2022, Theorem 2.14 and Corollary 2.16.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

/-! `monoidal` compares its diagrams up to interchange alone. -/
attribute [local instance] Free.Axioms.none

namespace Diagram

  variable [DecidableEq S.Ob]

  omit [DecidableEq S.Ob] in
  /-- The new offsets of two boxes when the lower one goes first, as in
  `Diagram.interchange`: `none` when neither is beside the other. -/
  def interchangeOffsets (c0 : Layer.Component S P) (off0 : Nat) (c1 : Layer.Component S P)
      (off1 : Nat) (left : Bool) : Option (Nat × Nat) :=
    let leftOf := decide (off0 + c0.cod.length ≤ off1)
    let rightOf := decide (off1 + c1.dom.length ≤ off0)
    if leftOf && (left || !rightOf) then some (off0, off1 + c0.dom.length - c0.cod.length)
    else if rightOf then some (off0 + c1.cod.length - c1.dom.length, off1)
    else none

  /-- Interchange layers `k` and `k + 1` of a staircase. -/
  def swapAt? (f : Diagram S P) (k : Nat) (left : Bool := false) : Option (Diagram S P) :=
    if !f.isStaircase then none else
    match f.inside.drop k with
    | l0 :: l1 :: _ =>
      match l0.boxes_and_offsets, l1.boxes_and_offsets with
      | [(c0, off0)], [(c1, off1)] =>
        (interchangeOffsets c0 off0 c1 off1 left).bind fun (o0, o1) =>
          (decode l0.dom [[(c1, o1)], [(c0, o0)]]).bind fun mid =>
            if mid.cod = l1.cod then
              some ⟨f.inside.take k ++ mid.inside ++ f.inside.drop (k + 2), f.dom, f.cod⟩
            else none
      | _, _ => none
    | _ => none

  /-- `Diagram.interchange` from layer `i` to layer `j`, one adjacent step at
  a time: `none` where Python raises, e.g. on a layer with several boxes. -/
  def interchange? (f : Diagram S P) (i j : Nat) (left : Bool := false) : Option (Diagram S P) :=
    if !f.isStaircase then none
    else if i = j then some f
    else if j < i then (List.range (i - j)).foldlM (fun g k => g.swapAt? (i - k - 1) left) f
    else (List.range (j - i)).foldlM (fun g k => g.swapAt? (i + k) left) f

  /-- `Diagram.interchange`, its precondition a proof. -/
  def interchange (f : Diagram S P) (i j : Fin f.length) (left : Bool := false)
      (h : (f.interchange? i j left).isSome = true) : Diagram S P :=
    (f.interchange? i j left).get h

  /-- One rewrite step: to the staircases, or one interchange of a staircase
  each way, as `InterchangeEquation.swaps` for each layer. -/
  def steps (f : Diagram S P) : List (Diagram S P) :=
    if f.isStaircase then
      (List.range (f.length - 1)).flatMap fun k => [false, true].filterMap (f.swapAt? k ·)
    else [f.to_staircases]

  variable [DecidableEq S.Box] [DecidableEq S.Bubble]

  omit [DecidableEq S.Ob] [DecidableEq S.Box] [DecidableEq S.Bubble] in
  /-- An orbit is at most the orders of the boxes times their offsets. -/
  def orbitBound (f : Diagram S P) : Nat :=
    let count := (f.inside.map (·.boxes_and_offsets.length)).sum
    let width := f.dom.length + (f.inside.map fun l => l.dom.length + l.cod.length).sum
    count.factorial * (width + 1) ^ count

  /-- `InterchangeEquation.orbit`, from the staircases of a diagram: each new
  step is appended, until none is new. -/
  def orbit (f : Diagram S P) : List (Diagram S P) := go (orbitBound f.staircase) [f.staircase] 0
  where
    go : Nat → List (Diagram S P) → Nat → List (Diagram S P)
      | 0, result, _ => result
      | fuel + 1, result, position => match result[position]? with
        | none => result
        | some current =>
          go fuel ((steps current).foldl (fun r y => if y ∈ r then r else r ++ [y]) result)
            (position + 1)

  /-- `bool(InterchangeEquation(f, g))`: the staircases of one are in the
  orbit of the other. -/
  def InterchangeEquation (f g : Diagram S P) : Bool := decide (g.staircase ∈ orbit f)

  omit [DecidableEq S.Box] [DecidableEq S.Bubble] in
  /-- Whether `normalize` interchanges layers `i` and `i + 1` of a staircase:
  right interchangers move a box left of the one above, left ones right. -/
  def moveAt? (left : Bool) (d : Diagram S P) (i : Nat) : Option (Diagram S P) :=
    match d.inside.drop i with
    | l0 :: l1 :: _ => match l0.boxes_and_offsets, l1.boxes_and_offsets with
      | [(c0, off0)], [(c1, off1)] =>
        if (if left then decide (off0 + c0.cod.length ≤ off1)
            else decide (off1 + c1.dom.length ≤ off0))
        then d.swapAt? i left else none
      | _, _ => none
    | _ => none

  /-- `Diagram.normalize`: the staircases first if they differ, then each
  interchange in turn, until a pass makes none or a diagram repeats, the
  repeat included last. -/
  def normalize (left : Bool := false) (f : Diagram S P) : List (Diagram S P) :=
    let first := if f.isStaircase then [] else [f.staircase]
    first ++ go ((orbitBound f.staircase + 2) * (f.staircase.length + 3)) f.staircase 0 false
      (f :: first)
  where
    go : Nat → Diagram S P → Nat → Bool → List (Diagram S P) → List (Diagram S P)
      | 0, _, _, _, _ => []
      | fuel + 1, d, i, moved, seen =>
        if i + 1 < d.length then
          match moveAt? left d i with
          | some d' => if d' ∈ seen then [d'] else d' :: go fuel d' (i + 1) true (d' :: seen)
          | none => go fuel d (i + 1) moved seen
        else if moved then go fuel d 0 false seen else []

  /-- Where `Diagram.normal_form` returns: no step of `normalize` repeats. -/
  def normalisable (f : Diagram S P) : Prop := (f :: normalize false f).Nodup

  instance (f : Diagram S P) : Decidable (normalisable f) :=
    inferInstanceAs (Decidable (List.Nodup _))

  /-- `Diagram.normal_form`: the last step of `normalize`, or the diagram
  itself when there is none. Python raises unless it is `normalisable`. -/
  def normal_form (f : Diagram S P) : Diagram S P := (f :: normalize false f).getLast (by simp)

  omit [DecidableEq S.Ob] [DecidableEq S.Box] [DecidableEq S.Bubble] in
  /-- The connected component of each box, with `0` for the boundary: the
  wires of the domain start on it and those of the codomain end on it. -/
  def componentLabels (width : Nat) (boxes_and_offsets : List (Layer.Component S P × Nat)) :
      List Nat :=
    let (wires, boxes, _) := boxes_and_offsets.foldl step (List.replicate width 0, [], 1)
    boxes.map fun l => if l ∈ wires then 0 else l
  where
    step (state : List Nat × List Nat × Nat) (i : Layer.Component S P × Nat) :
        List Nat × List Nat × Nat :=
      let (wires, boxes, next) := state
      let inputs := (wires.drop i.2).take i.1.dom.length
      let m := inputs.foldl min next
      let f l := if l ∈ inputs then m else l
      ((wires.take i.2).map f ++ List.replicate i.1.cod.length m ++
        (wires.drop (i.2 + i.1.dom.length)).map f, boxes.map f ++ [m], next + 1)

  omit [DecidableEq S.Ob] [DecidableEq S.Box] [DecidableEq S.Bubble] in
  /-- Delpeuch and Vicary's boundary-connectedness (Definition 2.15): every
  box is connected to the boundary, or the diagram is connected, which with
  boxes on no wire of its domain means one component. -/
  def is_boundary_connected (f : Diagram S P) : Bool :=
    let labels := componentLabels f.dom.length (f.inside.flatMap Layer.boxes_and_offsets)
    labels.all (· == 0) || (f.dom.length == 0 && labels.all (· == labels.headD 0))

end Diagram

/-! ## The programs compute the theory -/

namespace Diagram

  variable [DecidableEq S.Ob] [DecidableEq S.Box] [DecidableEq S.Bubble]

  /-- The orbit decides the relation on typed diagrams: by induction on
  `Arrow.Rel` one way, a step of the theory being steps of the program, and
  on the fuel of the orbit the other. -/
  theorem interchangeEquation_iff {A B : Ty S} (f g : Hom S (Ty S) A B) :
      InterchangeEquation f.val g.val = true ↔ f ≈ g := sorry

  /-- **Normal forms for monoidal diagrams**: on boundary-connected diagrams
  where no step repeats, two diagrams are equal up to interchange exactly
  when their normal forms are equal. Soundness is by induction on the steps
  of `normalize`. Completeness is Newman's lemma: right interchangers are
  locally confluent, and terminate on boundary-connected diagrams by Delpeuch
  and Vicary, Theorem 2.14 and Corollary 2.16, cited and not proved here. -/
  instance normalising : Normalising (Diagram S (Ty S)) where
    Normalisable f := f.is_boundary_connected = true ∧ normalisable f
    normalForm := normal_form
    typing := sorry
    sound := sorry
    complete := sorry

end Diagram

end DisCoLean.Monoidal
