/-
Piecewise-linear diagrams of the graphical language of autonomous categories.
-/
import Canon.Autonomous.Signature
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Int.Even

/-!
# Diagrams of the graphical language of autonomous categories

A diagram over an autonomous signature is drawn in a rectangle of the plane.  Its wires are
polygonal: they consist of straight edges, each carrying an object variable and an integer,
the winding number.  Its boxes are points labelled by morphism variables; the input wires of
a box arrive from the left and its output wires leave to the right.  The inputs of the diagram
lie on the left side of the rectangle and its outputs on the right side.
-/

namespace Autonomous

universe u

/-- The third coordinate of the cross product of two vectors of the plane: it is positive when
the second vector lies to the left of the first (a counterclockwise turn). -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A vector runs forward when it points to the right, or straight up. -/
def Forward (v : ℝ × ℝ) : Prop := 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

/-- The direction `v` of a piece of wire agrees with the winding number `n`: the piece runs
forward when `n` is even and backward when `n` is odd. -/
def Runs (v : ℝ × ℝ) (n : ℤ) : Prop := (Even n ∧ Forward v) ∨ (Odd n ∧ Forward (-v))

/-- The winding numbers `n`, `m` of two consecutive pieces of a wire with directions `u`, `v`:
the number is kept, or goes up by one at a counterclockwise turn, or goes down by one at a
clockwise turn. -/
def Turn (u : ℝ × ℝ) (n : ℤ) (v : ℝ × ℝ) (m : ℤ) : Prop :=
  m = n ∨ (m = n + 1 ∧ 0 < cross u v) ∨ (m = n - 1 ∧ cross u v < 0)

/-- A straight edge of a wire: its source, its target, its object variable and its winding
number.  The wire is directed from the source to the target. -/
abbrev Edge (α : Type u) : Type u := (ℝ × ℝ) × (ℝ × ℝ) × α × ℤ

namespace Edge

variable {α : Type u}

/-- The source of an edge. -/
def src (e : Edge α) : ℝ × ℝ := e.1

/-- The target of an edge. -/
def tgt (e : Edge α) : ℝ × ℝ := e.2.1

/-- The object variable of an edge. -/
def obj (e : Edge α) : α := e.2.2.1

/-- The winding number of an edge. -/
def num (e : Edge α) : ℤ := e.2.2.2

/-- The label of an edge: its object variable and its winding number. -/
def label (e : Edge α) : α × ℤ := (e.obj, e.num)

/-- The point `p` is an end point of the edge. -/
def EndsAt (e : Edge α) (p : ℝ × ℝ) : Prop := e.src = p ∨ e.tgt = p

/-- The edge joins the points `p` and `q`, in one of the two directions. -/
def Joins (e : Edge α) (p q : ℝ × ℝ) : Prop := (e.src = p ∧ e.tgt = q) ∨ (e.src = q ∧ e.tgt = p)

end Edge

/-- The edges at the point `p` on one side of it (`s = -1`: the left side, `s = 1`: the right
side), listed from top to bottom, carry the labels `ws`.  The list `l` holds the far end points
of these edges with their labels. -/
def IsFan {α : Type u} (edges : List (Edge α)) (p : ℝ × ℝ) (s : ℝ) (ws : List (α × ℤ)) : Prop :=
  ∃ l : List ((ℝ × ℝ) × α × ℤ),
    l.map Prod.snd = ws ∧
    l.Pairwise (fun a b => s * cross (a.1 - p) (b.1 - p) < 0) ∧
    (∀ x ∈ l, 0 < s * (x.1.1 - p.1) ∧ ∃ e ∈ edges, e.Joins p x.1 ∧ e.label = x.2) ∧
    ∀ e ∈ edges, ∀ q, e.Joins p q → 0 < s * (q.1 - p.1) → (q, e.label) ∈ l

/-- A diagram of the graphical language of autonomous categories over the signature `S`, drawn
from left to right in the rectangle `[left, right] × (bottom, top)`.

* Wires are made of straight edges, each with an object variable and a winding number `n`: an
  edge runs to the right (or straight up) if `n` is even, to the left (or straight down) if `n`
  is odd.  Along a wire the variable is constant, and `n` changes only where the wire turns
  back: up by one at a counterclockwise turn, down by one at a clockwise turn.
* A box is a point of the open rectangle with a morphism variable `f`.  The edges on its left
  carry, from top to bottom, the wire labels of `S.dom f`, those on its right the wire labels
  of `S.cod f`.
* `ins` and `outs` list, from top to bottom, the heights and labels of the end points of edges
  on the left and on the right side.  No edge at a box or at a side is vertical.
* Distinct edges meet only in common end points, no edge passes through a box, and away from
  boxes and sides an end point is the target of exactly one edge and the source of exactly one.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1

Convention: tensor products run top to bottom; duals are named as in Mathlib: the right dual `A*` has unit `I ⟶ A ⊗ A*`, the half-turn with outputs `(A, 0)` above `(A, 1)` (sources with `I ⟶ A* ⊗ A` read tensor products upwards); wires are polygonal, boxes are points; a vertical edge runs right if it points up.

The counit `A* ⊗ A ⟶ I` of the right dual is the half-turn with inputs `(A, 1)` above `(A, 0)`;
the left dual `*A`, the wire `(A, -1)`, has unit `I ⟶ *A ⊗ A` and counit `A ⊗ *A ⟶ I`. -/
structure Diagram (S : Signature.{u}) where
  /-- The left side of the rectangle. -/
  left : ℝ
  /-- The right side of the rectangle. -/
  right : ℝ
  /-- The lower side of the rectangle. -/
  bottom : ℝ
  /-- The upper side of the rectangle. -/
  top : ℝ
  /-- The edges of the wires. -/
  edges : List (Edge S.Obj)
  /-- The boxes: a point and a morphism variable. -/
  boxes : List ((ℝ × ℝ) × S.Mor)
  /-- The inputs, from top to bottom: the height and the label. -/
  ins : List (ℝ × S.Obj × ℤ)
  /-- The outputs, from top to bottom: the height and the label. -/
  outs : List (ℝ × S.Obj × ℤ)
  left_lt_right : left < right
  bottom_lt_top : bottom < top
  edges_nodup : edges.Nodup
  boxes_nodup : (boxes.map Prod.fst).Nodup
  edge_ne : ∀ e ∈ edges, e.src ≠ e.tgt
  edge_runs : ∀ e ∈ edges, Runs (e.tgt - e.src) e.num
  edge_mem : ∀ e ∈ edges, ∀ p, e.EndsAt p → left ≤ p.1 ∧ p.1 ≤ right ∧ bottom < p.2 ∧ p.2 < top
  box_mem : ∀ b ∈ boxes, left < b.1.1 ∧ b.1.1 < right ∧ bottom < b.1.2 ∧ b.1.2 < top
  planar : ∀ e ∈ edges, ∀ e' ∈ edges, e ≠ e' → ∀ p ∈ segment ℝ e.src e.tgt,
    p ∈ segment ℝ e'.src e'.tgt → e.EndsAt p ∧ e'.EndsAt p
  box_planar : ∀ b ∈ boxes, ∀ e ∈ edges, b.1 ∈ segment ℝ e.src e.tgt → e.EndsAt b.1
  joint_tgt : ∀ e ∈ edges, left < e.tgt.1 → e.tgt.1 < right → e.tgt ∉ boxes.map Prod.fst →
    ∃ e' ∈ edges, e'.src = e.tgt ∧ e'.obj = e.obj ∧
      Turn (e.tgt - e.src) e.num (e'.tgt - e'.src) e'.num
  joint_src : ∀ e ∈ edges, left < e.src.1 → e.src.1 < right → e.src ∉ boxes.map Prod.fst →
    ∃ e' ∈ edges, e'.tgt = e.src
  tgt_inj : ∀ e ∈ edges, ∀ e' ∈ edges, e.tgt = e'.tgt → e.tgt ∉ boxes.map Prod.fst → e = e'
  src_inj : ∀ e ∈ edges, ∀ e' ∈ edges, e.src = e'.src → e.src ∉ boxes.map Prod.fst → e = e'
  joint_mem : ∀ e ∈ edges, ∀ e' ∈ edges, e.tgt = e'.src → left < e.tgt.1 ∧ e.tgt.1 < right
  ins_sorted : ins.Pairwise fun a b => b.1 < a.1
  outs_sorted : outs.Pairwise fun a b => b.1 < a.1
  ins_edge : ∀ x ∈ ins, ∃ e ∈ edges, e.EndsAt (left, x.1) ∧ e.label = x.2
  outs_edge : ∀ x ∈ outs, ∃ e ∈ edges, e.EndsAt (right, x.1) ∧ e.label = x.2
  edge_ins : ∀ e ∈ edges, ∀ p, e.EndsAt p → p.1 = left →
    (p.2, e.label) ∈ ins ∧ e.src.1 ≠ e.tgt.1
  edge_outs : ∀ e ∈ edges, ∀ p, e.EndsAt p → p.1 = right →
    (p.2, e.label) ∈ outs ∧ e.src.1 ≠ e.tgt.1
  box_side : ∀ b ∈ boxes, ∀ e ∈ edges, e.EndsAt b.1 → e.src.1 ≠ e.tgt.1
  box_dom : ∀ b ∈ boxes, IsFan edges b.1 (-1) (S.dom b.2).wires
  box_cod : ∀ b ∈ boxes, IsFan edges b.1 1 (S.cod b.2).wires

namespace Diagram

variable {S : Signature.{u}}

/-- The domain of a diagram: the labels of its inputs, from top to bottom. -/
def dom (D : Diagram S) : List (S.Obj × ℤ) := D.ins.map Prod.snd

/-- The codomain of a diagram: the labels of its outputs, from top to bottom. -/
def cod (D : Diagram S) : List (S.Obj × ℤ) := D.outs.map Prod.snd

end Diagram

end Autonomous
