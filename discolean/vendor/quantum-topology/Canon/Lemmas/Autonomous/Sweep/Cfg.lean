/-
Configurations of polygonal wires and boxes, swept by tilted lines.
-/
import Canon.Lemmas.Autonomous.Sweep.Defs
import Canon.Autonomous.Isotopy

/-!
# Configurations

To compare the sweeps of two diagrams that are joined by a motion, the vertices are moved one
at a time and the sweep lines are tilted.  The intermediate pictures are not diagrams: their
inputs do not lie on a vertical line, and their winding numbers are counted with respect to the
tilted direction.  A configuration (`Cfg`) is a list of edges and of boxes with a list of input
points and of output points; `Cfg.Valid δ ν` says that it satisfies the laws of a diagram with
respect to the sweep lines of tilt `δ`, the winding number of an edge `e` being `ν e`.

The file only contains the definitions; `Diagram.cfg` is the configuration of a diagram.
-/

namespace Autonomous

universe u

open WordCat

/-- A vector runs forward with respect to the sweep lines of tilt `δ`: it points to a higher
level, or upwards along a sweep line. -/
def Fwd (δ : ℝ) (v : ℝ × ℝ) : Prop := 0 < lev δ v ∨ (lev δ v = 0 ∧ 0 < v.2)

/-- The direction `v` of a piece of wire agrees with the winding number `n`, counted with respect
to the sweep lines of tilt `δ`. -/
def RunsAt (δ : ℝ) (v : ℝ × ℝ) (n : ℤ) : Prop := (Even n ∧ Fwd δ v) ∨ (Odd n ∧ Fwd δ (-v))

open Classical in
/-- The change of the winding number of a piece of wire with direction `v` when the tilt of
the sweep lines changes from `δ₀` to `δ`: the number goes up by one when the direction is passed
by the sweep direction turning clockwise (`δ < δ₀`), and down by one when it turns
counterclockwise. -/
noncomputable def corr (δ₀ δ : ℝ) (v : ℝ × ℝ) : ℤ :=
  if (Fwd δ₀ v ↔ Fwd δ v) then 0 else if δ < δ₀ then 1 else -1

/-- The edges at the point `p` on one side of it (`s = -1`: before `p`, `s = 1`: after `p`, for
the sweep lines of tilt `δ`), listed from top to bottom, carry the labels `ws`, the winding
number of an edge `e` being `ν e`. -/
def IsFanAt {α : Type u} (δ : ℝ) (ν : Edge α → ℤ) (edges : List (Edge α)) (p : ℝ × ℝ) (s : ℝ)
    (ws : List (α × ℤ)) : Prop :=
  ∃ l : List ((ℝ × ℝ) × α × ℤ),
    l.map Prod.snd = ws ∧
    l.Pairwise (fun a b => s * cross (a.1 - p) (b.1 - p) < 0) ∧
    (∀ x ∈ l, 0 < s * lev δ (x.1 - p) ∧ ∃ e ∈ edges, e.Joins p x.1 ∧ (e.obj, ν e) = x.2) ∧
    ∀ e ∈ edges, ∀ q, e.Joins p q → 0 < s * lev δ (q - p) → (q, (e.obj, ν e)) ∈ l

namespace Edge

variable {α : Type u}

/-- The edge with its two end points moved by the map `φ`. -/
def map (φ : ℝ × ℝ → ℝ × ℝ) (e : Edge α) : Edge α := (φ e.src, φ e.tgt, e.obj, e.num)

/-- The edge with the winding number `ν e`. -/
def setNum (ν : Edge α → ℤ) (e : Edge α) : Edge α := (e.src, e.tgt, e.obj, ν e)

/-- The edge without its winding number. -/
def shape (e : Edge α) : (ℝ × ℝ) × (ℝ × ℝ) × α := (e.src, e.tgt, e.obj)

/-- The sweep line through `p` meets the edge: one end of the edge is passed before `p` and the
other after `p`. -/
def Spans (δ : ℝ) (e : Edge α) (p : ℝ × ℝ) : Prop :=
  (Before δ e.src p ∧ Before δ p e.tgt) ∨ (Before δ e.tgt p ∧ Before δ p e.src)

/-- The winding number of the edge with respect to the sweep lines of tilt `δ`, when its own
number is counted with respect to those of tilt `δ₀`. -/
noncomputable def numAt (δ₀ δ : ℝ) (e : Edge α) : ℤ := e.num + corr δ₀ δ (e.tgt - e.src)

end Edge

/-- A configuration: edges, boxes, and the input and output points with their labels, listed
from top to bottom. -/
structure Cfg (S : Signature.{u}) where
  /-- The edges of the wires. -/
  edges : List (Edge S.Obj)
  /-- The boxes: a point and a morphism variable. -/
  boxes : List ((ℝ × ℝ) × S.Mor)
  /-- The input points with their labels, from top to bottom. -/
  ins : List ((ℝ × ℝ) × S.Obj × ℤ)
  /-- The output points with their labels, from top to bottom. -/
  outs : List ((ℝ × ℝ) × S.Obj × ℤ)

namespace Cfg

variable {S : Signature.{u}}

/-- The labels of the inputs, from top to bottom. -/
def dom (C : Cfg S) : List (S.Obj × ℤ) := C.ins.map Prod.snd

/-- The labels of the outputs, from top to bottom. -/
def cod (C : Cfg S) : List (S.Obj × ℤ) := C.outs.map Prod.snd

/-- The point `p` is a box. -/
def IsBox (C : Cfg S) (p : ℝ × ℝ) : Prop := p ∈ C.boxes.map Prod.fst

/-- The point `p` is an input point. -/
def IsIn (C : Cfg S) (p : ℝ × ℝ) : Prop := p ∈ C.ins.map Prod.fst

/-- The point `p` is an output point. -/
def IsOut (C : Cfg S) (p : ℝ × ℝ) : Prop := p ∈ C.outs.map Prod.fst

/-- The point `p` is a vertex: an end point of an edge or a box. -/
def IsVertex (C : Cfg S) (p : ℝ × ℝ) : Prop := (∃ e ∈ C.edges, e.EndsAt p) ∨ C.IsBox p

/-- The point `p` is an inner vertex: a vertex that is neither an input nor an output point. -/
def IsInner (C : Cfg S) (p : ℝ × ℝ) : Prop := C.IsVertex p ∧ ¬ C.IsIn p ∧ ¬ C.IsOut p

/-- The configuration satisfies the laws of a diagram with respect to the sweep lines of tilt
`δ`, the winding number of an edge `e` being `ν e`: the laws of `Diagram` on the edges, the
joints and the boxes, with `Fwd δ` in place of `Forward`; the input points are passed before
all other vertices and the output points after all other vertices; and the inputs (and the
outputs) are listed from top to bottom, in the sense that of two of them the later one lies on
the right of the edge of the earlier one and the earlier one on the left of the edge of the
later one. -/
structure Valid (δ : ℝ) (ν : Edge S.Obj → ℤ) (C : Cfg S) : Prop where
  edges_nodup : C.edges.Nodup
  boxes_nodup : (C.boxes.map Prod.fst).Nodup
  runs : ∀ e ∈ C.edges, RunsAt δ (e.tgt - e.src) (ν e)
  planar : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, e ≠ e' → ∀ p ∈ segment ℝ e.src e.tgt,
    p ∈ segment ℝ e'.src e'.tgt → e.EndsAt p ∧ e'.EndsAt p
  box_planar : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, b.1 ∈ segment ℝ e.src e.tgt → e.EndsAt b.1
  joint_tgt : ∀ e ∈ C.edges, ¬ C.IsBox e.tgt → ¬ C.IsIn e.tgt → ¬ C.IsOut e.tgt →
    ∃ e' ∈ C.edges, e'.src = e.tgt ∧ e'.obj = e.obj ∧
      Turn (e.tgt - e.src) (ν e) (e'.tgt - e'.src) (ν e')
  joint_src : ∀ e ∈ C.edges, ¬ C.IsBox e.src → ¬ C.IsIn e.src → ¬ C.IsOut e.src →
    ∃ e' ∈ C.edges, e'.tgt = e.src
  tgt_inj : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, e.tgt = e'.tgt → ¬ C.IsBox e.tgt → e = e'
  src_inj : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, e.src = e'.src → ¬ C.IsBox e.src → e = e'
  joint_inner : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, e.tgt = e'.src → ¬ C.IsIn e.tgt ∧ ¬ C.IsOut e.tgt
  box_inner : ∀ b ∈ C.boxes, ¬ C.IsIn b.1 ∧ ¬ C.IsOut b.1
  ins_edge : ∀ x ∈ C.ins, ∃ e ∈ C.edges, e.EndsAt x.1 ∧ (e.obj, ν e) = x.2
  outs_edge : ∀ x ∈ C.outs, ∃ e ∈ C.edges, e.EndsAt x.1 ∧ (e.obj, ν e) = x.2
  edge_ins : ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsIn p → (p, (e.obj, ν e)) ∈ C.ins
  edge_outs : ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsOut p → (p, (e.obj, ν e)) ∈ C.outs
  ins_before : ∀ x ∈ C.ins, ∀ q, C.IsVertex q → ¬ C.IsIn q → lev δ x.1 < lev δ q
  outs_after : ∀ x ∈ C.outs, ∀ q, C.IsVertex q → ¬ C.IsOut q → lev δ q < lev δ x.1
  ins_order : C.ins.Pairwise fun a b => ∀ a' b', (∃ e ∈ C.edges, e.Joins a.1 a') →
    (∃ e ∈ C.edges, e.Joins b.1 b') →
      cross (a' - a.1) (b.1 - a.1) < 0 ∧ 0 < cross (b' - b.1) (a.1 - b.1)
  outs_order : C.outs.Pairwise fun a b => ∀ a' b', (∃ e ∈ C.edges, e.Joins a.1 a') →
    (∃ e ∈ C.edges, e.Joins b.1 b') →
      cross (a.1 - a') (b.1 - a') < 0 ∧ 0 < cross (b.1 - b') (a.1 - b')
  box_side : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, e.EndsAt b.1 → lev δ (e.tgt - e.src) ≠ 0
  box_dom : ∀ b ∈ C.boxes, IsFanAt δ ν C.edges b.1 (-1) (S.dom b.2).wires
  box_cod : ∀ b ∈ C.boxes, IsFanAt δ ν C.edges b.1 1 (S.cod b.2).wires

/-- The tilt `δ` is generic for the configuration: no two inner vertices lie on one sweep
line. -/
def Generic (δ : ℝ) (C : Cfg S) : Prop :=
  ∀ p q, C.IsInner p → C.IsInner q → lev δ p = lev δ q → p = q

/-- At most one pair of inner vertices of the configuration lies on one sweep line of
tilt `δ`. -/
def SimpleTies (δ : ℝ) (C : Cfg S) : Prop :=
  ∀ p q p' q', C.IsInner p → C.IsInner q → C.IsInner p' → C.IsInner q' → p ≠ q → p' ≠ q' →
    lev δ p = lev δ q → lev δ p' = lev δ q' → (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)

/-- The configuration, whose winding numbers are counted with respect to the sweep lines of
tilt `δ₀`, is valid for every tilt between `0` and `δ₀`, with the winding numbers counted
accordingly. -/
def Robust (δ₀ : ℝ) (C : Cfg S) : Prop :=
  ∀ δ ∈ Set.uIcc 0 δ₀, C.Valid δ (Edge.numAt δ₀ δ)

/-- The configuration with all points moved by the map `φ`. -/
def map (φ : ℝ × ℝ → ℝ × ℝ) (C : Cfg S) : Cfg S where
  edges := C.edges.map (Edge.map φ)
  boxes := C.boxes.map (Prod.map φ id)
  ins := C.ins.map (Prod.map φ id)
  outs := C.outs.map (Prod.map φ id)

/-- Two configurations agree except for the winding numbers of their edges. -/
def SameShape (C C' : Cfg S) : Prop :=
  C.edges.map Edge.shape = C'.edges.map Edge.shape ∧ C.boxes = C'.boxes ∧ C.ins = C'.ins ∧
    C.outs = C'.outs

end Cfg

/-- The maps of the plane that are uniformly close to the identity. -/
def nearId : Filter (ℝ × ℝ → ℝ × ℝ) :=
  ⨅ ε ∈ Set.Ioi (0 : ℝ), Filter.principal {φ | ∀ p, dist (φ p) p < ε}

variable {S : Signature.{u}}

/-- The skeleton of the sweep along a list of points: for each point of the list that carries a
generator, the number of edges that pass above it and the generator. -/
noncomputable def skelOf (δ : ℝ) (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) (l : List (ℝ × ℝ)) : List (ℕ × Gen S.wordSig) :=
  l.filterMap fun p => (genAt ν es bs p).map fun g => (above δ es p, g)

namespace WordCat

variable {T : Sig.{u}}

/-- Two words of slabs are paths from `X` to `Y` and have the same class in the word
category. -/
def Eqv (X Y : List T.Label) (w w' : List (Slab T)) : Prop :=
  ∃ (h : IsPath X w Y) (h' : IsPath X w' Y),
    homMk (⟨w, h⟩ : Word (Obj.mk X) (Obj.mk Y)) = homMk ⟨w', h'⟩

end WordCat

namespace Diagram

/-- The configuration of a diagram: its edges and boxes, with its inputs on the left side and
its outputs on the right side. -/
def cfg (D : Diagram S) : Cfg S where
  edges := D.edges
  boxes := D.boxes
  ins := D.ins.map fun x => ((D.left, x.1), x.2)
  outs := D.outs.map fun x => ((D.right, x.1), x.2)

end Diagram

end Autonomous
