/-
The word read off a polygonal diagram by a sweeping line.
-/
import Canon.Autonomous.Diagram
import Canon.Lemmas.Autonomous.WordFree
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sweep of a diagram

A line sweeps the plane from left to right.  Each time it passes a box or a point where a wire
turns back, the wires that it meets above that point are counted and a slab is recorded: the
generator of the point (a box, a cup or a cap) between the wires above it and the wires below
it.  The list of these slabs is the sweep of the diagram, a word of the word category of the
signature.

The sweep lines may be tilted: for a real number `δ` they are the lines `x + δ * y = c`, and
points on one line are passed from bottom to top.  The sweep of a diagram (`Diagram.sweep`) uses
vertical lines, `δ = 0`; the tilted sweeps serve to compare the sweeps of nearby diagrams.
-/

namespace Autonomous

universe u

open WordCat

/-- The level of a point of the plane for the tilt `δ`: the sweep lines are the lines
`x + δ * y = c`. -/
def lev (δ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + δ * p.2

/-- The order in which a line of tilt `δ` sweeping the plane passes the points: by level, and
from bottom to top on one line. -/
def Before (δ : ℝ) (p q : ℝ × ℝ) : Prop := lev δ p < lev δ q ∨ (lev δ p = lev δ q ∧ p.2 < q.2)

/-- For vertical sweep lines the level is the abscissa. -/
theorem lev_zero (p : ℝ × ℝ) : lev 0 p = p.1 := by simp [lev]

/-- The level is additive. -/
theorem lev_sub (δ : ℝ) (p q : ℝ × ℝ) : lev δ (p - q) = lev δ p - lev δ q := by
  simp [lev]; ring

/-- For vertical sweep lines the sweep order is the lexicographic order. -/
theorem before_zero {p q : ℝ × ℝ} : Before 0 p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  simp [Before, lev]

/-- No point is passed before itself. -/
theorem Before.irrefl (δ : ℝ) (p : ℝ × ℝ) : ¬ Before δ p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- The sweep order is transitive. -/
theorem Before.trans {δ : ℝ} {p q r : ℝ × ℝ} (h : Before δ p q) (h' : Before δ q r) :
    Before δ p r := by
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h3, h4⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h3 ▸ h)
  · exact Or.inl (h1 ▸ h')
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

/-- The sweep order is asymmetric. -/
theorem Before.asymm {δ : ℝ} {p q : ℝ × ℝ} (h : Before δ p q) : ¬ Before δ q p :=
  fun h' => Before.irrefl δ p (h.trans h')

/-- Two distinct points are passed one before the other. -/
theorem before_trichotomy (δ : ℝ) (p q : ℝ × ℝ) : Before δ p q ∨ p = q ∨ Before δ q p := by
  rcases lt_trichotomy (lev δ p) (lev δ q) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.2 q.2 with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · refine Or.inr (Or.inl (Prod.ext ?_ h'))
      simp only [lev, h'] at h
      linarith
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- A point that is not passed after another one is passed before it or equals it. -/
theorem before_or_eq_of_not_before {δ : ℝ} {p q : ℝ × ℝ} (h : ¬ Before δ q p) :
    Before δ p q ∨ p = q := by
  rcases before_trichotomy δ p q with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact (h h').elim

namespace Edge

variable {α : Type u}

/-- The edge passes above the point `p`: the sweep line through `p` meets the edge, one end of
the edge being passed before `p` and the other after `p`, at a point above `p`; that is, `p`
lies on the right of the edge directed from its first end to its second end. -/
def PassesAbove (δ : ℝ) (e : Edge α) (p : ℝ × ℝ) : Prop :=
  (Before δ e.src p ∧ Before δ p e.tgt ∧ cross (e.tgt - e.src) (p - e.src) < 0) ∨
  (Before δ e.tgt p ∧ Before δ p e.src ∧ cross (e.src - e.tgt) (p - e.tgt) < 0)

end Edge

open Classical in
/-- The number of edges of the list that pass above the point `p`. -/
noncomputable def above {α : Type u} (δ : ℝ) (es : List (Edge α)) (p : ℝ × ℝ) : ℕ :=
  es.countP fun e => e.PassesAbove δ p

variable {S : Signature.{u}}

open Classical in
/-- The generator of the word category at the point `p` of a configuration with edges `es`,
winding numbers `ν` and boxes `bs`: the morphism variable of a box at `p`; otherwise, when the
edge that ends at `p` and the edge that starts at `p` have different winding numbers, a cap if
the first one is even (both edges lie before `p`) and a cup if it is odd (both lie after `p`),
on the strand of the smaller winding number; nothing at any other point. -/
noncomputable def genAt (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) (p : ℝ × ℝ) : Option (Gen S.wordSig) :=
  match bs.find? fun b => b.1 = p with
  | some b => some (Gen.box b.2)
  | none =>
    match es.find? fun e => e.tgt = p, es.find? fun e => e.src = p with
    | some e, some e' =>
      if ν e = ν e' then none
      else if Even (ν e) then some (Gen.cap (e.obj, min (ν e) (ν e')))
      else some (Gen.cup (e.obj, min (ν e) (ν e')))
    | _, _ => none

open Classical in
/-- The events of a configuration: the points that carry a generator, in the order in which
the sweep line of tilt `δ` passes them. -/
noncomputable def events (δ : ℝ) (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) : List (ℝ × ℝ) :=
  (((bs.map Prod.fst ++ es.map Edge.tgt).filter fun p =>
    (genAt ν es bs p).isSome).dedup).insertionSort fun p q => ¬ Before δ q p

/-- The skeleton of the sweep: for each event, in order, the number of edges that pass above
it and its generator. -/
noncomputable def skel (δ : ℝ) (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) : List (ℕ × Gen S.wordSig) :=
  (events δ ν es bs).filterMap fun p => (genAt ν es bs p).map fun g => (above δ es p, g)

namespace WordCat

variable {T : Sig.{u}}

/-- The word of slabs with the given positions and generators that starts at the list `X`: a
pair `(k, g)` gives the slab of `g` with the first `k` strands of the current list on its left
and the strands after the inputs of `g` on its right. -/
def foldWord : List T.Label → List (ℕ × Gen T) → List (Slab T)
  | _, [] => []
  | X, (k, g) :: l =>
    ⟨X.take k, g, X.drop (k + g.dom.length)⟩ ::
      foldWord (X.take k ++ (g.cod ++ X.drop (k + g.dom.length))) l

/-- The list of strands reached from the list `X` after the slabs with the given positions and
generators. -/
def foldState : List T.Label → List (ℕ × Gen T) → List T.Label
  | X, [] => X
  | X, (k, g) :: l => foldState (X.take k ++ (g.cod ++ X.drop (k + g.dom.length))) l

end WordCat

/-- The sweep at tilt `δ` of a configuration with edges `es`, winding numbers `ν`, boxes `bs`
and input strands `X`: the word of the slabs of its events. -/
noncomputable def sweepAt (δ : ℝ) (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) (X : List (S.Obj × ℤ)) : List (Slab S.wordSig) :=
  foldWord X (skel δ ν es bs)

namespace Diagram

/-- The number of edges of the diagram that pass above the point `p`, for vertical sweep
lines. -/
noncomputable def above (D : Diagram S) (p : ℝ × ℝ) : ℕ := Autonomous.above 0 D.edges p

/-- The generator of the diagram at the point `p`: a box, a cup, a cap, or nothing. -/
noncomputable def genAt (D : Diagram S) (p : ℝ × ℝ) : Option (Gen S.wordSig) :=
  Autonomous.genAt Edge.num D.edges D.boxes p

/-- The events of the diagram: its boxes and turning points, from left to right, and from
bottom to top on a vertical line. -/
noncomputable def events (D : Diagram S) : List (ℝ × ℝ) :=
  Autonomous.events 0 Edge.num D.edges D.boxes

/-- The sweep of a diagram: the word of the slabs of its boxes and turning points, read by a
vertical line that sweeps the diagram from left to right. -/
noncomputable def sweep (D : Diagram S) : List (Slab S.wordSig) :=
  sweepAt 0 Edge.num D.edges D.boxes D.dom

end Diagram

end Autonomous
