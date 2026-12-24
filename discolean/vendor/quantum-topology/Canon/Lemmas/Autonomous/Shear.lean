/-
Generic position of a diagram by a shear.
-/
import Canon.Autonomous.Isotopy
import Canon.Lemmas.Autonomous.Sweep.Numbers
import Canon.Lemmas.Autonomous.Hcomp
import Canon.Lemmas.Autonomous.Vcomp

/-!
# Generic position by a shear

A diagram of the graphical language of autonomous categories whose edges at the two sides are
horizontal can be moved to a generic diagram, one whose interior vertices have pairwise distinct
abscissas, without changing its sides, inputs and outputs.

The motion is a shear: for a small `δ ≥ 0` every interior vertex `(x, y)` is moved to
`(x + δ * y, y)`, and the end points on the two sides stay where they are.  The edges between
interior vertices are moved by a linear bijection of the plane of determinant one, which keeps all
incidences and the sign of every turn; an edge at a side is horizontal and is only made longer or
shorter along its line.  For small `δ` the vertices stay inside the rectangle and no edge passes
through the vertical direction, except that a vertical edge is tilted in the direction allowed by
its winding number.  Two vertices at different heights get the same abscissa for one value of `δ`
only, so all but finitely many `δ` give a generic diagram.

## Main definitions and results

* `Autonomous.Diagram.shearPt`, `Autonomous.Diagram.ShearOK`, `Autonomous.Diagram.shear`: the
  shear of a point, the smallness condition, the sheared diagram.
* `Autonomous.Diagram.ShearOK.moves`: a collared diagram moves to its small shears.
* `Autonomous.Diagram.exists_generic`: a collared diagram moves to a generic collared diagram
  with the same sides, inputs and outputs.
-/

open Filter Topology

namespace Autonomous

universe u

/-- A point of a horizontal segment of the plane, in coordinates. -/
theorem mem_segment_horizontal {a b p : ℝ × ℝ} (hy : a.2 = b.2) (hx : a.1 ≤ b.1) :
    p ∈ segment ℝ a b ↔ p.2 = a.2 ∧ a.1 ≤ p.1 ∧ p.1 ≤ b.1 := by
  constructor
  · intro hp
    obtain ⟨t, h0, h1, ex, ey⟩ := mem_segment_iff_exists.1 hp
    have k1 := mul_nonneg h0 (sub_nonneg.2 hx)
    have k2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx)
    refine ⟨by rw [ey, ← hy]; ring, by linarith, by linarith⟩
  · rintro ⟨hp2, h1, h2⟩
    rcases eq_or_lt_of_le hx with hab | hab
    · exact mem_segment_iff_exists.2 ⟨0, le_rfl, zero_le_one, by linarith, by linarith⟩
    · have hpos : 0 < b.1 - a.1 := sub_pos.2 hab
      refine mem_segment_iff_exists.2 ⟨(p.1 - a.1) / (b.1 - a.1),
        div_nonneg (sub_nonneg.2 h1) hpos.le, (div_le_one hpos).2 (by linarith), ?_, ?_⟩
      · rw [div_mul_cancel₀ _ (ne_of_gt hpos)]; ring
      · rw [← hy, sub_self, mul_zero, add_zero]; exact hp2

/-- The images of a fixed list under a family of maps that move the position of each entry
continuously and keep its label form a continuous family of lists. -/
theorem continuousFamily_map {X β ι : Type*} [TopologicalSpace X] (l : List ι) (x : ℝ → ι → X)
    (b : ι → β) (hx : ∀ a ∈ l, ContinuousOn (fun t => x t a) (Set.Icc 0 1)) :
    ContinuousFamily fun t => l.map fun a => (x t a, b a) :=
  ⟨l.length, fun t k => x t l[(k : ℕ)], fun k => b l[(k : ℕ)], fun k => hx _ (List.getElem_mem _),
    fun t _ => (List.ofFn_getElem_eq_map l fun a => (x t a, b a)).symm⟩

/-- Finitely many properties that hold eventually hold eventually together. -/
theorem eventually_forall_mem_list {ι X : Type*} {f : Filter X} {P : ι → X → Prop} (l : List ι)
    (h : ∀ i ∈ l, ∀ᶠ x in f, P i x) : ∀ᶠ x in f, ∀ i ∈ l, P i x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ _ hi => absurd hi List.not_mem_nil
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    filter_upwards [h1, h2] with x hx1 hx2 i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hx1
    · exact hx2 i hi

namespace Diagram

variable {S : Signature.{u}}

/-- A point of a diagram: an end point of an edge, or a box. -/
def IsPoint (D : Diagram S) (p : ℝ × ℝ) : Prop :=
  (∃ e ∈ D.edges, e.EndsAt p) ∨ p ∈ D.boxes.map Prod.fst

/-- The source of an edge is a point of the diagram. -/
theorem isPoint_src (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) : D.IsPoint e.src :=
  Or.inl ⟨e, he, Or.inl rfl⟩

/-- The target of an edge is a point of the diagram. -/
theorem isPoint_tgt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) : D.IsPoint e.tgt :=
  Or.inl ⟨e, he, Or.inr rfl⟩

/-- A box is a point of the diagram. -/
theorem isPoint_box (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) : D.IsPoint b.1 :=
  Or.inr (List.mem_map_of_mem hb)

/-- A point of a diagram lies on the left side, strictly between the sides, or on the right
side. -/
theorem IsPoint.cases {D : Diagram S} {p : ℝ × ℝ} (hp : D.IsPoint p) :
    p.1 = D.left ∨ (D.left < p.1 ∧ p.1 < D.right) ∨ p.1 = D.right := by
  have h : D.left ≤ p.1 ∧ p.1 ≤ D.right := by
    rcases hp with ⟨e, he, hep⟩ | hp
    · exact ⟨(D.edge_mem e he p hep).1, (D.edge_mem e he p hep).2.1⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      exact ⟨(D.box_mem b hb).1.le, (D.box_mem b hb).2.1.le⟩
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le h.2 with h2 | h2
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- The points of a diagram are the members of a list. -/
theorem isPoint_iff_mem (D : Diagram S) (p : ℝ × ℝ) :
    D.IsPoint p ↔ p ∈ D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst := by
  simp only [IsPoint, List.mem_append, List.mem_map, Edge.EndsAt]
  constructor
  · rintro (⟨e, he, h | h⟩ | h)
    · exact Or.inl (Or.inl ⟨e, he, h⟩)
    · exact Or.inl (Or.inr ⟨e, he, h⟩)
    · exact Or.inr h
  · rintro ((⟨e, he, h⟩ | ⟨e, he, h⟩) | h)
    · exact Or.inl ⟨e, he, Or.inl h⟩
    · exact Or.inl ⟨e, he, Or.inr h⟩
    · exact Or.inr h

/-- The shear by `δ` of a point: a point strictly between the two sides is moved horizontally by
`δ` times its height, and every other point stays fixed. -/
noncomputable def shearPt (D : Diagram S) (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if D.left < p.1 ∧ p.1 < D.right then (p.1 + δ * p.2, p.2) else p

/-- The shear keeps the height of a point. -/
@[simp]
theorem shearPt_snd (D : Diagram S) (δ : ℝ) (p : ℝ × ℝ) : (D.shearPt δ p).2 = p.2 := by
  unfold shearPt
  split_ifs <;> rfl

/-- The shear of a point strictly between the sides. -/
theorem shearPt_of_lt (D : Diagram S) (δ : ℝ) {p : ℝ × ℝ} (h₁ : D.left < p.1)
    (h₂ : p.1 < D.right) : D.shearPt δ p = (p.1 + δ * p.2, p.2) :=
  if_pos ⟨h₁, h₂⟩

/-- The shear fixes the points of the left side. -/
theorem shearPt_of_eq_left (D : Diagram S) (δ : ℝ) {p : ℝ × ℝ} (h : p.1 = D.left) :
    D.shearPt δ p = p :=
  if_neg fun h' => absurd h (ne_of_gt h'.1)

/-- The shear fixes the points of the right side. -/
theorem shearPt_of_eq_right (D : Diagram S) (δ : ℝ) {p : ℝ × ℝ} (h : p.1 = D.right) :
    D.shearPt δ p = p :=
  if_neg fun h' => absurd h (ne_of_lt h'.2)

/-- The shear by zero is the identity. -/
@[simp]
theorem shearPt_zero (D : Diagram S) (p : ℝ × ℝ) : D.shearPt 0 p = p := by
  unfold shearPt
  split_ifs <;> simp

/-- The shear by `δ` is small enough for the diagram `D`: `δ` is nonnegative, the points strictly
between the sides stay strictly between the sides, and the horizontal component of a non-vertical
edge outweighs `δ` times its vertical component. -/
def ShearOK (D : Diagram S) (δ : ℝ) : Prop :=
  0 ≤ δ ∧
  (∀ p, D.IsPoint p → D.left < p.1 → p.1 < D.right →
    D.left < p.1 + δ * p.2 ∧ p.1 + δ * p.2 < D.right) ∧
  ∀ e ∈ D.edges, e.src.1 ≠ e.tgt.1 → δ * |e.tgt.2 - e.src.2| < |e.tgt.1 - e.src.1|

/-- The shear by zero is small enough. -/
theorem shearOK_zero (D : Diagram S) : D.ShearOK 0 := by
  refine ⟨le_rfl, fun p _ h1 h2 => by simpa using ⟨h1, h2⟩, fun e _ h => ?_⟩
  simpa using sub_ne_zero.2 (Ne.symm h)

/-- A smaller shear is small enough as well. -/
theorem ShearOK.mono {D : Diagram S} {δ δ' : ℝ} (h : D.ShearOK δ) (h0 : 0 ≤ δ') (hle : δ' ≤ δ) :
    D.ShearOK δ' := by
  refine ⟨h0, fun p hp h1 h2 => ?_, fun e he hne => ?_⟩
  · obtain ⟨k1, k2⟩ := h.2.1 p hp h1 h2
    rcases le_total 0 p.2 with hy | hy
    · have := mul_le_mul_of_nonneg_right hle hy
      have := mul_nonneg h0 hy
      exact ⟨by linarith, by linarith⟩
    · have := mul_le_mul_of_nonpos_right hle hy
      have := mul_nonpos_of_nonneg_of_nonpos h0 hy
      exact ⟨by linarith, by linarith⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (h.2.2 e he hne)

/-- The three positions of a point of the diagram and the value of the shear in each of them. -/
theorem ShearOK.shearPt_cases {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p : ℝ × ℝ}
    (hp : D.IsPoint p) :
    (p.1 = D.left ∧ D.shearPt δ p = p) ∨
    (D.left < p.1 ∧ p.1 < D.right ∧ D.shearPt δ p = (p.1 + δ * p.2, p.2) ∧
      D.left < p.1 + δ * p.2 ∧ p.1 + δ * p.2 < D.right) ∨
    (p.1 = D.right ∧ D.shearPt δ p = p) := by
  rcases hp.cases with h1 | ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨h1, D.shearPt_of_eq_left δ h1⟩
  · exact Or.inr (Or.inl ⟨h1, h2, D.shearPt_of_lt δ h1 h2, h.2.1 p hp h1 h2⟩)
  · exact Or.inr (Or.inr ⟨h1, D.shearPt_of_eq_right δ h1⟩)

/-- The shear of a point of the diagram lies on the left side only if the point does. -/
theorem ShearOK.shearPt_fst_eq_left_iff {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p : ℝ × ℝ}
    (hp : D.IsPoint p) : (D.shearPt δ p).1 = D.left ↔ p.1 = D.left := by
  have := D.left_lt_right
  rcases h.shearPt_cases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h2]
  · rw [h3]
    exact ⟨fun k => absurd k (ne_of_gt h4), fun k => absurd k (ne_of_gt h1)⟩
  · rw [h2]

/-- The shear of a point of the diagram lies on the right side only if the point does. -/
theorem ShearOK.shearPt_fst_eq_right_iff {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p : ℝ × ℝ}
    (hp : D.IsPoint p) : (D.shearPt δ p).1 = D.right ↔ p.1 = D.right := by
  have := D.left_lt_right
  rcases h.shearPt_cases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h2]
  · rw [h3]
    exact ⟨fun k => absurd k (ne_of_lt h5), fun k => absurd k (ne_of_lt h2)⟩
  · rw [h2]

/-- The shear of a point of the diagram lies between the two sides. -/
theorem ShearOK.shearPt_fst_mem {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p : ℝ × ℝ}
    (hp : D.IsPoint p) : D.left ≤ (D.shearPt δ p).1 ∧ (D.shearPt δ p).1 ≤ D.right := by
  have := D.left_lt_right
  rcases h.shearPt_cases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h2, h1]; exact ⟨le_rfl, this.le⟩
  · rw [h3]; exact ⟨h4.le, h5.le⟩
  · rw [h2, h1]; exact ⟨this.le, le_rfl⟩

/-- The shear of a point of the diagram lies strictly between the sides only if the point
does. -/
theorem ShearOK.shearPt_fst_mem_iff {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p : ℝ × ℝ}
    (hp : D.IsPoint p) :
    (D.left < (D.shearPt δ p).1 ∧ (D.shearPt δ p).1 < D.right) ↔
      (D.left < p.1 ∧ p.1 < D.right) := by
  have := D.left_lt_right
  rcases h.shearPt_cases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h2]
  · rw [h3]; exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨h4, h5⟩⟩
  · rw [h2]

/-- The shear is injective on the points of the diagram. -/
theorem ShearOK.shearPt_inj {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p p' : ℝ × ℝ}
    (hp : D.IsPoint p) (hp' : D.IsPoint p') (heq : D.shearPt δ p = D.shearPt δ p') : p = p' := by
  have := D.left_lt_right
  rcases h.shearPt_cases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩ <;>
    rcases h.shearPt_cases hp' with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4, k5⟩ | ⟨k1, k2⟩
  · rwa [h2, k2] at heq
  · rw [h2, k3] at heq
    have := congrArg Prod.fst heq
    simp only at this
    linarith
  · rwa [h2, k2] at heq
  · rw [h3, k2] at heq
    have := congrArg Prod.fst heq
    simp only at this
    linarith
  · rw [h3, k3] at heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only at e1 e2
    rw [e2] at e1
    exact Prod.ext (by linarith) e2
  · rw [h3, k2] at heq
    have := congrArg Prod.fst heq
    simp only at this
    linarith
  · rwa [h2, k2] at heq
  · rw [h2, k3] at heq
    have := congrArg Prod.fst heq
    simp only at this
    linarith
  · rwa [h2, k2] at heq

/-- The shear keeps the order of the points of the diagram on a horizontal line. -/
theorem ShearOK.shearPt_fst_lt {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {p p' : ℝ × ℝ}
    (hp : D.IsPoint p) (hp' : D.IsPoint p') (hy : p.2 = p'.2) (hlt : p.1 < p'.1) :
    (D.shearPt δ p).1 < (D.shearPt δ p').1 := by
  have := D.left_lt_right
  rcases h.shearPt_cases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩ <;>
    rcases h.shearPt_cases hp' with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4, k5⟩ | ⟨k1, k2⟩
  · rw [h2, k2]; exact hlt
  · rw [h2, k3, h1]; exact k4
  · rw [h2, k2]; exact hlt
  · rw [h3, k2]; simp only; linarith
  · rw [h3, k3, hy]; simp only; linarith
  · rw [h3, k2, k1]; exact h5
  · rw [h2, k2]; exact hlt
  · rw [h2, k3]; simp only; linarith
  · rw [h2, k2]; exact hlt

/-- The edge with sheared end points. -/
noncomputable def shearEdge (D : Diagram S) (δ : ℝ) (e : Edge S.Obj) : Edge S.Obj :=
  (D.shearPt δ e.src, D.shearPt δ e.tgt, e.obj, e.num)

/-- The source of a sheared edge. -/
@[simp]
theorem shearEdge_src (D : Diagram S) (δ : ℝ) (e : Edge S.Obj) :
    (D.shearEdge δ e).src = D.shearPt δ e.src :=
  rfl

/-- The target of a sheared edge. -/
@[simp]
theorem shearEdge_tgt (D : Diagram S) (δ : ℝ) (e : Edge S.Obj) :
    (D.shearEdge δ e).tgt = D.shearPt δ e.tgt :=
  rfl

/-- The shear by zero does not change an edge. -/
@[simp]
theorem shearEdge_zero (D : Diagram S) (e : Edge S.Obj) : D.shearEdge 0 e = e := by
  simp [shearEdge, Edge.src, Edge.tgt, Edge.obj, Edge.num]

/-- A sheared edge ends at the shear of an end point. -/
theorem shearEdge_endsAt (D : Diagram S) (δ : ℝ) {e : Edge S.Obj} {p : ℝ × ℝ} (h : e.EndsAt p) :
    (D.shearEdge δ e).EndsAt (D.shearPt δ p) := by
  rcases h with h | h
  · exact Or.inl (congrArg (D.shearPt δ) h)
  · exact Or.inr (congrArg (D.shearPt δ) h)

/-- A sheared edge ends at the shear of a point of the diagram only if the edge ends at that
point. -/
theorem ShearOK.endsAt_of_shearEdge {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {e : Edge S.Obj}
    (he : e ∈ D.edges) {p : ℝ × ℝ} (hp : D.IsPoint p)
    (hep : (D.shearEdge δ e).EndsAt (D.shearPt δ p)) : e.EndsAt p := by
  rcases hep with k | k
  · exact Or.inl (h.shearPt_inj (D.isPoint_src he) hp k)
  · exact Or.inr (h.shearPt_inj (D.isPoint_tgt he) hp k)

/-- In a collared diagram an edge has both end points strictly between the sides, or it is
horizontal. -/
theorem IsCollared.interior_or_horizontal {D : Diagram S} (hD : D.IsCollared) {e : Edge S.Obj}
    (he : e ∈ D.edges) :
    (D.left < e.src.1 ∧ e.src.1 < D.right ∧ D.left < e.tgt.1 ∧ e.tgt.1 < D.right) ∨
      e.src.2 = e.tgt.2 := by
  rcases (D.isPoint_src he).cases with h1 | ⟨h1, h2⟩ | h1
  · exact Or.inr (hD e he (Or.inl h1))
  · rcases (D.isPoint_tgt he).cases with k1 | ⟨k1, k2⟩ | k1
    · exact Or.inr (hD e he (Or.inr (Or.inl k1)))
    · exact Or.inl ⟨h1, h2, k1, k2⟩
    · exact Or.inr (hD e he (Or.inr (Or.inr (Or.inr k1))))
  · exact Or.inr (hD e he (Or.inr (Or.inr (Or.inl h1))))

/-- The direction of a sheared edge is a positive multiple of the image of the direction of the
edge under the linear shear `(x, y) ↦ (x + δ * y, y)`. -/
theorem ShearOK.exists_dir {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e : Edge S.Obj} (he : e ∈ D.edges) {p x : ℝ × ℝ} (hj : e.Joins p x) :
    ∃ c : ℝ, 0 < c ∧
      (D.shearPt δ x).1 - (D.shearPt δ p).1 = c * ((x.1 - p.1) + δ * (x.2 - p.2)) ∧
      (D.shearPt δ x).2 - (D.shearPt δ p).2 = c * (x.2 - p.2) := by
  have key : ∃ c : ℝ, 0 < c ∧
      (D.shearPt δ e.tgt).1 - (D.shearPt δ e.src).1 =
        c * ((e.tgt.1 - e.src.1) + δ * (e.tgt.2 - e.src.2)) ∧
      (D.shearPt δ e.tgt).2 - (D.shearPt δ e.src).2 = c * (e.tgt.2 - e.src.2) := by
    rcases hD.interior_or_horizontal he with ⟨h1, h2, h3, h4⟩ | hy
    · refine ⟨1, one_pos, ?_, ?_⟩
      · rw [D.shearPt_of_lt δ h1 h2, D.shearPt_of_lt δ h3 h4]; ring
      · simp
    · have hne : e.src.1 ≠ e.tgt.1 := fun hx => D.edge_ne e he (Prod.ext hx hy)
      have hc : 0 < ((D.shearPt δ e.tgt).1 - (D.shearPt δ e.src).1) / (e.tgt.1 - e.src.1) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact div_pos (sub_pos.2 (h.shearPt_fst_lt (D.isPoint_src he) (D.isPoint_tgt he) hy hlt))
            (sub_pos.2 hlt)
        · exact div_pos_of_neg_of_neg
            (sub_neg.2 (h.shearPt_fst_lt (D.isPoint_tgt he) (D.isPoint_src he) hy.symm hlt))
            (sub_neg.2 hlt)
      refine ⟨_, hc, ?_, ?_⟩
      · rw [hy, sub_self, mul_zero, add_zero, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne))]
      · simp [hy]
  obtain ⟨c, hc, e1, e2⟩ := key
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, hc, e1, e2⟩
  · exact ⟨c, hc, by linear_combination -e1, by linear_combination -e2⟩

/-- The horizontal component of a non-vertical edge outweighs `δ` times its vertical
component. -/
theorem ShearOK.abs_lt_of_joins {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {e : Edge S.Obj}
    (he : e ∈ D.edges) {p x : ℝ × ℝ} (hj : e.Joins p x) (hne : p.1 ≠ x.1) :
    |δ * (x.2 - p.2)| < |x.1 - p.1| := by
  rw [abs_mul, abs_of_nonneg h.1]
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2.2 e he hne
  · rw [abs_sub_comm e.src.2, abs_sub_comm e.src.1]
    exact h.2.2 e he (Ne.symm hne)

/-- The horizontal component of the direction of a non-vertical edge keeps its sign under the
shear: it is multiplied by a positive number. -/
theorem ShearOK.exists_fst_sub {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e : Edge S.Obj} (he : e ∈ D.edges) {p x : ℝ × ℝ} (hj : e.Joins p x) (hne : p.1 ≠ x.1) :
    ∃ k : ℝ, 0 < k ∧ (D.shearPt δ x).1 - (D.shearPt δ p).1 = k * (x.1 - p.1) := by
  obtain ⟨c, hc, e1, -⟩ := h.exists_dir hD he hj
  have habs := abs_lt.1 (h.abs_lt_of_joins he hj hne)
  have hne' : x.1 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  refine ⟨c * ((x.1 - p.1) + δ * (x.2 - p.2)) / (x.1 - p.1), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne' with hlt | hlt
    · rw [abs_of_neg hlt] at habs
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc (by linarith)) hlt
    · rw [abs_of_pos hlt] at habs
      exact div_pos (mul_pos hc (by linarith)) hlt
  · rw [e1, div_mul_cancel₀ _ hne']

/-- A sheared edge runs in the direction prescribed by its winding number. -/
theorem ShearOK.runs {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e : Edge S.Obj} (he : e ∈ D.edges) :
    Runs (D.shearPt δ e.tgt - D.shearPt δ e.src) e.num := by
  obtain ⟨c, hc, e1, e2⟩ := h.exists_dir hD he (Or.inl ⟨rfl, rfl⟩)
  have hδ := h.1
  rcases D.edge_runs e he with ⟨hev, hf⟩ | ⟨hodd, hf⟩
  · refine Or.inl ⟨hev, ?_⟩
    unfold Forward at hf ⊢
    simp only [Prod.fst_sub, Prod.snd_sub] at hf ⊢
    rw [e1, e2]
    rcases hf with hpos | ⟨hz, hy⟩
    · have habs := abs_lt.1 (h.abs_lt_of_joins he (Or.inl ⟨rfl, rfl⟩) (by linarith))
      rw [abs_of_pos hpos] at habs
      exact Or.inl (mul_pos hc (by linarith))
    · rw [hz, zero_add]
      rcases eq_or_lt_of_le hδ with hδ0 | hδ0
      · exact Or.inr ⟨by rw [← hδ0]; ring, mul_pos hc hy⟩
      · exact Or.inl (mul_pos hc (mul_pos hδ0 hy))
  · refine Or.inr ⟨hodd, ?_⟩
    unfold Forward at hf ⊢
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at hf ⊢
    rw [e1, e2]
    rcases hf with hpos | ⟨hz, hy⟩
    · have hneg : e.tgt.1 - e.src.1 < 0 := by linarith
      have habs := abs_lt.1 (h.abs_lt_of_joins he (Or.inl ⟨rfl, rfl⟩) (by linarith))
      rw [abs_of_neg hneg] at habs
      exact Or.inl (neg_pos.2 (mul_neg_of_pos_of_neg hc (by linarith)))
    · have hz' : e.tgt.1 - e.src.1 = 0 := by linarith
      have hy' : e.tgt.2 - e.src.2 < 0 := by linarith
      rw [hz', zero_add]
      rcases eq_or_lt_of_le hδ with hδ0 | hδ0
      · exact Or.inr ⟨by rw [← hδ0]; ring, neg_pos.2 (mul_neg_of_pos_of_neg hc hy')⟩
      · exact Or.inl (neg_pos.2 (mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hδ0 hy')))

/-- The signed area spanned by the directions of two sheared edges is a positive multiple of the
signed area spanned by the directions of the edges. -/
theorem ShearOK.exists_cross {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e e' : Edge S.Obj} (he : e ∈ D.edges) (he' : e' ∈ D.edges) {p x p' x' : ℝ × ℝ}
    (hj : e.Joins p x) (hj' : e'.Joins p' x') :
    ∃ k : ℝ, 0 < k ∧
      cross (D.shearPt δ x - D.shearPt δ p) (D.shearPt δ x' - D.shearPt δ p') =
        k * cross (x - p) (x' - p') := by
  obtain ⟨c, hc, e1, e2⟩ := h.exists_dir hD he hj
  obtain ⟨c', hc', e1', e2'⟩ := h.exists_dir hD he' hj'
  refine ⟨c * c', mul_pos hc hc', ?_⟩
  unfold cross
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [e1, e2, e1', e2']
  ring

/-- The turn between two sheared edges is the turn between the edges. -/
theorem ShearOK.turn {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e e' : Edge S.Obj} (he : e ∈ D.edges) (he' : e' ∈ D.edges) {n m : ℤ}
    (ht : Turn (e.tgt - e.src) n (e'.tgt - e'.src) m) :
    Turn (D.shearPt δ e.tgt - D.shearPt δ e.src) n (D.shearPt δ e'.tgt - D.shearPt δ e'.src) m := by
  obtain ⟨k, hk, hcross⟩ := h.exists_cross hD he he' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  rcases ht with h0 | ⟨h1, hpos⟩ | ⟨h1, hneg⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨h1, by rw [hcross]; exact mul_pos hk hpos⟩)
  · exact Or.inr (Or.inr ⟨h1, by rw [hcross]; exact mul_neg_of_pos_of_neg hk hneg⟩)

/-- A non-vertical edge stays non-vertical under the shear. -/
theorem ShearOK.fst_ne {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e : Edge S.Obj} (he : e ∈ D.edges) (hne : e.src.1 ≠ e.tgt.1) :
    (D.shearPt δ e.src).1 ≠ (D.shearPt δ e.tgt).1 := by
  obtain ⟨k, hk, e1⟩ := h.exists_fst_sub hD he (Or.inl ⟨rfl, rfl⟩) hne
  intro heq
  rw [heq, sub_self] at e1
  rcases mul_eq_zero.1 e1.symm with k0 | k0
  · exact absurd k0 (ne_of_gt hk)
  · exact hne (sub_eq_zero.1 k0).symm

/-- A point of a horizontal sheared segment between two points of the diagram comes, under the
linear shear, from a point of the segment, unless it lies on a piece added at a side. -/
theorem ShearOK.mem_segment_horizontal {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {a b : ℝ × ℝ}
    (ha : D.IsPoint a) (hb : D.IsPoint b) (hy : a.2 = b.2) (hx : a.1 < b.1) {q : ℝ × ℝ}
    (hq : q ∈ segment ℝ (D.shearPt δ a) (D.shearPt δ b)) :
    (q.1 - δ * q.2, q.2) ∈ segment ℝ a b ∨ (q.1 - δ * q.2 < D.left ∧ a = (D.left, q.2)) ∨
      (D.right < q.1 - δ * q.2 ∧ b = (D.right, q.2)) := by
  have hlr := D.left_lt_right
  have hσ := h.shearPt_fst_lt ha hb hy hx
  obtain ⟨q2, q1, q1'⟩ := (Autonomous.mem_segment_horizontal (by simp [hy]) hσ.le).1 hq
  rw [shearPt_snd] at q2
  have hA : (q.1 - δ * q.2 < D.left ∧ a = (D.left, q.2)) ∨ a.1 ≤ q.1 - δ * q.2 := by
    rcases h.shearPt_cases ha with ⟨h1, h2⟩ | ⟨h1, h2, h3, -, -⟩ | ⟨h1, h2⟩
    · by_cases hlt : q.1 - δ * q.2 < D.left
      · exact Or.inl ⟨hlt, Prod.ext h1 q2.symm⟩
      · exact Or.inr (by linarith)
    · rw [h3] at q1
      simp only at q1
      rw [q2]
      exact Or.inr (by linarith)
    · rcases hb.cases with k | ⟨-, k⟩ | k <;> exact absurd hx (by linarith)
  have hB : (D.right < q.1 - δ * q.2 ∧ b = (D.right, q.2)) ∨ q.1 - δ * q.2 ≤ b.1 := by
    rcases h.shearPt_cases hb with ⟨h1, h2⟩ | ⟨h1, h2, h3, -, -⟩ | ⟨h1, h2⟩
    · rcases ha.cases with k | ⟨k, -⟩ | k <;> exact absurd hx (by linarith)
    · rw [h3] at q1'
      simp only at q1'
      rw [q2, hy]
      exact Or.inr (by linarith)
    · by_cases hlt : D.right < q.1 - δ * q.2
      · exact Or.inl ⟨hlt, Prod.ext h1 (hy ▸ q2.symm)⟩
      · exact Or.inr (by linarith)
  rcases hA with hA | hA
  · exact Or.inr (Or.inl hA)
  · rcases hB with hB | hB
    · exact Or.inr (Or.inr hB)
    · exact Or.inl ((Autonomous.mem_segment_horizontal hy hx.le).2 ⟨q2, hA, hB⟩)

/-- A point of a sheared edge comes, under the linear shear, from a point of the edge, unless it
lies on a piece added at a side, at the height of an end point of the edge on that side. -/
theorem ShearOK.mem_segment_shearEdge {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ)
    (hD : D.IsCollared) {e : Edge S.Obj} (he : e ∈ D.edges) {q : ℝ × ℝ}
    (hq : q ∈ segment ℝ (D.shearPt δ e.src) (D.shearPt δ e.tgt)) :
    (q.1 - δ * q.2, q.2) ∈ segment ℝ e.src e.tgt ∨
      (q.1 - δ * q.2 < D.left ∧ e.EndsAt (D.left, q.2)) ∨
      (D.right < q.1 - δ * q.2 ∧ e.EndsAt (D.right, q.2)) := by
  rcases hD.interior_or_horizontal he with ⟨h1, h2, h3, h4⟩ | hy
  · left
    rw [D.shearPt_of_lt δ h1 h2, D.shearPt_of_lt δ h3 h4] at hq
    obtain ⟨t, h0, ht1, ex, ey⟩ := mem_segment_iff_exists.1 hq
    simp only at ex ey
    refine mem_segment_iff_exists.2 ⟨t, h0, ht1, ?_, ey⟩
    simp only
    rw [ex, ey]
    ring
  · have hne : e.src.1 ≠ e.tgt.1 := fun hx => D.edge_ne e he (Prod.ext hx hy)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases h.mem_segment_horizontal (D.isPoint_src he) (D.isPoint_tgt he) hy hlt hq with
        k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl k
      · exact Or.inr (Or.inl ⟨k1, Or.inl k2⟩)
      · exact Or.inr (Or.inr ⟨k1, Or.inr k2⟩)
    · rw [segment_symm] at hq
      rcases h.mem_segment_horizontal (D.isPoint_tgt he) (D.isPoint_src he) hy.symm hlt hq with
        k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl (by rwa [segment_symm])
      · exact Or.inr (Or.inl ⟨k1, Or.inr k2⟩)
      · exact Or.inr (Or.inr ⟨k1, Or.inl k2⟩)

/-- Two edges that end at the same point of a side are equal. -/
theorem eq_of_endsAt_side (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) {p : ℝ × ℝ} (hp : p.1 = D.left ∨ p.1 = D.right) (h : e.EndsAt p)
    (h' : e'.EndsAt p) : e = e' := by
  have hbox : p ∉ D.boxes.map Prod.fst := by
    intro hmem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmem
    have := D.box_mem b hb
    rcases hp with hp | hp
    · exact absurd hp (ne_of_gt this.1)
    · exact absurd hp (ne_of_lt this.2.1)
  have hside : ¬ (D.left < p.1 ∧ p.1 < D.right) := by
    rintro ⟨k1, k2⟩
    rcases hp with hp | hp
    · exact absurd hp (ne_of_gt k1)
    · exact absurd hp (ne_of_lt k2)
  rcases h with h | h <;> rcases h' with h' | h'
  · exact D.src_inj e he e' he' (h.trans h'.symm) (h ▸ hbox)
  · exact absurd (h' ▸ D.joint_mem e' he' e he (h'.trans h.symm)) hside
  · exact absurd (h ▸ D.joint_mem e he e' he' (h.trans h'.symm)) hside
  · exact D.tgt_inj e he e' he' (h.trans h'.symm) (h ▸ hbox)

/-- Distinct sheared edges meet only in common end points. -/
theorem ShearOK.planar {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {e e' : Edge S.Obj} (he : e ∈ D.edges) (he' : e' ∈ D.edges) (hne : e ≠ e') {q : ℝ × ℝ}
    (hq : q ∈ segment ℝ (D.shearPt δ e.src) (D.shearPt δ e.tgt))
    (hq' : q ∈ segment ℝ (D.shearPt δ e'.src) (D.shearPt δ e'.tgt)) :
    (D.shearEdge δ e).EndsAt q ∧ (D.shearEdge δ e').EndsAt q := by
  have hlr := D.left_lt_right
  rcases h.mem_segment_shearEdge hD he hq with k | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
    rcases h.mem_segment_shearEdge hD he' hq' with k' | ⟨k1', k2'⟩ | ⟨k1', k2'⟩
  · obtain ⟨m, m'⟩ := D.planar e he e' he' hne _ k k'
    have hpP : D.IsPoint (q.1 - δ * q.2, q.2) := Or.inl ⟨e, he, m⟩
    rcases hpP.cases with s1 | ⟨s1, s2⟩ | s1
    · exact absurd (D.eq_of_endsAt_side he he' (Or.inl s1) m m') hne
    · have hσ : D.shearPt δ (q.1 - δ * q.2, q.2) = q := by
        rw [D.shearPt_of_lt δ s1 s2]
        ext <;> simp
      exact ⟨hσ ▸ D.shearEdge_endsAt δ m, hσ ▸ D.shearEdge_endsAt δ m'⟩
    · exact absurd (D.eq_of_endsAt_side he he' (Or.inr s1) m m') hne
  · exact absurd (D.left_le_of_mem_segment he k) (not_le.2 k1')
  · exact absurd (D.le_right_of_mem_segment he k) (not_le.2 k1')
  · exact absurd (D.left_le_of_mem_segment he' k') (not_le.2 k1)
  · exact absurd (D.eq_of_endsAt_side he he' (Or.inl rfl) k2 k2') hne
  · exact absurd k1 (by linarith)
  · exact absurd (D.le_right_of_mem_segment he' k') (not_le.2 k1)
  · exact absurd k1 (by linarith)
  · exact absurd (D.eq_of_endsAt_side he he' (Or.inr rfl) k2 k2') hne

/-- No sheared edge passes through a sheared box. -/
theorem ShearOK.box_planar {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) {e : Edge S.Obj} (he : e ∈ D.edges)
    (hq : D.shearPt δ b.1 ∈ segment ℝ (D.shearPt δ e.src) (D.shearPt δ e.tgt)) :
    (D.shearEdge δ e).EndsAt (D.shearPt δ b.1) := by
  have hb1 := D.box_mem b hb
  have hσ : D.shearPt δ b.1 = (b.1.1 + δ * b.1.2, b.1.2) := D.shearPt_of_lt δ hb1.1 hb1.2.1
  have hback : (((D.shearPt δ b.1).1 - δ * (D.shearPt δ b.1).2, (D.shearPt δ b.1).2) : ℝ × ℝ) =
      b.1 := by
    rw [hσ]
    ext <;> simp
  have hback1 : (D.shearPt δ b.1).1 - δ * (D.shearPt δ b.1).2 = b.1.1 := congrArg Prod.fst hback
  rcases h.mem_segment_shearEdge hD he hq with k | ⟨k1, -⟩ | ⟨k1, -⟩
  · rw [hback] at k
    exact D.shearEdge_endsAt δ (D.box_planar b hb e he k)
  · rw [hback1] at k1
    exact absurd k1 (by linarith [hb1.1])
  · rw [hback1] at k1
    exact absurd k1 (by linarith [hb1.2.1])

/-- A sheared edge joins the shears of the points that the edge joins. -/
theorem shearEdge_joins (D : Diagram S) (δ : ℝ) {e : Edge S.Obj} {p x : ℝ × ℝ}
    (h : e.Joins p x) : (D.shearEdge δ e).Joins (D.shearPt δ p) (D.shearPt δ x) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg (D.shearPt δ) h1, congrArg (D.shearPt δ) h2⟩
  · exact Or.inr ⟨congrArg (D.shearPt δ) h1, congrArg (D.shearPt δ) h2⟩

/-- The shear is injective on the edges of the diagram. -/
theorem ShearOK.shearEdge_inj {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) {e e' : Edge S.Obj}
    (he : e ∈ D.edges) (he' : e' ∈ D.edges) (heq : D.shearEdge δ e = D.shearEdge δ e') :
    e = e' := by
  have h1 : e.1 = e'.1 :=
    h.shearPt_inj (D.isPoint_src he) (D.isPoint_src he') (congrArg Edge.src heq)
  have h2 : e.2.1 = e'.2.1 :=
    h.shearPt_inj (D.isPoint_tgt he) (D.isPoint_tgt he') (congrArg Edge.tgt heq)
  have h3 := congrArg Edge.obj heq
  have h4 := congrArg Edge.num heq
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- The fan of edges at a box is carried by the shear to a fan at the sheared box, with the same
labels. -/
theorem ShearOK.isFan {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) {s : ℝ} {ws : List (S.Obj × ℤ)}
    (hf : IsFan D.edges b.1 s ws) :
    IsFan (D.edges.map (D.shearEdge δ)) (D.shearPt δ b.1) s ws := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hf
  refine ⟨l.map fun x => (D.shearPt δ x.1, x.2), ?_, ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact h1
  · rw [List.pairwise_map]
    refine h2.imp_of_mem fun {x y} hx hy hxy => ?_
    obtain ⟨-, e, he, hj, -⟩ := h3 x hx
    obtain ⟨-, e', he', hj', -⟩ := h3 y hy
    obtain ⟨k, hk, hcross⟩ := h.exists_cross hD he he' hj hj'
    rw [hcross, mul_left_comm]
    exact mul_neg_of_pos_of_neg hk hxy
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨hpos, e, he, hj, hl⟩ := h3 x hx
    have hne : b.1.1 ≠ x.1.1 := by
      intro heq
      rw [heq, sub_self, mul_zero] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨k, hk, e1⟩ := h.exists_fst_sub hD he hj hne
    refine ⟨?_, D.shearEdge δ e, List.mem_map_of_mem he, D.shearEdge_joins δ hj, hl⟩
    simp only
    rw [e1, mul_left_comm]
    exact mul_pos hk hpos
  · intro e' he' q' hj' hs'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have key : ∃ x, e.Joins b.1 x ∧ q' = D.shearPt δ x := by
      rcases hj' with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact ⟨e.tgt, Or.inl ⟨h.shearPt_inj (D.isPoint_src he) (D.isPoint_box hb) k1, rfl⟩,
          k2.symm⟩
      · exact ⟨e.src, Or.inr ⟨rfl, h.shearPt_inj (D.isPoint_tgt he) (D.isPoint_box hb) k2⟩,
          k1.symm⟩
    obtain ⟨x, hj, rfl⟩ := key
    have hends : e.EndsAt b.1 := hj.elim (fun k => Or.inl k.1) fun k => Or.inr k.2
    have hne : b.1.1 ≠ x.1 := by
      have := D.box_side b hb e he hends
      rcases hj with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rwa [k1, k2] at this
      · rw [k1, k2] at this
        exact Ne.symm this
    obtain ⟨k, hk, e1⟩ := h.exists_fst_sub hD he hj hne
    rw [e1, mul_left_comm] at hs'
    have hpos : 0 < s * (x.1 - b.1.1) := (mul_pos_iff_of_pos_left hk).1 hs'
    exact List.mem_map.2 ⟨(x, e.label), h4 e he x hj hpos, rfl⟩

/-- The sheared diagram: the end points of the edges and the boxes strictly between the two sides
are moved by the shear `(x, y) ↦ (x + δ * y, y)`, everything else is kept. -/
noncomputable def shear (D : Diagram S) (hD : D.IsCollared) (δ : ℝ) (h : D.ShearOK δ) :
    Diagram S where
  left := D.left
  right := D.right
  bottom := D.bottom
  top := D.top
  edges := D.edges.map (D.shearEdge δ)
  boxes := D.boxes.map fun b => (D.shearPt δ b.1, b.2)
  ins := D.ins
  outs := D.outs
  left_lt_right := D.left_lt_right
  bottom_lt_top := D.bottom_lt_top
  edges_nodup := D.edges_nodup.map_on fun e he e' he' heq => h.shearEdge_inj he he' heq
  boxes_nodup := by
    rw [List.map_map]
    have : (D.boxes.map (Prod.fst ∘ fun b : (ℝ × ℝ) × S.Mor => (D.shearPt δ b.1, b.2))) =
        (D.boxes.map Prod.fst).map (D.shearPt δ) := by
      rw [List.map_map]
      rfl
    rw [this]
    exact D.boxes_nodup.map_on fun p hp p' hp' heq => h.shearPt_inj (Or.inr hp) (Or.inr hp') heq
  edge_ne := fun e' he' heq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact D.edge_ne e he (h.shearPt_inj (D.isPoint_src he) (D.isPoint_tgt he) heq)
  edge_runs := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact h.runs hD he
  edge_mem := fun e' he' q hq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have key : ∀ p, e.EndsAt p → D.left ≤ (D.shearPt δ p).1 ∧ (D.shearPt δ p).1 ≤ D.right ∧
        D.bottom < (D.shearPt δ p).2 ∧ (D.shearPt δ p).2 < D.top := fun p hp => by
      have k := D.edge_mem e he p hp
      have k' := h.shearPt_fst_mem (Or.inl ⟨e, he, hp⟩)
      rw [shearPt_snd]
      exact ⟨k'.1, k'.2, k.2.2.1, k.2.2.2⟩
    rcases hq with rfl | rfl
    · exact key e.src (Or.inl rfl)
    · exact key e.tgt (Or.inr rfl)
  box_mem := fun b' hb' => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have k := D.box_mem b hb
    have k' := (h.shearPt_fst_mem_iff (D.isPoint_box hb)).2 ⟨k.1, k.2.1⟩
    simp only [shearPt_snd]
    exact ⟨k'.1, k'.2, k.2.2.1, k.2.2.2⟩
  planar := fun e₁' h₁' e₂' h₂' hne q hq hq' => by
    obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 h₁'
    obtain ⟨e₂, h₂, rfl⟩ := List.mem_map.1 h₂'
    exact h.planar hD h₁ h₂ (fun heq => hne (congrArg _ heq)) hq hq'
  box_planar := fun b' hb' e' he' hq => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact h.box_planar hD hb he hq
  joint_tgt := fun e' he' hl hr hbox => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have k := (h.shearPt_fst_mem_iff (D.isPoint_tgt he)).1 ⟨hl, hr⟩
    obtain ⟨e₁, h₁, hs, ho, ht⟩ := D.joint_tgt e he k.1 k.2
      fun hmem => hbox (List.mem_map.2 (by
        obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hmem
        exact ⟨(D.shearPt δ b.1, b.2), List.mem_map_of_mem hb, congrArg (D.shearPt δ) hbe⟩))
    exact ⟨D.shearEdge δ e₁, List.mem_map_of_mem h₁, congrArg (D.shearPt δ) hs, ho,
      h.turn hD he h₁ ht⟩
  joint_src := fun e' he' hl hr hbox => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have k := (h.shearPt_fst_mem_iff (D.isPoint_src he)).1 ⟨hl, hr⟩
    obtain ⟨e₁, h₁, hs⟩ := D.joint_src e he k.1 k.2
      fun hmem => hbox (List.mem_map.2 (by
        obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hmem
        exact ⟨(D.shearPt δ b.1, b.2), List.mem_map_of_mem hb, congrArg (D.shearPt δ) hbe⟩))
    exact ⟨D.shearEdge δ e₁, List.mem_map_of_mem h₁, congrArg (D.shearPt δ) hs⟩
  tgt_inj := fun e₁' h₁' e₂' h₂' heq hbox => by
    obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 h₁'
    obtain ⟨e₂, h₂, rfl⟩ := List.mem_map.1 h₂'
    have k := h.shearPt_inj (D.isPoint_tgt h₁) (D.isPoint_tgt h₂) heq
    exact congrArg _ (D.tgt_inj e₁ h₁ e₂ h₂ k fun hmem => hbox (List.mem_map.2 (by
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hmem
      exact ⟨(D.shearPt δ b.1, b.2), List.mem_map_of_mem hb, congrArg (D.shearPt δ) hbe⟩)))
  src_inj := fun e₁' h₁' e₂' h₂' heq hbox => by
    obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 h₁'
    obtain ⟨e₂, h₂, rfl⟩ := List.mem_map.1 h₂'
    have k := h.shearPt_inj (D.isPoint_src h₁) (D.isPoint_src h₂) heq
    exact congrArg _ (D.src_inj e₁ h₁ e₂ h₂ k fun hmem => hbox (List.mem_map.2 (by
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hmem
      exact ⟨(D.shearPt δ b.1, b.2), List.mem_map_of_mem hb, congrArg (D.shearPt δ) hbe⟩)))
  joint_mem := fun e₁' h₁' e₂' h₂' heq => by
    obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 h₁'
    obtain ⟨e₂, h₂, rfl⟩ := List.mem_map.1 h₂'
    have k := h.shearPt_inj (D.isPoint_tgt h₁) (D.isPoint_src h₂) heq
    exact (h.shearPt_fst_mem_iff (D.isPoint_tgt h₁)).2 (D.joint_mem e₁ h₁ e₂ h₂ k)
  ins_sorted := D.ins_sorted
  outs_sorted := D.outs_sorted
  ins_edge := fun x hx => by
    obtain ⟨e, he, hep, hl⟩ := D.ins_edge x hx
    refine ⟨D.shearEdge δ e, List.mem_map_of_mem he, ?_, hl⟩
    have := D.shearEdge_endsAt δ hep
    rwa [D.shearPt_of_eq_left δ rfl] at this
  outs_edge := fun x hx => by
    obtain ⟨e, he, hep, hl⟩ := D.outs_edge x hx
    refine ⟨D.shearEdge δ e, List.mem_map_of_mem he, ?_, hl⟩
    have := D.shearEdge_endsAt δ hep
    rwa [D.shearPt_of_eq_right δ rfl] at this
  edge_ins := fun e' he' q hq hql => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have key : ∀ p, e.EndsAt p → (D.shearPt δ p).1 = D.left →
        ((D.shearPt δ p).2, e.label) ∈ D.ins ∧
          (D.shearPt δ e.src).1 ≠ (D.shearPt δ e.tgt).1 := fun p hp hpl => by
      have k := D.edge_ins e he p hp ((h.shearPt_fst_eq_left_iff (Or.inl ⟨e, he, hp⟩)).1 hpl)
      rw [shearPt_snd]
      exact ⟨k.1, h.fst_ne hD he k.2⟩
    rcases hq with rfl | rfl
    · exact key e.src (Or.inl rfl) hql
    · exact key e.tgt (Or.inr rfl) hql
  edge_outs := fun e' he' q hq hqr => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have key : ∀ p, e.EndsAt p → (D.shearPt δ p).1 = D.right →
        ((D.shearPt δ p).2, e.label) ∈ D.outs ∧
          (D.shearPt δ e.src).1 ≠ (D.shearPt δ e.tgt).1 := fun p hp hpr => by
      have k := D.edge_outs e he p hp ((h.shearPt_fst_eq_right_iff (Or.inl ⟨e, he, hp⟩)).1 hpr)
      rw [shearPt_snd]
      exact ⟨k.1, h.fst_ne hD he k.2⟩
    rcases hq with rfl | rfl
    · exact key e.src (Or.inl rfl) hqr
    · exact key e.tgt (Or.inr rfl) hqr
  box_side := fun b' hb' e' he' hends => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact h.fst_ne hD he
      (D.box_side b hb e he (h.endsAt_of_shearEdge he (D.isPoint_box hb) hends))
  box_dom := fun b' hb' => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact h.isFan hD hb (D.box_dom b hb)
  box_cod := fun b' hb' => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact h.isFan hD hb (D.box_cod b hb)

/-- The sheared diagram depends only on the amount of the shear. -/
theorem shear_congr (D : Diagram S) (hD : D.IsCollared) {δ δ' : ℝ} (h : D.ShearOK δ)
    (h' : D.ShearOK δ') (hδ : δ = δ') : D.shear hD δ h = D.shear hD δ' h' := by
  subst hδ
  rfl

/-- The shear by zero gives the diagram back. -/
theorem shear_zero (D : Diagram S) (hD : D.IsCollared) (h : D.ShearOK 0) : D.shear hD 0 h = D :=
  ext_data rfl rfl rfl rfl (List.map_id'' (fun e => D.shearEdge_zero e) _)
    (List.map_id'' (fun b => by simp) _) rfl rfl

/-- The shear of a fixed point depends continuously on the amount of the shear. -/
theorem continuous_shearPt (D : Diagram S) {c : ℝ → ℝ} (hc : Continuous c) (p : ℝ × ℝ) :
    Continuous fun t => D.shearPt (c t) p := by
  by_cases hp : D.left < p.1 ∧ p.1 < D.right
  · simp only [shearPt, if_pos hp]
    fun_prop
  · simp only [shearPt, if_neg hp]
    exact continuous_const

/-- A collared diagram moves to each of its small shears. -/
theorem ShearOK.moves {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared) :
    D.Moves (D.shear hD δ h) := by
  have hc : Continuous fun t : ℝ => δ * max 0 (min t 1) := by fun_prop
  have hok : ∀ t : ℝ, D.ShearOK (δ * max 0 (min t 1)) := fun t =>
    h.mono (mul_nonneg h.1 (le_max_left _ _))
      (mul_le_of_le_one_right h.1 (max_le zero_le_one (min_le_right _ _)))
  refine ⟨fun t => D.shear hD (δ * max 0 (min t 1)) (hok t),
    PointsMove.isMotion
      ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const, ?_, ?_, ?_,
        ?_⟩, ?_, ?_⟩
  · have key : ∀ t : ℝ, ((D.shear hD (δ * max 0 (min t 1)) (hok t)).edges.map
        fun e => ((e.src, e.tgt), e.obj)) = D.edges.map fun e =>
          ((D.shearPt (δ * max 0 (min t 1)) e.src, D.shearPt (δ * max 0 (min t 1)) e.tgt),
            e.obj) := fun t => by
      simp only [shear, List.map_map]
      rfl
    simp only [key]
    exact continuousFamily_map D.edges _ _ fun e _ =>
      ((D.continuous_shearPt hc e.src).prodMk (D.continuous_shearPt hc e.tgt)).continuousOn
  · exact continuousFamily_map D.boxes (fun t b => D.shearPt (δ * max 0 (min t 1)) b.1)
      (fun b => b.2) fun b _ => (D.continuous_shearPt hc b.1).continuousOn
  · have key : D.ins = D.ins.map fun a => (a.1, a.2) := by simp
    show ContinuousFamily fun _ => D.ins
    rw [key]
    exact continuousFamily_map D.ins (fun _ a => a.1) (fun a => a.2) fun _ _ => continuousOn_const
  · have key : D.outs = D.outs.map fun a => (a.1, a.2) := by simp
    show ContinuousFamily fun _ => D.outs
    rw [key]
    exact continuousFamily_map D.outs (fun _ a => a.1) (fun a => a.2) fun _ _ => continuousOn_const
  · exact (D.shear_congr hD _ D.shearOK_zero (by simp)).trans (D.shear_zero hD _)
  · exact D.shear_congr hD _ h (by simp)

/-- A small shear of a collared diagram is collared. -/
theorem ShearOK.isCollared {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared) :
    (D.shear hD δ h).IsCollared := by
  intro e' he' hside
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  simp only [shearEdge_src, shearEdge_tgt, shearPt_snd]
  apply hD e he
  rcases hside with k | k | k | k
  · exact Or.inl ((h.shearPt_fst_eq_left_iff (D.isPoint_src he)).1 k)
  · exact Or.inr (Or.inl ((h.shearPt_fst_eq_left_iff (D.isPoint_tgt he)).1 k))
  · exact Or.inr (Or.inr (Or.inl ((h.shearPt_fst_eq_right_iff (D.isPoint_src he)).1 k)))
  · exact Or.inr (Or.inr (Or.inr ((h.shearPt_fst_eq_right_iff (D.isPoint_tgt he)).1 k)))

/-- An interior vertex of a sheared diagram is the image under the linear shear of a point of
the diagram strictly between the sides. -/
theorem ShearOK.exists_of_mem_vertices {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ)
    (hD : D.IsCollared) {q : ℝ × ℝ} (hq : q ∈ (D.shear hD δ h).vertices) :
    ∃ p, D.IsPoint p ∧ q = (p.1 + δ * p.2, p.2) := by
  obtain ⟨hl, hr, hq⟩ := hq
  have key : ∀ p, D.IsPoint p → D.shearPt δ p = q → ∃ p, D.IsPoint p ∧ q = (p.1 + δ * p.2, p.2) :=
    fun p hp hpq => by
      have k := (h.shearPt_fst_mem_iff hp).1 (hpq ▸ ⟨hl, hr⟩)
      exact ⟨p, hp, hpq ▸ D.shearPt_of_lt δ k.1 k.2⟩
  rcases hq with ⟨e', he', hends⟩ | hq
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rcases hends with k | k
    · exact key e.src (D.isPoint_src he) k
    · exact key e.tgt (D.isPoint_tgt he) k
  · obtain ⟨b', hb', hb'q⟩ := List.mem_map.1 hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact key b.1 (D.isPoint_box hb) hb'q

/-- A small shear that gives distinct abscissas to the points at distinct heights yields a generic
diagram. -/
theorem ShearOK.isGeneric {D : Diagram S} {δ : ℝ} (h : D.ShearOK δ) (hD : D.IsCollared)
    (hg : ∀ p, D.IsPoint p → ∀ p', D.IsPoint p' → p.2 ≠ p'.2 →
      p.1 + δ * p.2 ≠ p'.1 + δ * p'.2) :
    (D.shear hD δ h).IsGeneric := by
  intro q hq q' hq' heq
  obtain ⟨p, hp, rfl⟩ := h.exists_of_mem_vertices hD hq
  obtain ⟨p', hp', rfl⟩ := h.exists_of_mem_vertices hD hq'
  simp only at heq
  by_cases hy : p.2 = p'.2
  · rw [hy] at heq ⊢
    rw [add_right_cancel heq]
  · exact absurd heq (hg p hp p' hp' hy)

/-- Every sufficiently small positive shear is small enough for a given diagram. -/
theorem eventually_shearOK (D : Diagram S) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), D.ShearOK δ := by
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ using le_of_lt hδ
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ p ∈ D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst,
        D.left < p.1 → p.1 < D.right → D.left < p.1 + δ * p.2 ∧ p.1 + δ * p.2 < D.right := by
    refine eventually_forall_mem_list _ fun p _ => ?_
    by_cases hp : D.left < p.1 ∧ p.1 < D.right
    · have hcont : Tendsto (fun δ : ℝ => p.1 + δ * p.2) (𝓝 0) (𝓝 p.1) := by
        have : Continuous fun δ : ℝ => p.1 + δ * p.2 := by fun_prop
        simpa using this.tendsto 0
      exact ((hcont.eventually (Ioo_mem_nhds hp.1 hp.2)).filter_mono nhdsWithin_le_nhds).mono
        fun δ hδ _ _ => hδ
    · exact Eventually.of_forall fun δ k1 k2 => absurd ⟨k1, k2⟩ hp
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ D.edges, e.src.1 ≠ e.tgt.1 →
      δ * |e.tgt.2 - e.src.2| < |e.tgt.1 - e.src.1| := by
    refine eventually_forall_mem_list _ fun e _ => ?_
    by_cases hne : e.src.1 ≠ e.tgt.1
    · have hpos : 0 < |e.tgt.1 - e.src.1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
      have hcont : Tendsto (fun δ : ℝ => δ * |e.tgt.2 - e.src.2|) (𝓝 0) (𝓝 0) := by
        have : Continuous fun δ : ℝ => δ * |e.tgt.2 - e.src.2| := by fun_prop
        simpa using this.tendsto 0
      exact ((hcont.eventually (Iio_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds).mono
        fun δ hδ _ => hδ
    · exact Eventually.of_forall fun δ k => absurd k hne
  filter_upwards [h0, h1, h2] with δ k0 k1 k2
  exact ⟨k0, fun p hp => k1 p ((D.isPoint_iff_mem p).1 hp), k2⟩

/-- Every sufficiently small positive shear gives distinct abscissas to the points of a diagram at
distinct heights. -/
theorem eventually_shear_fst_ne (D : Diagram S) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ p, D.IsPoint p → ∀ p', D.IsPoint p' → p.2 ≠ p'.2 → p.1 + δ * p.2 ≠ p'.1 + δ * p'.2 := by
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ p ∈ D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst,
      ∀ p' ∈ D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst,
        p.2 ≠ p'.2 → p.1 + δ * p.2 ≠ p'.1 + δ * p'.2 := by
    refine eventually_forall_mem_list _ fun p _ => eventually_forall_mem_list _ fun p' _ => ?_
    by_cases hy : p.2 = p'.2
    · exact Eventually.of_forall fun δ k => absurd hy k
    · have hne : p.2 - p'.2 ≠ 0 := sub_ne_zero.2 hy
      have hbad : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≠ (p'.1 - p.1) / (p.2 - p'.2) := by
        by_cases hc : (p'.1 - p.1) / (p.2 - p'.2) = 0
        · rw [hc]
          filter_upwards [self_mem_nhdsWithin] with δ hδ using ne_of_gt hδ
        · exact eventually_ne_nhdsWithin (Ne.symm hc)
      filter_upwards [hbad] with δ hδ _ heq
      apply hδ
      rw [eq_div_iff hne]
      linear_combination heq
  filter_upwards [key] with δ k p hp p' hp'
  exact k p ((D.isPoint_iff_mem p).1 hp) p' ((D.isPoint_iff_mem p').1 hp')

/-- A diagram with horizontal edges at its sides can be moved to a generic one, with the same
sides, inputs and outputs. -/
theorem exists_generic (D : Diagram S) (hD : D.IsCollared) :
    ∃ D' : Diagram S, D.Moves D' ∧ D'.IsGeneric ∧ D'.IsCollared ∧ D'.left = D.left ∧
      D'.right = D.right ∧ D'.ins = D.ins ∧ D'.outs = D.outs := by
  obtain ⟨δ, h, hg⟩ := (D.eventually_shearOK.and D.eventually_shear_fst_ne).exists
  exact ⟨D.shear hD δ h, h.moves hD, h.isGeneric hD hg, h.isCollared hD, rfl, rfl, rfl, rfl⟩

end Diagram

end Autonomous
