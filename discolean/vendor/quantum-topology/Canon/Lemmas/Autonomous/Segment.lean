/-
Segments of the plane: numerical criteria for two segments to be disjoint or to meet in an end
point.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Segments of the plane

Points of a segment in coordinates, the sign of an affine function along a segment, and criteria
in terms of signed areas for two segments to meet only in common end points.  These serve to
check that explicit polygonal diagrams are planar.
-/

namespace Autonomous

/-- A point of a segment of the plane, in coordinates. -/
theorem mem_segment_iff_exists {a b p : ℝ × ℝ} :
    p ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p.1 = a.1 + t * (b.1 - a.1) ∧ p.2 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨t, h0, h1, ?_, ?_⟩ <;> simp <;> ring
  · rintro ⟨t, h0, h1, hx, hy⟩
    refine ⟨t, ⟨h0, h1⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [hx]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hy]; ring

/-- An affine function that is nonpositive at both ends of a segment is nonpositive on it. -/
theorem affine_nonpos_of_mem_segment {a b p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (α β γ : ℝ)
    (ha : α * a.1 + β * a.2 + γ ≤ 0) (hb : α * b.1 + β * b.2 + γ ≤ 0) :
    α * p.1 + β * p.2 + γ ≤ 0 := by
  obtain ⟨t, h0, h1, hx, hy⟩ := mem_segment_iff_exists.1 hp
  rw [hx, hy]
  have h2 : α * (a.1 + t * (b.1 - a.1)) + β * (a.2 + t * (b.2 - a.2)) + γ =
      (1 - t) * (α * a.1 + β * a.2 + γ) + t * (α * b.1 + β * b.2 + γ) := by ring
  rw [h2]
  have h3 : (1 - t) * (α * a.1 + β * a.2 + γ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
  have h4 : t * (α * b.1 + β * b.2 + γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hb
  linarith

/-- An affine function that is positive at both ends of a segment is positive on it. -/
theorem affine_pos_of_mem_segment {a b p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (α β γ : ℝ)
    (ha : 0 < α * a.1 + β * a.2 + γ) (hb : 0 < α * b.1 + β * b.2 + γ) :
    0 < α * p.1 + β * p.2 + γ := by
  obtain ⟨t, h0, h1, hx, hy⟩ := mem_segment_iff_exists.1 hp
  rw [hx, hy]
  have h2 : α * (a.1 + t * (b.1 - a.1)) + β * (a.2 + t * (b.2 - a.2)) + γ =
      (1 - t) * (α * a.1 + β * a.2 + γ) + t * (α * b.1 + β * b.2 + γ) := by ring
  rw [h2]
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simpa using ha
  · have h3 : 0 ≤ (1 - t) * (α * a.1 + β * a.2 + γ) := mul_nonneg (by linarith) ha.le
    have h4 : 0 < t * (α * b.1 + β * b.2 + γ) := mul_pos h0' hb
    linarith

/-- Two segments of the plane that lie on the two sides of a line are disjoint. -/
theorem segment_disjoint_of_separated {a b c d : ℝ × ℝ} (α β γ : ℝ)
    (ha : α * a.1 + β * a.2 + γ ≤ 0) (hb : α * b.1 + β * b.2 + γ ≤ 0)
    (hc : 0 < α * c.1 + β * c.2 + γ) (hd : 0 < α * d.1 + β * d.2 + γ)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (hp' : p ∈ segment ℝ c d) : False := by
  have h1 := affine_nonpos_of_mem_segment hp α β γ ha hb
  have h2 := affine_pos_of_mem_segment hp' α β γ hc hd
  linarith

/-- Two segments of the plane with the common end `a` that lie on the two sides of a line
through `a`, the second one touching the line only at `a`, meet only at `a`. -/
theorem eq_of_mem_segment_of_separated {a b c : ℝ × ℝ} (α β γ : ℝ)
    (ha : α * a.1 + β * a.2 + γ = 0) (hb : α * b.1 + β * b.2 + γ ≤ 0)
    (hc : 0 < α * c.1 + β * c.2 + γ)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (hp' : p ∈ segment ℝ a c) : p = a := by
  have h1 := affine_nonpos_of_mem_segment hp α β γ ha.le hb
  obtain ⟨t, h0, h1', hx, hy⟩ := mem_segment_iff_exists.1 hp'
  have h2 : α * p.1 + β * p.2 + γ = t * (α * c.1 + β * c.2 + γ) := by
    rw [hx, hy]
    have : α * (a.1 + t * (c.1 - a.1)) + β * (a.2 + t * (c.2 - a.2)) + γ =
      (1 - t) * (α * a.1 + β * a.2 + γ) + t * (α * c.1 + β * c.2 + γ) := by ring
    rw [this, ha]; ring
  have h3 : t = 0 := by
    by_contra h
    have : 0 < t := lt_of_le_of_ne h0 (Ne.symm h)
    have := mul_pos this hc
    linarith
  subst h3
  ext
  · rw [hx]; ring
  · rw [hy]; ring

/-- Twice the signed area of the triangle `a`, `b`, `c`: positive when `c` lies to the left of
the line directed from `a` to `b`. -/
def orient (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The scalar product of `c - b` and `b - a`: positive when the path `a`, `b`, `c` bends at `b`
by less than a right angle. -/
def dotp (a b c : ℝ × ℝ) : ℝ := (c.1 - b.1) * (b.1 - a.1) + (c.2 - b.2) * (b.2 - a.2)

/-- Segments `[a, b]` and `[b, c]` that do not fold back onto each other meet only at `b`. -/
theorem eq_of_mem_segment_of_bend {a b c : ℝ × ℝ} (h : orient a b c ≠ 0 ∨ 0 < dotp a b c)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (hp' : p ∈ segment ℝ b c) : p = b := by
  rw [segment_symm] at hp
  rcases h with h | h
  · rcases lt_or_gt_of_ne h with h | h
    · refine eq_of_mem_segment_of_separated (b.2 - a.2) (-(b.1 - a.1))
        (-(b.2 - a.2) * a.1 + (b.1 - a.1) * a.2) ?_ ?_ ?_ hp hp'
      · ring
      · apply le_of_eq; ring
      · unfold orient at h; linarith
    · refine eq_of_mem_segment_of_separated (-(b.2 - a.2)) (b.1 - a.1)
        ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) ?_ ?_ ?_ hp hp'
      · ring
      · apply le_of_eq; ring
      · unfold orient at h; linarith
  · refine eq_of_mem_segment_of_separated (b.1 - a.1) (b.2 - a.2)
      (-(b.1 - a.1) * b.1 - (b.2 - a.2) * b.2) ?_ ?_ ?_ hp hp'
    · ring
    · have : (b.1 - a.1) * a.1 + (b.2 - a.2) * a.2 + (-(b.1 - a.1) * b.1 - (b.2 - a.2) * b.2) =
        -((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by ring
      rw [this]
      have := sq_nonneg (b.1 - a.1)
      have := sq_nonneg (b.2 - a.2)
      linarith
    · unfold dotp at h; linarith

/-- A numerical criterion for two segments of the plane to meet only in common end points: the
ends of one lie strictly on one side of the line through the other, or the segments share an end
at which they do not fold back onto each other. -/
theorem segments_meet_only_at_ends {a b c d : ℝ × ℝ}
    (h : 0 < orient a b c * orient a b d ∨ 0 < orient c d a * orient c d b ∨
      (b = c ∧ (orient a b d ≠ 0 ∨ 0 < dotp a b d)) ∨
      (b = d ∧ (orient a b c ≠ 0 ∨ 0 < dotp a b c)) ∨
      (a = c ∧ (orient b a d ≠ 0 ∨ 0 < dotp b a d)) ∨
      (a = d ∧ (orient b a c ≠ 0 ∨ 0 < dotp b a c)))
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) (hp' : p ∈ segment ℝ c d) :
    (a = p ∨ b = p) ∧ (c = p ∨ d = p) := by
  have key : ∀ {a b c d p : ℝ × ℝ}, 0 < orient a b c * orient a b d → p ∈ segment ℝ a b →
      p ∈ segment ℝ c d → False := by
    intro a b c d p h hp hp'
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine segment_disjoint_of_separated (-(b.2 - a.2)) (b.1 - a.1)
        ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) ?_ ?_ ?_ ?_ hp hp'
      · apply le_of_eq; ring
      · apply le_of_eq; ring
      · unfold orient at h1; linarith
      · unfold orient at h2; linarith
    · refine segment_disjoint_of_separated (b.2 - a.2) (-(b.1 - a.1))
        (-(b.2 - a.2) * a.1 + (b.1 - a.1) * a.2) ?_ ?_ ?_ ?_ hp hp'
      · apply le_of_eq; ring
      · apply le_of_eq; ring
      · unfold orient at h1; linarith
      · unfold orient at h2; linarith
  rcases h with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (key h hp hp').elim
  · exact (key h hp' hp).elim
  · have := (eq_of_mem_segment_of_bend h hp hp').symm
    exact ⟨Or.inr this, Or.inl this⟩
  · rw [segment_symm] at hp'
    have := (eq_of_mem_segment_of_bend h hp hp').symm
    exact ⟨Or.inr this, Or.inr this⟩
  · rw [segment_symm] at hp
    have := (eq_of_mem_segment_of_bend h hp hp').symm
    exact ⟨Or.inl this, Or.inl this⟩
  · rw [segment_symm] at hp hp'
    have := (eq_of_mem_segment_of_bend h hp hp').symm
    exact ⟨Or.inl this, Or.inr this⟩

/-- The numerical criterion for a list of segments, given by their two ends: when it holds for
every pair of the list, taken once in the order of the list, any two distinct segments of the
list meet only in common end points. -/
theorem pairwise_meet_only_at_ends {ι : Type*} (l : List ι) (s t : ι → ℝ × ℝ)
    (h : l.Pairwise fun i j =>
      0 < orient (s i) (t i) (s j) * orient (s i) (t i) (t j) ∨
      0 < orient (s j) (t j) (s i) * orient (s j) (t j) (t i) ∨
      (t i = s j ∧ (orient (s i) (t i) (t j) ≠ 0 ∨ 0 < dotp (s i) (t i) (t j))) ∨
      (t i = t j ∧ (orient (s i) (t i) (s j) ≠ 0 ∨ 0 < dotp (s i) (t i) (s j))) ∨
      (s i = s j ∧ (orient (t i) (s i) (t j) ≠ 0 ∨ 0 < dotp (t i) (s i) (t j))) ∨
      (s i = t j ∧ (orient (t i) (s i) (s j) ≠ 0 ∨ 0 < dotp (t i) (s i) (s j)))) :
    ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ p ∈ segment ℝ (s i) (t i), p ∈ segment ℝ (s j) (t j) →
      (s i = p ∨ t i = p) ∧ (s j = p ∨ t j = p) := by
  have h' : l.Pairwise fun i j => ∀ p ∈ segment ℝ (s i) (t i), p ∈ segment ℝ (s j) (t j) →
      (s i = p ∨ t i = p) ∧ (s j = p ∨ t j = p) :=
    h.imp fun hij p hp hp' => segments_meet_only_at_ends hij hp hp'
  have : Std.Symm fun i j => ∀ p ∈ segment ℝ (s i) (t i), p ∈ segment ℝ (s j) (t j) →
      (s i = p ∨ t i = p) ∧ (s j = p ∨ t j = p) :=
    ⟨fun i j hij p hp hp' => (hij p hp' hp).symm⟩
  intro i hi j hj hij
  exact h'.forall hi hj hij

end Autonomous
