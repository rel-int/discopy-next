/-
Cutting a diagram of the graphical language of autonomous categories along a vertical line.
-/
import Canon.Autonomous.Isotopy
import Canon.Lemmas.Autonomous.Hcomp
import Canon.Lemmas.Autonomous.Vcomp
import Mathlib.Analysis.Convex.Basic

/-!
# Cutting a diagram along a vertical line

A vertical line `x = c` strictly between the two sides of a diagram that passes through no box
and no end point of an edge cuts the diagram into two diagrams: the part on the left of the line
and the part on the right.  An edge that crosses the line is cut into two pieces with the same
label and the same direction; the crossing points, from top to bottom, are the outputs of the left
part and the inputs of the right part.

## Main results

* `Autonomous.Diagram.cutLeft`, `Autonomous.Diagram.cutRight`: the two parts.
* `Autonomous.Diagram.exists_cut`: the diagram has the same picture as the left part followed by
  the right part, and the interior vertices of the two parts are those of the diagram on the two
  sides of the line.

The two parts are built by one construction, the part on the side `σ` of the line, where `σ = 1`
stands for the left and `σ = -1` for the right.
-/

namespace Autonomous

universe u

/-! ### Directions and positive multiples -/

/-- A positive multiple of a forward vector is forward. -/
theorem Forward.smul {v : ℝ × ℝ} (h : Forward v) {a : ℝ} (ha : 0 < a) : Forward (a • v) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (by simpa using mul_pos ha h)
  · exact Or.inr ⟨by simp [h1], by simpa using mul_pos ha h2⟩

/-- A positive multiple of a vector runs in the same direction. -/
theorem Runs.smul {v : ℝ × ℝ} {n : ℤ} (h : Runs v n) {a : ℝ} (ha : 0 < a) : Runs (a • v) n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2.smul ha⟩
  · refine Or.inr ⟨h1, ?_⟩
    have := h2.smul ha
    rwa [smul_neg] at this

/-- The cross product of multiples of two vectors. -/
theorem cross_smul_smul (a b : ℝ) (u v : ℝ × ℝ) : cross (a • u) (b • v) = a * b * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Positive multiples of two consecutive directions turn in the same way. -/
theorem Turn.smul {u v : ℝ × ℝ} {n m : ℤ} (h : Turn u n v m) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : Turn (a • u) n (b • v) m := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    rw [cross_smul_smul]
    exact mul_pos (mul_pos ha hb) h2
  · refine Or.inr (Or.inr ⟨h1, ?_⟩)
    rw [cross_smul_smul]
    exact mul_neg_of_pos_of_neg (mul_pos ha hb) h2

/-! ### Cutting a segment by a vertical line -/

/-- The abscissa `x` lies strictly on the side `σ` of the vertical line `x = c`: to its left
when `σ = 1` and to its right when `σ = -1`. -/
def Inside (σ c x : ℝ) : Prop := 0 < σ * (c - x)

/-- A point strictly on one side of the line is not on the line. -/
theorem Inside.ne {σ c x : ℝ} (h : Inside σ c x) : x ≠ c := by
  rintro rfl
  simp [Inside] at h

/-- The point where the line through `a` and `b` meets the vertical line `x = c`. -/
noncomputable def lineCut (c : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  (c, a.2 + (c - a.1) / (b.1 - a.1) * (b.2 - a.2))

/-- The cut point does not depend on the order of the two points. -/
theorem lineCut_comm (c : ℝ) {a b : ℝ × ℝ} (h : a.1 ≠ b.1) : lineCut c a b = lineCut c b a := by
  have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h2 : a.1 - b.1 ≠ 0 := sub_ne_zero.2 h
  unfold lineCut
  refine Prod.ext rfl ?_
  simp only
  field_simp
  ring

/-- The abscissa of the cut point. -/
theorem lineCut_fst (c : ℝ) (a b : ℝ × ℝ) : (lineCut c a b).1 = c := rfl

/-- The parameter of the cut point on the segment from a point on one side of the line to a
point on the other side lies strictly between `0` and `1`. -/
theorem cut_param_mem {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : ℝ × ℝ} (ha : Inside σ c a.1)
    (hb : ¬ Inside σ c b.1) (hbc : b.1 ≠ c) :
    0 < (c - a.1) / (b.1 - a.1) ∧ (c - a.1) / (b.1 - a.1) < 1 ∧ a.1 ≠ b.1 := by
  unfold Inside at ha hb
  rcases hσ with rfl | rfl
  · have h1 : a.1 < c := by linarith
    have h2 : c < b.1 := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
    refine ⟨div_pos (by linarith) (by linarith), ?_, by linarith⟩
    rw [div_lt_one (by linarith)]
    linarith
  · have h1 : c < a.1 := by linarith
    have h2 : b.1 < c := lt_of_le_of_ne (by linarith) hbc
    refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), ?_, by linarith⟩
    rw [div_lt_one_of_neg (by linarith)]
    linarith

/-- The vector from `a` to the cut point is a multiple of the vector from `a` to `b`. -/
theorem lineCut_sub (c : ℝ) {a b : ℝ × ℝ} (h : a.1 ≠ b.1) :
    lineCut c a b - a = ((c - a.1) / (b.1 - a.1)) • (b - a) := by
  have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold lineCut
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    ring

/-- The vector from the cut point to `b` is a multiple of the vector from `a` to `b`. -/
theorem sub_lineCut (c : ℝ) {a b : ℝ × ℝ} (h : a.1 ≠ b.1) :
    b - lineCut c a b = (1 - (c - a.1) / (b.1 - a.1)) • (b - a) := by
  have h1 := lineCut_sub c h
  have h2 : b - lineCut c a b = (b - a) - (lineCut c a b - a) := by abel
  rw [h2, h1, sub_smul, one_smul]

/-- The cut point lies on the segment when its two ends lie on different sides of the line. -/
theorem lineCut_mem_segment {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : ℝ × ℝ}
    (ha : Inside σ c a.1) (hb : ¬ Inside σ c b.1) (hbc : b.1 ≠ c) :
    lineCut c a b ∈ segment ℝ a b := by
  obtain ⟨h0, h1, hne⟩ := cut_param_mem hσ ha hb hbc
  rw [mem_segment_iff_exists]
  refine ⟨(c - a.1) / (b.1 - a.1), h0.le, h1.le, ?_, rfl⟩
  have h2 : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rw [lineCut_fst]
  field_simp
  ring

/-- A point of a segment with one end strictly on the side `σ` of the line and the other end on
that side or on the line lies on that side, or on the line. -/
theorem inside_or_eq_of_mem_segment {σ c : ℝ} {a b p : ℝ × ℝ}
    (ha : Inside σ c a.1 ∨ a.1 = c) (hb : Inside σ c b.1 ∨ b.1 = c) (hp : p ∈ segment ℝ a b) :
    Inside σ c p.1 ∨ p.1 = c := by
  have h1 : σ * a.1 + 0 * a.2 + -(σ * c) ≤ 0 := by
    rcases ha with ha | ha
    · unfold Inside at ha; nlinarith
    · rw [ha]; ring_nf; exact le_refl _
  have h2 : σ * b.1 + 0 * b.2 + -(σ * c) ≤ 0 := by
    rcases hb with hb | hb
    · unfold Inside at hb; nlinarith
    · rw [hb]; ring_nf; exact le_refl _
  have h3 := affine_nonpos_of_mem_segment hp σ 0 (-(σ * c)) h1 h2
  by_cases h : p.1 = c
  · exact Or.inr h
  · left
    unfold Inside
    have h4 : σ * (c - p.1) ≠ 0 := by
      intro h5
      rcases mul_eq_zero.1 h5 with h6 | h6
      · rcases ha with ha | ha
        · unfold Inside at ha; rw [h6] at ha; simp at ha
        · rcases hb with hb | hb
          · unfold Inside at hb; rw [h6] at hb; simp at hb
          · obtain ⟨t, -, -, hx, -⟩ := mem_segment_iff_exists.1 hp
            apply h
            rw [hx, ha, hb]; ring
      · exact h (by linarith)
    have h5 : 0 ≤ σ * (c - p.1) := by nlinarith
    exact lt_of_le_of_ne h5 (Ne.symm h4)

/-- A segment through a point `m` of it is the union of the two segments from `m` to its
ends. -/
theorem mem_segment_union {a b m p : ℝ × ℝ} (hm : m ∈ segment ℝ a b) (hp : p ∈ segment ℝ a b) :
    p ∈ segment ℝ a m ∨ p ∈ segment ℝ m b := by
  obtain ⟨t, ht0, ht1, hm1, hm2⟩ := mem_segment_iff_exists.1 hm
  obtain ⟨v, hv0, hv1, hp1, hp2⟩ := mem_segment_iff_exists.1 hp
  rcases le_or_gt v t with hvt | hvt
  · left
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · have hv : v = 0 := le_antisymm hvt hv0
      subst hv
      rw [mem_segment_iff_exists]
      exact ⟨0, le_refl _, zero_le_one, by rw [hp1]; ring, by rw [hp2]; ring⟩
    · rw [mem_segment_iff_exists]
      refine ⟨v / t, div_nonneg hv0 ht0'.le, (div_le_one ht0').2 hvt, ?_, ?_⟩
      · rw [hp1, hm1]; field_simp; ring
      · rw [hp2, hm2]; field_simp; ring
  · right
    have ht1' : 0 < 1 - t := by linarith
    rw [mem_segment_iff_exists]
    refine ⟨(v - t) / (1 - t), div_nonneg (by linarith) ht1'.le,
      (div_le_one ht1').2 (by linarith), ?_, ?_⟩
    · rw [hp1, hm1]; field_simp; ring
    · rw [hp2, hm2]; field_simp; ring

/-- A segment with two different ends has a point that is neither of them. -/
theorem exists_mem_segment_ne {a b : ℝ × ℝ} (h : a ≠ b) :
    ∃ m ∈ segment ℝ a b, m ≠ a ∧ m ≠ b := by
  refine ⟨((a.1 + b.1) / 2, (a.2 + b.2) / 2), ?_, ?_, ?_⟩
  · rw [mem_segment_iff_exists]
    exact ⟨1 / 2, by norm_num, by norm_num, by simp only; ring, by simp only; ring⟩
  · intro hm
    apply h
    have h1 := congrArg Prod.fst hm
    have h2 := congrArg Prod.snd hm
    simp only at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · intro hm
    apply h
    have h1 := congrArg Prod.fst hm
    have h2 := congrArg Prod.snd hm
    simp only at h1 h2
    exact Prod.ext (by linarith) (by linarith)

open Classical in
/-- The point reached from `p` in the direction of `q` before leaving the side `σ` of the line:
`q` itself if it lies on that side, and the cut point otherwise. -/
noncomputable def clip (σ c : ℝ) (p q : ℝ × ℝ) : ℝ × ℝ :=
  if Inside σ c q.1 then q else lineCut c p q

/-- The clipped point lies in the direction of the original one. -/
theorem clip_sub {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {p q : ℝ × ℝ} (hp : Inside σ c p.1)
    (hq : q.1 ≠ c) : ∃ t : ℝ, 0 < t ∧ clip σ c p q - p = t • (q - p) := by
  unfold clip
  split_ifs with h
  · exact ⟨1, one_pos, (one_smul _ _).symm⟩
  · obtain ⟨h1, -, h3⟩ := cut_param_mem hσ hp h hq
    exact ⟨_, h1, lineCut_sub c h3⟩

/-- Being on the left of the line. -/
theorem inside_one {c x : ℝ} : Inside 1 c x ↔ x < c := by
  unfold Inside
  constructor <;> intro h <;> linarith

/-- Being on the right of the line. -/
theorem inside_neg_one {c x : ℝ} : Inside (-1) c x ↔ c < x := by
  unfold Inside
  constructor <;> intro h <;> linarith

/-- Two abscissas off the line lie on different sides of it exactly when the product of their
distances to the line is negative. -/
theorem crosses_iff {σ c a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : a ≠ c) (hb : b ≠ c) :
    (a - c) * (b - c) < 0 ↔
      (Inside σ c a ∧ ¬ Inside σ c b) ∨ (¬ Inside σ c a ∧ Inside σ c b) := by
  have ha' : a < c ∨ c < a := lt_or_gt_of_ne ha
  have hb' : b < c ∨ c < b := lt_or_gt_of_ne hb
  rcases hσ with rfl | rfl
  · simp only [inside_one, not_lt]
    constructor
    · intro h
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · nlinarith
      · exact Or.inl ⟨ha', hb'.le⟩
      · exact Or.inr ⟨ha'.le, hb'⟩
      · nlinarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have : c < b := lt_of_le_of_ne h2 (Ne.symm hb)
        nlinarith
      · have : c < a := lt_of_le_of_ne h1 (Ne.symm ha)
        nlinarith
  · simp only [inside_neg_one, not_lt]
    constructor
    · intro h
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · nlinarith
      · exact Or.inr ⟨ha'.le, hb'⟩
      · exact Or.inl ⟨ha', hb'.le⟩
      · nlinarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have : b < c := lt_of_le_of_ne h2 hb
        nlinarith
      · have : a < c := lt_of_le_of_ne h1 ha
        nlinarith

/-- Off the line, a point lies on one side exactly when it does not lie on the other. -/
theorem inside_neg {σ c x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ c) :
    Inside (-σ) c x ↔ ¬ Inside σ c x := by
  unfold Inside
  have h0 : σ * (c - x) ≠ 0 :=
    mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (sub_ne_zero.2 (Ne.symm hx))
  rw [neg_mul]
  constructor
  · intro h h'
    linarith
  · intro h
    have : σ * (c - x) < 0 := lt_of_le_of_ne (not_lt.1 h) h0
    linarith

namespace Edge

variable {α : Type u}

/-- The point where the line through an edge meets the vertical line `x = c`. -/
noncomputable def cutPt (c : ℝ) (e : Edge α) : ℝ × ℝ := lineCut c e.src e.tgt

open Classical in
/-- The part of an edge on the side `σ` of the vertical line `x = c`: the edge itself when both
ends lie on that side, the piece between the end on that side and the line when the edge crosses
the line, and nothing when no end lies on that side.  The piece keeps the object variable, the
winding number and the direction of the edge. -/
noncomputable def part (σ c : ℝ) (e : Edge α) : Option (Edge α) :=
  if Inside σ c e.src.1 then
    if Inside σ c e.tgt.1 then some e else some (e.src, e.cutPt c, e.obj, e.num)
  else
    if Inside σ c e.tgt.1 then some (e.cutPt c, e.tgt, e.obj, e.num) else none

/-- The three ways in which an edge has a part on one side of the line. -/
theorem part_eq_some_iff {σ c : ℝ} {e x : Edge α} : e.part σ c = some x ↔
    (Inside σ c e.src.1 ∧ Inside σ c e.tgt.1 ∧ x = e) ∨
    (Inside σ c e.src.1 ∧ ¬ Inside σ c e.tgt.1 ∧ x = (e.src, e.cutPt c, e.obj, e.num)) ∨
    (¬ Inside σ c e.src.1 ∧ Inside σ c e.tgt.1 ∧ x = (e.cutPt c, e.tgt, e.obj, e.num)) := by
  unfold part
  split_ifs with h1 h2 h2 <;> simp [h1, h2, eq_comm]

/-- An edge with an end on the side `σ` has a part on that side. -/
theorem exists_part {σ c : ℝ} {e : Edge α} (h : Inside σ c e.src.1 ∨ Inside σ c e.tgt.1) :
    ∃ x, e.part σ c = some x := by
  unfold part
  split_ifs with h1 h2 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact absurd h (by tauto)

/-- The part of an edge has the same object variable. -/
theorem part_obj {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) : x.obj = e.obj := by
  rcases part_eq_some_iff.1 hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- The part of an edge has the same winding number. -/
theorem part_num {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) : x.num = e.num := by
  rcases part_eq_some_iff.1 hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- The part of an edge has the same label. -/
theorem part_label {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) : x.label = e.label := by
  unfold label
  rw [part_obj hx, part_num hx]

/-- The source of the part of an edge: the source of the edge if it lies on the side `σ`, and the
cut point otherwise. -/
theorem part_src {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) :
    (Inside σ c e.src.1 ∧ x.src = e.src) ∨
      (¬ Inside σ c e.src.1 ∧ Inside σ c e.tgt.1 ∧ x.src = e.cutPt c) := by
  rcases part_eq_some_iff.1 hx with ⟨h1, -, rfl⟩ | ⟨h1, -, rfl⟩ | ⟨h1, h2, rfl⟩
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨h1, h2, rfl⟩

/-- The target of the part of an edge: the target of the edge if it lies on the side `σ`, and the
cut point otherwise. -/
theorem part_tgt {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) :
    (Inside σ c e.tgt.1 ∧ x.tgt = e.tgt) ∨
      (¬ Inside σ c e.tgt.1 ∧ Inside σ c e.src.1 ∧ x.tgt = e.cutPt c) := by
  rcases part_eq_some_iff.1 hx with ⟨-, h1, rfl⟩ | ⟨h2, h1, rfl⟩ | ⟨-, h1, rfl⟩
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨h1, h2, rfl⟩
  · exact Or.inl ⟨h1, rfl⟩

/-- The part of an edge runs in the direction of the edge. -/
theorem part_dir {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {e x : Edge α} (hs : e.src.1 ≠ c)
    (ht : e.tgt.1 ≠ c) (hx : e.part σ c = some x) :
    ∃ a : ℝ, 0 < a ∧ x.tgt - x.src = a • (e.tgt - e.src) := by
  rcases part_eq_some_iff.1 hx with ⟨-, -, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · exact ⟨1, one_pos, (one_smul _ _).symm⟩
  · obtain ⟨h3, -, h5⟩ := cut_param_mem hσ h1 h2 ht
    exact ⟨_, h3, lineCut_sub c h5⟩
  · obtain ⟨h3, h4, h5⟩ := cut_param_mem hσ h2 h1 hs
    refine ⟨1 - (c - e.src.1) / (e.tgt.1 - e.src.1), ?_, sub_lineCut c (Ne.symm h5)⟩
    have h6 : (c - e.src.1) / (e.tgt.1 - e.src.1) = 1 - (c - e.tgt.1) / (e.src.1 - e.tgt.1) := by
      have h7 : e.tgt.1 - e.src.1 ≠ 0 := sub_ne_zero.2 h5
      have h8 : e.src.1 - e.tgt.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
      field_simp
      ring
    rw [h6]
    linarith

/-- The cut point of an edge that crosses the line lies on the edge. -/
theorem cutPt_mem_segment {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Edge α} (hs : e.src.1 ≠ c)
    (ht : e.tgt.1 ≠ c)
    (h : (Inside σ c e.src.1 ∧ ¬ Inside σ c e.tgt.1) ∨
      (¬ Inside σ c e.src.1 ∧ Inside σ c e.tgt.1)) :
    e.cutPt c ∈ segment ℝ e.src e.tgt := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lineCut_mem_segment hσ h1 h2 ht
  · have h3 := lineCut_mem_segment hσ h2 h1 hs
    have h4 := (cut_param_mem hσ h2 h1 hs).2.2
    unfold cutPt
    rw [lineCut_comm c (Ne.symm h4), segment_symm]
    exact h3

/-- The part of an edge lies on the edge. -/
theorem part_segment_subset {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {e x : Edge α} (hs : e.src.1 ≠ c)
    (ht : e.tgt.1 ≠ c) (hx : e.part σ c = some x) :
    segment ℝ x.src x.tgt ⊆ segment ℝ e.src e.tgt := by
  rcases part_eq_some_iff.1 hx with ⟨-, -, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · exact subset_rfl
  · exact (convex_segment e.src e.tgt).segment_subset (left_mem_segment ℝ _ _)
      (cutPt_mem_segment hσ hs ht (Or.inl ⟨h1, h2⟩))
  · exact (convex_segment e.src e.tgt).segment_subset
      (cutPt_mem_segment hσ hs ht (Or.inr ⟨h1, h2⟩)) (right_mem_segment ℝ _ _)

/-- The points of the part of an edge lie on the side `σ` or on the line. -/
theorem inside_or_eq_of_mem_part {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ x.src x.tgt) : Inside σ c p.1 ∨ p.1 = c := by
  refine inside_or_eq_of_mem_segment ?_ ?_ hp
  · rcases part_src hx with ⟨h1, h2⟩ | ⟨-, -, h2⟩
    · rw [h2]; exact Or.inl h1
    · rw [h2]; exact Or.inr rfl
  · rcases part_tgt hx with ⟨h1, h2⟩ | ⟨-, -, h2⟩
    · rw [h2]; exact Or.inl h1
    · rw [h2]; exact Or.inr rfl

/-- An end of an edge that lies on its part and off the line is an end of the part. -/
theorem endsAt_part_of_mem {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ x.src x.tgt) (he : e.EndsAt p) (hpc : p.1 ≠ c) : x.EndsAt p := by
  have hin : Inside σ c p.1 := (inside_or_eq_of_mem_part hx hp).resolve_right hpc
  rcases he with rfl | rfl
  · rcases part_src hx with ⟨-, h2⟩ | ⟨h1, -, -⟩
    · exact Or.inl h2
    · exact absurd hin h1
  · rcases part_tgt hx with ⟨-, h2⟩ | ⟨h1, -, -⟩
    · exact Or.inr h2
    · exact absurd hin h1

/-- An end of the part of an edge is an end of the edge on the side `σ`, or the cut point. -/
theorem endsAt_of_endsAt_part {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) {p : ℝ × ℝ}
    (hp : x.EndsAt p) : (Inside σ c p.1 ∧ e.EndsAt p) ∨ (p = e.cutPt c ∧ p.1 = c) := by
  rcases hp with rfl | rfl
  · rcases part_src hx with ⟨h1, h2⟩ | ⟨-, -, h2⟩
    · rw [h2]; exact Or.inl ⟨h1, Or.inl rfl⟩
    · rw [h2]; exact Or.inr ⟨rfl, rfl⟩
  · rcases part_tgt hx with ⟨h1, h2⟩ | ⟨-, -, h2⟩
    · rw [h2]; exact Or.inl ⟨h1, Or.inr rfl⟩
    · rw [h2]; exact Or.inr ⟨rfl, rfl⟩

/-- The part of a non-vertical edge is not vertical, and a proper piece never is. -/
theorem part_fst_ne {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x) :
    x = e ∨ x.src.1 ≠ x.tgt.1 := by
  rcases part_eq_some_iff.1 hx with ⟨-, -, rfl⟩ | ⟨h1, -, rfl⟩ | ⟨-, h2, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr h1.ne
  · exact Or.inr (Ne.symm h2.ne)

/-- The part of an edge that is not reduced to a point is not reduced to a point. -/
theorem part_src_ne_tgt_of_ne {σ c : ℝ} {e x : Edge α} (hx : e.part σ c = some x)
    (hσ : σ = 1 ∨ σ = -1) (hs : e.src.1 ≠ c) (ht : e.tgt.1 ≠ c) (hne : e.src ≠ e.tgt) :
    x.src ≠ x.tgt := by
  obtain ⟨a, ha, h⟩ := part_dir hσ hs ht hx
  intro hst
  rw [hst, sub_self] at h
  rcases smul_eq_zero.1 h.symm with h3 | h3
  · exact ha.ne' h3
  · exact hne (sub_eq_zero.1 h3).symm

/-- An edge that joins `p` to `q` ends at `q`. -/
theorem Joins.endsAt' {e : Edge α} {p q : ℝ × ℝ} (h : e.Joins p q) : e.EndsAt q := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

/-- The part of an edge that joins a point `p` on the side `σ` to `q` joins `p` to the point
where the way to `q` leaves that side. -/
theorem part_joins_clip {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {e x : Edge α} (hs : e.src.1 ≠ c)
    (ht : e.tgt.1 ≠ c) (hx : e.part σ c = some x) {p q : ℝ × ℝ} (hj : e.Joins p q)
    (hp : Inside σ c p.1) : x.Joins p (clip σ c p q) := by
  unfold clip
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases part_eq_some_iff.1 hx with ⟨-, h2, rfl⟩ | ⟨-, h2, rfl⟩ | ⟨h1, -, -⟩
    · rw [if_pos h2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [if_neg h2]; exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hp h1
  · rcases part_eq_some_iff.1 hx with ⟨h1, -, rfl⟩ | ⟨-, h2, -⟩ | ⟨h1, h2, rfl⟩
    · rw [if_pos h1]; exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hp h2
    · rw [if_neg h1]
      have h3 := (cut_param_mem hσ h2 h1 hs).2.2
      refine Or.inr ⟨?_, rfl⟩
      change lineCut c e.src e.tgt = lineCut c e.tgt e.src
      exact lineCut_comm c (Ne.symm h3)

/-- If the part of an edge joins a point `p` on the side `σ` to a point, then the edge joins `p`
to a point `q`, and the part ends where the way to `q` leaves that side. -/
theorem exists_joins_of_part_joins {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) {e x : Edge α}
    (hs : e.src.1 ≠ c) (ht : e.tgt.1 ≠ c) (hne : e.src ≠ e.tgt) (hx : e.part σ c = some x)
    {p q' : ℝ × ℝ} (hj : x.Joins p q') (hp : Inside σ c p.1) :
    ∃ q, e.Joins p q ∧ q' = clip σ c p q := by
  have hpe : e.EndsAt p := by
    rcases endsAt_of_endsAt_part hx hj.endsAt with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h hp.ne
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsrc : e.src = p := by
      rcases part_src hx with ⟨-, h⟩ | ⟨-, -, h⟩
      · rw [← h, h1]
      · rw [h1] at h; rw [h] at hp; exact absurd rfl hp.ne
    have h3 := part_joins_clip hσ hs ht hx (Or.inl ⟨hsrc, rfl⟩) hp
    refine ⟨e.tgt, Or.inl ⟨hsrc, rfl⟩, ?_⟩
    rcases h3 with ⟨-, h4⟩ | ⟨h4, h5⟩
    · rw [← h4, h2]
    · exfalso
      have h6 := part_src_ne_tgt_of_ne hx hσ hs ht hne
      exact h6 (by rw [h1, h5])
  · have htgt : e.tgt = p := by
      rcases part_tgt hx with ⟨-, h⟩ | ⟨-, -, h⟩
      · rw [← h, h2]
      · rw [h2] at h; rw [h] at hp; exact absurd rfl hp.ne
    have h3 := part_joins_clip hσ hs ht hx (Or.inr ⟨rfl, htgt⟩) hp
    refine ⟨e.src, Or.inr ⟨rfl, htgt⟩, ?_⟩
    rcases h3 with ⟨h4, h5⟩ | ⟨h4, -⟩
    · exfalso
      have h6 := part_src_ne_tgt_of_ne hx hσ hs ht hne
      exact h6 (by rw [h4, h2])
    · rw [← h4, h1]

/-- An end of the part of an edge on the line is the cut point: the edge crosses the line, and
its part is not vertical. -/
theorem part_endsAt_line {σ c : ℝ} {e x : Edge α} (hs : e.src.1 ≠ c) (ht : e.tgt.1 ≠ c)
    (hx : e.part σ c = some x) {p : ℝ × ℝ} (hp : x.EndsAt p) (hpc : p.1 = c) :
    p = e.cutPt c ∧ ((Inside σ c e.src.1 ∧ ¬ Inside σ c e.tgt.1) ∨
      (¬ Inside σ c e.src.1 ∧ Inside σ c e.tgt.1)) ∧ x.src.1 ≠ x.tgt.1 := by
  rcases part_eq_some_iff.1 hx with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · rcases hp with rfl | rfl
    · exact absurd hpc hs
    · exact absurd hpc ht
  · refine ⟨?_, Or.inl ⟨h1, h2⟩, h1.ne⟩
    rcases hp with rfl | rfl
    · exact absurd hpc hs
    · rfl
  · refine ⟨?_, Or.inr ⟨h1, h2⟩, Ne.symm h2.ne⟩
    rcases hp with rfl | rfl
    · rfl
    · exact absurd hpc ht

/-- An edge that crosses the line has a part on each side, which ends at the cut point. -/
theorem exists_part_endsAt_cutPt {σ c : ℝ} {e : Edge α}
    (h : (Inside σ c e.src.1 ∧ ¬ Inside σ c e.tgt.1) ∨
      (¬ Inside σ c e.src.1 ∧ Inside σ c e.tgt.1)) :
    ∃ x, e.part σ c = some x ∧ x.EndsAt (e.cutPt c) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, part_eq_some_iff.2 (Or.inr (Or.inl ⟨h1, h2, rfl⟩)), Or.inr rfl⟩
  · exact ⟨_, part_eq_some_iff.2 (Or.inr (Or.inr ⟨h1, h2, rfl⟩)), Or.inl rfl⟩

open Classical in
/-- The mark that an edge leaves on the vertical line `x = c`: the height and the label of the
crossing point, if the two ends of the edge lie on different sides of the line. -/
noncomputable def mark (c : ℝ) (e : Edge α) : Option (ℝ × α × ℤ) :=
  if (e.src.1 - c) * (e.tgt.1 - c) < 0 then some ((e.cutPt c).2, e.label) else none

/-- An edge leaves a mark on the line exactly when it crosses it. -/
theorem mark_eq_some_iff {c : ℝ} {e : Edge α} {y : ℝ × α × ℤ} : e.mark c = some y ↔
    (e.src.1 - c) * (e.tgt.1 - c) < 0 ∧ y = ((e.cutPt c).2, e.label) := by
  unfold mark
  split_ifs with h <;> simp [h, eq_comm]

end Edge

namespace Diagram

variable {S : Signature.{u}}

/-- The points of an edge of a diagram lie in its rectangle. -/
theorem mem_frame_of_mem_segment (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) :
    D.left ≤ p.1 ∧ p.1 ≤ D.right ∧ D.bottom < p.2 ∧ p.2 < D.top := by
  have hs := D.edge_mem e he e.src (Or.inl rfl)
  have ht := D.edge_mem e he e.tgt (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := affine_nonpos_of_mem_segment hp (-1) 0 D.left (by linarith [hs.1])
      (by linarith [ht.1])
    linarith
  · have := affine_nonpos_of_mem_segment hp 1 0 (-D.right) (by linarith [hs.2.1])
      (by linarith [ht.2.1])
    linarith
  · have := affine_pos_of_mem_segment hp 0 1 (-D.bottom) (by linarith [hs.2.2.1])
      (by linarith [ht.2.2.1])
    linarith
  · have := affine_pos_of_mem_segment hp 0 (-1) D.top (by linarith [hs.2.2.2])
      (by linarith [ht.2.2.2])
    linarith

/-- The parts of the edges of a diagram on the side `σ` of the vertical line `x = c`. -/
noncomputable def partEdges (D : Diagram S) (σ c : ℝ) : List (Edge S.Obj) :=
  D.edges.filterMap (Edge.part σ c)

open Classical in
/-- The boxes of a diagram on the side `σ` of the vertical line `x = c`. -/
noncomputable def partBoxes (D : Diagram S) (σ c : ℝ) : List ((ℝ × ℝ) × S.Mor) :=
  D.boxes.filter fun b => Inside σ c b.1.1

/-- An edge lies in the list of parts exactly when it is the part of an edge of the diagram. -/
theorem mem_partEdges {D : Diagram S} {σ c : ℝ} {x : Edge S.Obj} :
    x ∈ D.partEdges σ c ↔ ∃ e ∈ D.edges, e.part σ c = some x :=
  List.mem_filterMap

/-- The boxes on one side are the boxes that lie on that side. -/
theorem mem_partBoxes {D : Diagram S} {σ c : ℝ} {b : (ℝ × ℝ) × S.Mor} :
    b ∈ D.partBoxes σ c ↔ b ∈ D.boxes ∧ Inside σ c b.1.1 := by
  simp [partBoxes]

section Part

variable (D : Diagram S) {σ c : ℝ}

/-- A point on the side `σ` or on the line that is a box is a box on the side `σ`. -/
theorem mem_partBoxes_of_mem (hcb : ∀ b ∈ D.boxes, b.1.1 ≠ c) {p : ℝ × ℝ}
    (hp : Inside σ c p.1 ∨ p.1 = c) (h : p ∈ D.boxes.map Prod.fst) :
    p ∈ (D.partBoxes σ c).map Prod.fst := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨b, mem_partBoxes.2 ⟨hb, hp.resolve_right (hcb b hb)⟩, rfl⟩

/-- A box on the side `σ` is a box. -/
theorem mem_of_mem_partBoxes {p : ℝ × ℝ} (h : p ∈ (D.partBoxes σ c).map Prod.fst) :
    p ∈ D.boxes.map Prod.fst := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨b, (mem_partBoxes.1 hb).1, rfl⟩

/-- The part of an edge of a diagram is not reduced to a point. -/
theorem part_src_ne_tgt (hσ : σ = 1 ∨ σ = -1) (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {e x : Edge S.Obj} (he : e ∈ D.edges) (hx : e.part σ c = some x) : x.src ≠ x.tgt :=
  Edge.part_src_ne_tgt_of_ne hx hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl))
    (D.edge_ne e he)

/-- Different edges of a diagram have different parts. -/
theorem part_inj (hσ : σ = 1 ∨ σ = -1) (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {e e' x : Edge S.Obj} (he : e ∈ D.edges) (he' : e' ∈ D.edges) (hx : e.part σ c = some x)
    (hx' : e'.part σ c = some x) : e = e' := by
  by_contra hne
  have hsub := Edge.part_segment_subset hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx
  have hsub' := Edge.part_segment_subset hσ (hce e' he' _ (Or.inl rfl))
    (hce e' he' _ (Or.inr rfl)) hx'
  obtain ⟨m, hmid, hm1, hm2⟩ := exists_mem_segment_ne (D.part_src_ne_tgt hσ hce he hx)
  have h1 := (D.planar e he e' he' hne _ (hsub hmid) (hsub' hmid)).1
  rcases Edge.endsAt_part_of_mem hx hmid h1 (hce e he _ h1) with h2 | h2
  · exact hm1 h2.symm
  · exact hm2 h2.symm

/-- The parts of the edges are pairwise different. -/
theorem partEdges_nodup (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) : (D.partEdges σ c).Nodup := by
  unfold partEdges
  refine List.Pairwise.filterMap _ ?_ (List.Pairwise.and_mem.1 D.edges_nodup)
  intro e e' ⟨he, he', hne⟩ x hx x' hx' hxx
  subst hxx
  exact hne (D.part_inj hσ hce he he' hx hx')

/-- The boxes on one side are pairwise at different points. -/
theorem partBoxes_nodup : ((D.partBoxes σ c).map Prod.fst).Nodup :=
  D.boxes_nodup.sublist (List.filter_sublist.map _)

/-- The parts of the edges run as their winding numbers say. -/
theorem part_runs (hσ : σ = 1 ∨ σ = -1) (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {x : Edge S.Obj} (hx : x ∈ D.partEdges σ c) : Runs (x.tgt - x.src) x.num := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  obtain ⟨a, ha, h⟩ := Edge.part_dir hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx
  rw [h, Edge.part_num hx]
  exact (D.edge_runs e he).smul ha

/-- The ends of the parts of the edges lie in the rectangle, on the side `σ` or on the line. -/
theorem part_mem (hσ : σ = 1 ∨ σ = -1) (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {x : Edge S.Obj} (hx : x ∈ D.partEdges σ c) {p : ℝ × ℝ} (hp : x.EndsAt p) :
    (D.left ≤ p.1 ∧ p.1 ≤ D.right ∧ D.bottom < p.2 ∧ p.2 < D.top) ∧
      (Inside σ c p.1 ∨ p.1 = c) := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  have hsub := Edge.part_segment_subset hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx
  exact ⟨D.mem_frame_of_mem_segment he (hsub hp.mem_segment),
    Edge.inside_or_eq_of_mem_part hx hp.mem_segment⟩

/-- The parts of two different edges meet only in common end points. -/
theorem part_planar (hσ : σ = 1 ∨ σ = -1) (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {x x' : Edge S.Obj} (hx : x ∈ D.partEdges σ c) (hx' : x' ∈ D.partEdges σ c) (hne : x ≠ x')
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ x.src x.tgt) (hp' : p ∈ segment ℝ x'.src x'.tgt) :
    x.EndsAt p ∧ x'.EndsAt p := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  obtain ⟨e', he', hx'⟩ := mem_partEdges.1 hx'
  have hee : e ≠ e' := by
    rintro rfl
    exact hne (Option.some.inj (hx.symm.trans hx'))
  have hsub := Edge.part_segment_subset hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx
  have hsub' := Edge.part_segment_subset hσ (hce e' he' _ (Or.inl rfl))
    (hce e' he' _ (Or.inr rfl)) hx'
  obtain ⟨h1, h2⟩ := D.planar e he e' he' hee p (hsub hp) (hsub' hp')
  exact ⟨Edge.endsAt_part_of_mem hx hp h1 (hce e he _ h1),
    Edge.endsAt_part_of_mem hx' hp' h2 (hce e' he' _ h2)⟩

/-- The part of an edge passes through a box only at an end point. -/
theorem part_box_planar (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes)
    {x : Edge S.Obj} (hx : x ∈ D.partEdges σ c) (hp : b.1 ∈ segment ℝ x.src x.tgt) :
    x.EndsAt b.1 := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  have hsub := Edge.part_segment_subset hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx
  have h1 := D.box_planar b hb e he (hsub hp)
  exact Edge.endsAt_part_of_mem hx hp h1 (hce e he _ h1)

/-- An end of an edge on the side `σ` is the corresponding end of the part of the edge. -/
theorem exists_part_of_endsAt {e : Edge S.Obj} {p : ℝ × ℝ} (hp : e.EndsAt p)
    (hin : Inside σ c p.1) :
    ∃ x, e.part σ c = some x ∧ (e.src = p → x.src = p) ∧ (e.tgt = p → x.tgt = p) := by
  have h1 : Inside σ c e.src.1 ∨ Inside σ c e.tgt.1 := by
    rcases hp with rfl | rfl
    · exact Or.inl hin
    · exact Or.inr hin
  obtain ⟨x, hx⟩ := Edge.exists_part h1
  refine ⟨x, hx, fun h => ?_, fun h => ?_⟩
  · rcases Edge.part_src hx with ⟨-, h2⟩ | ⟨h2, -, -⟩
    · rw [h2, h]
    · rw [h] at h2; exact absurd hin h2
  · rcases Edge.part_tgt hx with ⟨-, h2⟩ | ⟨h2, -, -⟩
    · rw [h2, h]
    · rw [h] at h2; exact absurd hin h2

/-- Two different edges that cross the line do so at different points. -/
theorem cutPt_inj (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {e e' : Edge S.Obj}
    (he : e ∈ D.edges) (he' : e' ∈ D.edges) (hm : e.cutPt c ∈ segment ℝ e.src e.tgt)
    (hm' : e'.cutPt c ∈ segment ℝ e'.src e'.tgt) (h : e.cutPt c = e'.cutPt c) : e = e' := by
  by_contra hne
  have h1 := (D.planar e he e' he' hne _ hm (h ▸ hm')).1
  exact hce e he _ h1 rfl

/-- At the target of the part of an edge, on the side `σ` and away from the boxes and the two
sides of the diagram, the part of the next edge starts, and the winding numbers turn as before. -/
theorem part_joint_tgt (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {x : Edge S.Obj}
    (hx : x ∈ D.partEdges σ c) (hin : Inside σ c x.tgt.1) (hl : D.left < x.tgt.1)
    (hr : x.tgt.1 < D.right) (hb : x.tgt ∉ D.boxes.map Prod.fst) :
    ∃ x' ∈ D.partEdges σ c, x'.src = x.tgt ∧ x'.obj = x.obj ∧
      Turn (x.tgt - x.src) x.num (x'.tgt - x'.src) x'.num := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  have ht : x.tgt = e.tgt := by
    rcases Edge.part_tgt hx with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h
    · rw [h] at hin; exact absurd rfl hin.ne
  rw [ht] at hl hr hb hin ⊢
  obtain ⟨e', he', h1, h2, h3⟩ := D.joint_tgt e he hl hr hb
  obtain ⟨x', hx', h4, -⟩ := exists_part_of_endsAt (σ := σ) (c := c) (e := e') (p := e.tgt)
    (Or.inl h1) hin
  obtain ⟨a, ha, hd⟩ := Edge.part_dir hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx
  obtain ⟨a', ha', hd'⟩ := Edge.part_dir hσ (hce e' he' _ (Or.inl rfl))
    (hce e' he' _ (Or.inr rfl)) hx'
  refine ⟨x', mem_partEdges.2 ⟨e', he', hx'⟩, h4 h1, ?_, ?_⟩
  · rw [Edge.part_obj hx', Edge.part_obj hx, h2]
  · rw [← ht, hd, hd', Edge.part_num hx, Edge.part_num hx']
    exact h3.smul ha ha'

/-- At the source of the part of an edge, on the side `σ` and away from the boxes and the two
sides of the diagram, the part of the previous edge ends. -/
theorem part_joint_src {x : Edge S.Obj} (hx : x ∈ D.partEdges σ c)
    (hin : Inside σ c x.src.1) (hl : D.left < x.src.1) (hr : x.src.1 < D.right)
    (hb : x.src ∉ D.boxes.map Prod.fst) : ∃ x' ∈ D.partEdges σ c, x'.tgt = x.src := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  have hs : x.src = e.src := by
    rcases Edge.part_src hx with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h
    · rw [h] at hin; exact absurd rfl hin.ne
  rw [hs] at hl hr hb hin ⊢
  obtain ⟨e', he', h1⟩ := D.joint_src e he hl hr hb
  obtain ⟨x', hx', -, h4⟩ := exists_part_of_endsAt (σ := σ) (c := c) (e := e') (p := e.src)
    (Or.inr h1) hin
  exact ⟨x', mem_partEdges.2 ⟨e', he', hx'⟩, h4 h1⟩

/-- The parts of two edges with the same target, not a box, are equal. -/
theorem part_tgt_inj (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {x x' : Edge S.Obj}
    (hx : x ∈ D.partEdges σ c) (hx' : x' ∈ D.partEdges σ c) (h : x.tgt = x'.tgt)
    (hb : x.tgt ∉ D.boxes.map Prod.fst) : x = x' := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  obtain ⟨e', he', hx'⟩ := mem_partEdges.1 hx'
  have hee : e = e' := by
    rcases Edge.part_tgt hx with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ <;>
      rcases Edge.part_tgt hx' with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩
    · refine D.tgt_inj e he e' he' ?_ (h2 ▸ hb)
      rw [← h2, ← h4, h]
    · rw [h, h4] at h2
      rw [← h2] at h1
      exact absurd rfl h1.ne
    · rw [← h, h2] at h4
      rw [← h4] at h3
      exact absurd rfl h3.ne
    · refine D.cutPt_inj hce he he'
        (Edge.cutPt_mem_segment hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl))
          (Or.inl ⟨h1', h1⟩))
        (Edge.cutPt_mem_segment hσ (hce e' he' _ (Or.inl rfl)) (hce e' he' _ (Or.inr rfl))
          (Or.inl ⟨h3', h3⟩)) ?_
      rw [← h2, ← h4, h]
  subst hee
  exact Option.some.inj (hx.symm.trans hx')

/-- The parts of two edges with the same source, not a box, are equal. -/
theorem part_src_inj (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {x x' : Edge S.Obj}
    (hx : x ∈ D.partEdges σ c) (hx' : x' ∈ D.partEdges σ c) (h : x.src = x'.src)
    (hb : x.src ∉ D.boxes.map Prod.fst) : x = x' := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  obtain ⟨e', he', hx'⟩ := mem_partEdges.1 hx'
  have hee : e = e' := by
    rcases Edge.part_src hx with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ <;>
      rcases Edge.part_src hx' with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩
    · refine D.src_inj e he e' he' ?_ (h2 ▸ hb)
      rw [← h2, ← h4, h]
    · rw [h, h4] at h2
      rw [← h2] at h1
      exact absurd rfl h1.ne
    · rw [← h, h2] at h4
      rw [← h4] at h3
      exact absurd rfl h3.ne
    · refine D.cutPt_inj hce he he'
        (Edge.cutPt_mem_segment hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl))
          (Or.inr ⟨h1, h1'⟩))
        (Edge.cutPt_mem_segment hσ (hce e' he' _ (Or.inl rfl)) (hce e' he' _ (Or.inr rfl))
          (Or.inr ⟨h3, h3'⟩)) ?_
      rw [← h2, ← h4, h]
  subst hee
  exact Option.some.inj (hx.symm.trans hx')

/-- A point where the part of an edge ends and the part of another starts lies on the side
`σ`, strictly between the two sides of the diagram. -/
theorem part_joint_mem (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {x x' : Edge S.Obj}
    (hx : x ∈ D.partEdges σ c) (hx' : x' ∈ D.partEdges σ c) (h : x.tgt = x'.src) :
    Inside σ c x.tgt.1 ∧ D.left < x.tgt.1 ∧ x.tgt.1 < D.right := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  obtain ⟨e', he', hx'⟩ := mem_partEdges.1 hx'
  rcases Edge.part_tgt hx with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ <;>
    rcases Edge.part_src hx' with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩
  · rw [h2]
    exact ⟨h1, D.joint_mem e he e' he' (by rw [← h2, ← h4, h])⟩
  · rw [h, h4] at h2
    rw [← h2] at h1
    exact absurd rfl h1.ne
  · rw [← h, h2] at h4
    rw [← h4] at h3
    exact absurd rfl h3.ne
  · exfalso
    have hee : e = e' := D.cutPt_inj hce he he'
      (Edge.cutPt_mem_segment hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl))
        (Or.inl ⟨h1', h1⟩))
      (Edge.cutPt_mem_segment hσ (hce e' he' _ (Or.inl rfl)) (hce e' he' _ (Or.inr rfl))
        (Or.inr ⟨h3, h3'⟩)) (by rw [← h2, ← h4, h])
    subst hee
    exact h3 h1'

/-- An end of the part of an edge on the side `σ` is an end of the edge; the part has the label
of the edge and is not vertical unless the edge is. -/
theorem exists_edge_of_part_endsAt {x : Edge S.Obj} (hx : x ∈ D.partEdges σ c) {p : ℝ × ℝ}
    (hp : x.EndsAt p) (hin : Inside σ c p.1) :
    ∃ e ∈ D.edges, e.EndsAt p ∧ e.label = x.label ∧ (e.src.1 ≠ e.tgt.1 → x.src.1 ≠ x.tgt.1) := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  refine ⟨e, he, ?_, (Edge.part_label hx).symm, fun h => ?_⟩
  · rcases Edge.endsAt_of_endsAt_part hx hp with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h hin.ne
  · rcases Edge.part_fst_ne hx with rfl | h'
    · exact h
    · exact h'

/-- A fan of edges at a point on the side `σ` is a fan of their parts: an edge that leaves the
side is replaced by its piece up to the line, which leaves the point in the same direction. -/
theorem part_isFan (hσ : σ = 1 ∨ σ = -1) (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {p : ℝ × ℝ} {s : ℝ} {ws : List (S.Obj × ℤ)} (hp : Inside σ c p.1)
    (h : IsFan D.edges p s ws) : IsFan (D.partEdges σ c) p s ws := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  have hq : ∀ y ∈ l, y.1.1 ≠ c := by
    intro y hy
    obtain ⟨-, e, he, hj, -⟩ := h3 y hy
    exact hce e he _ hj.endsAt'
  refine ⟨l.map fun y => (clip σ c p y.1, y.2), ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, ← h1]
    rfl
  · rw [List.pairwise_map]
    refine h2.imp_of_mem ?_
    intro a b ha hb hab
    obtain ⟨t, ht, h5⟩ := clip_sub hσ hp (hq a ha)
    obtain ⟨t', ht', h6⟩ := clip_sub hσ hp (hq b hb)
    rw [h5, h6, cross_smul_smul]
    have h7 := mul_pos ht ht'
    have h8 : s * (t * t' * cross (a.1 - p) (b.1 - p)) =
        t * t' * (s * cross (a.1 - p) (b.1 - p)) := by
      ring
    rw [h8]
    exact mul_neg_of_pos_of_neg h7 hab
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h5, e, he, hj, hl⟩ := h3 y hy
    obtain ⟨t, ht, h6⟩ := clip_sub hσ hp (hq y hy)
    have h7 : (clip σ c p y.1).1 - p.1 = t * (y.1.1 - p.1) := by
      have := congrArg Prod.fst h6
      simpa using this
    refine ⟨?_, ?_⟩
    · show 0 < s * ((clip σ c p y.1).1 - p.1)
      rw [h7]
      have h8 : s * (t * (y.1.1 - p.1)) = t * (s * (y.1.1 - p.1)) := by ring
      rw [h8]
      exact mul_pos ht h5
    · have hin : Inside σ c e.src.1 ∨ Inside σ c e.tgt.1 := by
        rcases hj.endsAt with h | h
        · left; rw [h]; exact hp
        · right; rw [h]; exact hp
      obtain ⟨x, hx⟩ := Edge.exists_part hin
      exact ⟨x, mem_partEdges.2 ⟨e, he, hx⟩,
        Edge.part_joins_clip hσ (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx hj hp,
        (Edge.part_label hx).trans hl⟩
  · intro x hx q' hj hs
    obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
    obtain ⟨q, hjq, rfl⟩ := Edge.exists_joins_of_part_joins hσ (hce e he _ (Or.inl rfl))
      (hce e he _ (Or.inr rfl)) (D.edge_ne e he) hx hj hp
    obtain ⟨t, ht, h6⟩ := clip_sub hσ hp (hce e he _ hjq.endsAt')
    have h7 : (clip σ c p q).1 - p.1 = t * (q.1 - p.1) := by
      have := congrArg Prod.fst h6
      simpa using this
    have h8 : s * (t * (q.1 - p.1)) = t * (s * (q.1 - p.1)) := by ring
    rw [h7, h8] at hs
    have h9 : 0 < s * (q.1 - p.1) := (mul_pos_iff_of_pos_left ht).1 hs
    exact List.mem_map.2 ⟨(q, e.label), h4 e he q hjq h9,
      Prod.ext rfl (Edge.part_label hx).symm⟩

/-- Every point of an edge lies on its part on one of the two sides of the line. -/
theorem exists_part_of_mem_segment (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c)
    {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ x, e.part σ c = some x ∧ p ∈ segment ℝ x.src x.tgt := by
  have hs := hce e he _ (Or.inl rfl)
  have ht := hce e he _ (Or.inr rfl)
  have hs' := inside_neg (c := c) (Or.inl rfl) hs
  have ht' := inside_neg (c := c) (Or.inl rfl) ht
  by_cases h1 : Inside 1 c e.src.1 <;> by_cases h2 : Inside 1 c e.tgt.1
  · exact ⟨1, Or.inl rfl, e, Edge.part_eq_some_iff.2 (Or.inl ⟨h1, h2, rfl⟩), hp⟩
  · have hm := Edge.cutPt_mem_segment (Or.inl rfl) hs ht (Or.inl ⟨h1, h2⟩)
    rcases mem_segment_union hm hp with h | h
    · exact ⟨1, Or.inl rfl, _, Edge.part_eq_some_iff.2 (Or.inr (Or.inl ⟨h1, h2, rfl⟩)), h⟩
    · exact ⟨-1, Or.inr rfl, _, Edge.part_eq_some_iff.2
        (Or.inr (Or.inr ⟨fun h' => hs'.1 h' h1, ht'.2 h2, rfl⟩)), h⟩
  · have hm := Edge.cutPt_mem_segment (Or.inl rfl) hs ht (Or.inr ⟨h1, h2⟩)
    rcases mem_segment_union hm hp with h | h
    · exact ⟨-1, Or.inr rfl, _, Edge.part_eq_some_iff.2
        (Or.inr (Or.inl ⟨hs'.2 h1, fun h' => ht'.1 h' h2, rfl⟩)), h⟩
    · exact ⟨1, Or.inl rfl, _, Edge.part_eq_some_iff.2 (Or.inr (Or.inr ⟨h1, h2, rfl⟩)), h⟩
  · exact ⟨-1, Or.inr rfl, e, Edge.part_eq_some_iff.2 (Or.inl ⟨hs'.2 h1, ht'.2 h2, rfl⟩), hp⟩

/-- On the side `σ`, the end points of the parts of the edges and the boxes are those of the
diagram. -/
theorem part_vertex_iff (hcb : ∀ b ∈ D.boxes, b.1.1 ≠ c) {p : ℝ × ℝ} (hin : Inside σ c p.1) :
    ((∃ x ∈ D.partEdges σ c, x.EndsAt p) ∨ p ∈ (D.partBoxes σ c).map Prod.fst) ↔
      ((∃ e ∈ D.edges, e.EndsAt p) ∨ p ∈ D.boxes.map Prod.fst) := by
  constructor
  · rintro (⟨x, hx, hp⟩ | h)
    · obtain ⟨e, he, h3, -, -⟩ := D.exists_edge_of_part_endsAt hx hp hin
      exact Or.inl ⟨e, he, h3⟩
    · exact Or.inr (D.mem_of_mem_partBoxes h)
  · rintro (⟨e, he, hp⟩ | h)
    · obtain ⟨x, hx, h5, h6⟩ := exists_part_of_endsAt (σ := σ) (c := c) hp hin
      exact Or.inl ⟨x, mem_partEdges.2 ⟨e, he, hx⟩, hp.imp h5 h6⟩
    · exact Or.inr (D.mem_partBoxes_of_mem hcb (Or.inl hin) h)

end Part

/-! ### The crossings of a diagram with a vertical line -/

/-- The heights and labels of the points where the edges of a diagram cross the vertical line
`x = c`, in the order of the edges. -/
noncomputable def cutMarks (D : Diagram S) (c : ℝ) : List (ℝ × S.Obj × ℤ) :=
  D.edges.filterMap (Edge.mark c)

/-- The heights and labels of the points where the edges of a diagram cross the vertical line
`x = c`, from top to bottom. -/
noncomputable def cutList (D : Diagram S) (c : ℝ) : List (ℝ × S.Obj × ℤ) :=
  (D.cutMarks c).mergeSort fun a b => decide (b.1 ≤ a.1)

/-- The crossings of a diagram with a vertical line are the marks of the edges that cross it. -/
theorem mem_cutList {D : Diagram S} {c : ℝ} {y : ℝ × S.Obj × ℤ} : y ∈ D.cutList c ↔
    ∃ e ∈ D.edges, (e.src.1 - c) * (e.tgt.1 - c) < 0 ∧ y = ((e.cutPt c).2, e.label) := by
  unfold cutList cutMarks
  rw [List.mem_mergeSort, List.mem_filterMap]
  simp only [Edge.mark_eq_some_iff]

section Cut

variable (D : Diagram S) {σ c : ℝ}

/-- The crossings of a diagram with a vertical line through no end point of an edge are listed
in strictly decreasing order of their heights. -/
theorem cutList_sorted (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) :
    (D.cutList c).Pairwise fun a b => b.1 < a.1 := by
  have h1 : (D.cutMarks c).Pairwise fun a b => a.1 ≠ b.1 := by
    unfold cutMarks
    refine List.Pairwise.filterMap _ ?_ (List.Pairwise.and_mem.1 D.edges_nodup)
    intro e e' ⟨he, he', hne⟩ y hy y' hy' hyy
    obtain ⟨h2, rfl⟩ := Edge.mark_eq_some_iff.1 hy
    obtain ⟨h3, rfl⟩ := Edge.mark_eq_some_iff.1 hy'
    have hs := hce e he _ (Or.inl rfl)
    have ht := hce e he _ (Or.inr rfl)
    have hs' := hce e' he' _ (Or.inl rfl)
    have ht' := hce e' he' _ (Or.inr rfl)
    refine hne (D.cutPt_inj hce he he'
      (Edge.cutPt_mem_segment (Or.inl rfl) hs ht ((crosses_iff (Or.inl rfl) hs ht).1 h2))
      (Edge.cutPt_mem_segment (Or.inl rfl) hs' ht' ((crosses_iff (Or.inl rfl) hs' ht').1 h3))
      (Prod.ext rfl hyy))
  have h2 : (D.cutList c).Pairwise fun a b => a.1 ≠ b.1 :=
    (List.Perm.pairwise_iff (fun h => Ne.symm h) (List.mergeSort_perm _ _)).2 h1
  have h3 : (D.cutList c).Pairwise fun a b => decide (b.1 ≤ a.1) = true :=
    List.pairwise_mergeSort
      (fun a b d hab hbd => by
        simp only [decide_eq_true_eq] at hab hbd ⊢
        exact le_trans hbd hab)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) _
  exact List.Pairwise.imp₂ (fun a b hab hne => lt_of_le_of_ne (by simpa using hab) (Ne.symm hne))
    h3 h2

/-- An end on the line of the part of an edge is a crossing of the diagram with the line, and
the part is not vertical. -/
theorem mem_cutList_of_part_endsAt (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {x : Edge S.Obj}
    (hx : x ∈ D.partEdges σ c) {p : ℝ × ℝ} (hp : x.EndsAt p) (hpc : p.1 = c) :
    (p.2, x.label) ∈ D.cutList c ∧ x.src.1 ≠ x.tgt.1 := by
  obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
  have hs := hce e he _ (Or.inl rfl)
  have ht := hce e he _ (Or.inr rfl)
  obtain ⟨h1, h2, h3⟩ := Edge.part_endsAt_line hs ht hx hp hpc
  refine ⟨mem_cutList.2 ⟨e, he, (crosses_iff hσ hs ht).2 h2, ?_⟩, h3⟩
  rw [h1, Edge.part_label hx]

/-- At every crossing of the diagram with the line, the part of an edge ends, with the label of
the crossing. -/
theorem exists_part_of_mem_cutList (hσ : σ = 1 ∨ σ = -1)
    (hce : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c) {y : ℝ × S.Obj × ℤ}
    (hy : y ∈ D.cutList c) : ∃ x ∈ D.partEdges σ c, x.EndsAt (c, y.1) ∧ x.label = y.2 := by
  obtain ⟨e, he, h1, rfl⟩ := mem_cutList.1 hy
  have hs := hce e he _ (Or.inl rfl)
  have ht := hce e he _ (Or.inr rfl)
  obtain ⟨x, hx, h2⟩ := Edge.exists_part_endsAt_cutPt ((crosses_iff hσ hs ht).1 h1)
  exact ⟨x, mem_partEdges.2 ⟨e, he, hx⟩, h2, Edge.part_label hx⟩

/-- A vertical line strictly between the two sides that avoids the interior vertices passes
through no end point of an edge. -/
theorem ends_ne_of_vertices (h₁ : D.left < c) (h₂ : c < D.right)
    (hc : ∀ p ∈ D.vertices, p.1 ≠ c) : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → p.1 ≠ c :=
  fun e he p hp hpc => hc p ⟨hpc ▸ h₁, hpc ▸ h₂, Or.inl ⟨e, he, hp⟩⟩ hpc

/-- A vertical line that avoids the interior vertices passes through no box. -/
theorem boxes_ne_of_vertices (hc : ∀ p ∈ D.vertices, p.1 ≠ c) : ∀ b ∈ D.boxes, b.1.1 ≠ c :=
  fun _ hb => hc _ (D.box_mem_vertices hb)

end Cut

/-! ### The two parts of a diagram -/

/-- The part of a diagram on the left of a vertical line that lies strictly between its two
sides and avoids its interior vertices: the parts of the edges and the boxes on the left of the
line, with the inputs of the diagram and, as outputs, the crossings of the diagram with the
line. -/
noncomputable def cutLeft (D : Diagram S) (c : ℝ) (h₁ : D.left < c) (h₂ : c < D.right)
    (hc : ∀ p ∈ D.vertices, p.1 ≠ c) : Diagram S where
  left := D.left
  right := c
  bottom := D.bottom
  top := D.top
  edges := D.partEdges 1 c
  boxes := D.partBoxes 1 c
  ins := D.ins
  outs := D.cutList c
  left_lt_right := h₁
  bottom_lt_top := D.bottom_lt_top
  edges_nodup := D.partEdges_nodup (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc)
  boxes_nodup := D.partBoxes_nodup
  edge_ne := fun x hx => by
    obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
    exact D.part_src_ne_tgt (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) he hx
  edge_runs := fun x hx => D.part_runs (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx
  edge_mem := fun x hx p hp => by
    obtain ⟨⟨h3, -, h5, h6⟩, h7⟩ :=
      D.part_mem (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hp
    refine ⟨h3, ?_, h5, h6⟩
    rcases h7 with h7 | h7
    · exact (inside_one.1 h7).le
    · exact h7.le
  box_mem := fun b hb => by
    obtain ⟨hb, hin⟩ := mem_partBoxes.1 hb
    obtain ⟨h3, -, h5, h6⟩ := D.box_mem b hb
    exact ⟨h3, inside_one.1 hin, h5, h6⟩
  planar := fun x hx x' hx' hne p hp hp' =>
    D.part_planar (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' hne hp hp'
  box_planar := fun b hb x hx hp =>
    D.part_box_planar (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) (mem_partBoxes.1 hb).1 hx hp
  joint_tgt := fun x hx hl hr hb =>
    D.part_joint_tgt (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx (inside_one.2 hr) hl
      (hr.trans h₂) fun h => hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc)
        (Or.inl (inside_one.2 hr)) h)
  joint_src := fun x hx hl hr hb =>
    D.part_joint_src hx (inside_one.2 hr) hl (hr.trans h₂) fun h =>
      hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc) (Or.inl (inside_one.2 hr)) h)
  tgt_inj := fun x hx x' hx' h hb =>
    D.part_tgt_inj (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' h fun h' =>
      hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc)
        (D.part_mem (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx (Or.inr rfl)).2 h')
  src_inj := fun x hx x' hx' h hb =>
    D.part_src_inj (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' h fun h' =>
      hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc)
        (D.part_mem (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx (Or.inl rfl)).2 h')
  joint_mem := fun x hx x' hx' h => by
    obtain ⟨h3, h4, -⟩ :=
      D.part_joint_mem (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' h
    exact ⟨h4, inside_one.1 h3⟩
  ins_sorted := D.ins_sorted
  outs_sorted := D.cutList_sorted (D.ends_ne_of_vertices h₁ h₂ hc)
  ins_edge := fun y hy => by
    obtain ⟨e, he, h3, h4⟩ := D.ins_edge y hy
    obtain ⟨x, hx, h5, h6⟩ := exists_part_of_endsAt (σ := 1) (c := c) h3 (inside_one.2 h₁)
    exact ⟨x, mem_partEdges.2 ⟨e, he, hx⟩, h3.imp h5 h6, (Edge.part_label hx).trans h4⟩
  outs_edge := fun y hy =>
    D.exists_part_of_mem_cutList (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hy
  edge_ins := fun x hx p hp hpl => by
    obtain ⟨e, he, h3, h4, h5⟩ :=
      D.exists_edge_of_part_endsAt hx hp (inside_one.2 (hpl.trans_lt h₁))
    obtain ⟨h6, h7⟩ := D.edge_ins e he p h3 hpl
    exact ⟨h4 ▸ h6, h5 h7⟩
  edge_outs := fun x hx p hp hpc =>
    D.mem_cutList_of_part_endsAt (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hp hpc
  box_side := fun b hb x hx hp => by
    obtain ⟨hb, hin⟩ := mem_partBoxes.1 hb
    obtain ⟨e, he, h3, -, h5⟩ := D.exists_edge_of_part_endsAt hx hp hin
    exact h5 (D.box_side b hb e he h3)
  box_dom := fun b hb =>
    D.part_isFan (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) (mem_partBoxes.1 hb).2
      (D.box_dom b (mem_partBoxes.1 hb).1)
  box_cod := fun b hb =>
    D.part_isFan (Or.inl rfl) (D.ends_ne_of_vertices h₁ h₂ hc) (mem_partBoxes.1 hb).2
      (D.box_cod b (mem_partBoxes.1 hb).1)

/-- The part of a diagram on the right of a vertical line that lies strictly between its two
sides and avoids its interior vertices: the parts of the edges and the boxes on the right of the
line, with the outputs of the diagram and, as inputs, the crossings of the diagram with the
line. -/
noncomputable def cutRight (D : Diagram S) (c : ℝ) (h₁ : D.left < c) (h₂ : c < D.right)
    (hc : ∀ p ∈ D.vertices, p.1 ≠ c) : Diagram S where
  left := c
  right := D.right
  bottom := D.bottom
  top := D.top
  edges := D.partEdges (-1) c
  boxes := D.partBoxes (-1) c
  ins := D.cutList c
  outs := D.outs
  left_lt_right := h₂
  bottom_lt_top := D.bottom_lt_top
  edges_nodup := D.partEdges_nodup (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc)
  boxes_nodup := D.partBoxes_nodup
  edge_ne := fun x hx => by
    obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
    exact D.part_src_ne_tgt (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) he hx
  edge_runs := fun x hx => D.part_runs (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx
  edge_mem := fun x hx p hp => by
    obtain ⟨⟨-, h4, h5, h6⟩, h7⟩ :=
      D.part_mem (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hp
    refine ⟨?_, h4, h5, h6⟩
    rcases h7 with h7 | h7
    · exact (inside_neg_one.1 h7).le
    · exact h7.ge
  box_mem := fun b hb => by
    obtain ⟨hb, hin⟩ := mem_partBoxes.1 hb
    obtain ⟨-, h4, h5, h6⟩ := D.box_mem b hb
    exact ⟨inside_neg_one.1 hin, h4, h5, h6⟩
  planar := fun x hx x' hx' hne p hp hp' =>
    D.part_planar (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' hne hp hp'
  box_planar := fun b hb x hx hp =>
    D.part_box_planar (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) (mem_partBoxes.1 hb).1 hx hp
  joint_tgt := fun x hx hl hr hb =>
    D.part_joint_tgt (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx (inside_neg_one.2 hl)
      (h₁.trans hl) hr fun h => hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc)
        (Or.inl (inside_neg_one.2 hl)) h)
  joint_src := fun x hx hl hr hb =>
    D.part_joint_src hx (inside_neg_one.2 hl) (h₁.trans hl) hr fun h =>
      hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc) (Or.inl (inside_neg_one.2 hl)) h)
  tgt_inj := fun x hx x' hx' h hb =>
    D.part_tgt_inj (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' h fun h' =>
      hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc)
        (D.part_mem (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx (Or.inr rfl)).2 h')
  src_inj := fun x hx x' hx' h hb =>
    D.part_src_inj (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' h fun h' =>
      hb (D.mem_partBoxes_of_mem (D.boxes_ne_of_vertices hc)
        (D.part_mem (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx (Or.inl rfl)).2 h')
  joint_mem := fun x hx x' hx' h => by
    obtain ⟨h3, -, h5⟩ :=
      D.part_joint_mem (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hx' h
    exact ⟨inside_neg_one.1 h3, h5⟩
  ins_sorted := D.cutList_sorted (D.ends_ne_of_vertices h₁ h₂ hc)
  outs_sorted := D.outs_sorted
  ins_edge := fun y hy =>
    D.exists_part_of_mem_cutList (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hy
  outs_edge := fun y hy => by
    obtain ⟨e, he, h3, h4⟩ := D.outs_edge y hy
    obtain ⟨x, hx, h5, h6⟩ := exists_part_of_endsAt (σ := -1) (c := c) h3 (inside_neg_one.2 h₂)
    exact ⟨x, mem_partEdges.2 ⟨e, he, hx⟩, h3.imp h5 h6, (Edge.part_label hx).trans h4⟩
  edge_ins := fun x hx p hp hpc =>
    D.mem_cutList_of_part_endsAt (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) hx hp hpc
  edge_outs := fun x hx p hp hpr => by
    obtain ⟨e, he, h3, h4, h5⟩ :=
      D.exists_edge_of_part_endsAt hx hp (inside_neg_one.2 (h₂.trans_eq hpr.symm))
    obtain ⟨h6, h7⟩ := D.edge_outs e he p h3 hpr
    exact ⟨h4 ▸ h6, h5 h7⟩
  box_side := fun b hb x hx hp => by
    obtain ⟨hb, hin⟩ := mem_partBoxes.1 hb
    obtain ⟨e, he, h3, -, h5⟩ := D.exists_edge_of_part_endsAt hx hp hin
    exact h5 (D.box_side b hb e he h3)
  box_dom := fun b hb =>
    D.part_isFan (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) (mem_partBoxes.1 hb).2
      (D.box_dom b (mem_partBoxes.1 hb).1)
  box_cod := fun b hb =>
    D.part_isFan (Or.inr rfl) (D.ends_ne_of_vertices h₁ h₂ hc) (mem_partBoxes.1 hb).2
      (D.box_cod b (mem_partBoxes.1 hb).1)

/-- A diagram is cut by a vertical line that lies strictly between its two sides and avoids its
interior vertices: it has the same picture as the part on the left of the line followed by the
part on the right, and the interior vertices of the two parts are those of the diagram on the
left and on the right of the line. -/
theorem exists_cut (D : Diagram S) (c : ℝ) (h₁ : D.left < c) (h₂ : c < D.right)
    (hc : ∀ p ∈ D.vertices, p.1 ≠ c) :
    ∃ (D₁ D₂ : Diagram S) (h : D₁.right = D₂.left) (h' : D₁.outs = D₂.ins),
      D₁.left = D.left ∧ D₁.right = c ∧ D₂.right = D.right ∧
      D.SamePicture (hcomp D₁ D₂ h h') ∧
      D₁.vertices = {p | p ∈ D.vertices ∧ p.1 < c} ∧
      D₂.vertices = {p | p ∈ D.vertices ∧ c < p.1} := by
  have hce := D.ends_ne_of_vertices h₁ h₂ hc
  have hcb := D.boxes_ne_of_vertices hc
  refine ⟨D.cutLeft c h₁ h₂ hc, D.cutRight c h₁ h₂ hc, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun b => ?_, fun p w => ?_⟩
    · show b ∈ D.boxes ↔ b ∈ D.partBoxes 1 c ++ D.partBoxes (-1) c
      rw [List.mem_append, mem_partBoxes, mem_partBoxes, inside_one, inside_neg_one]
      constructor
      · intro hb
        rcases lt_or_gt_of_ne (hcb b hb) with h | h
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨hb, h⟩
      · rintro (⟨hb, -⟩ | ⟨hb, -⟩) <;> exact hb
    · show (∃ e ∈ D.edges, e.label = w ∧ p ∈ segment ℝ e.src e.tgt) ↔
        ∃ e ∈ D.partEdges 1 c ++ D.partEdges (-1) c, e.label = w ∧ p ∈ segment ℝ e.src e.tgt
      constructor
      · rintro ⟨e, he, rfl, hp⟩
        obtain ⟨σ, hσ, x, hx, hpx⟩ := D.exists_part_of_mem_segment hce he hp
        refine ⟨x, ?_, Edge.part_label hx, hpx⟩
        rcases hσ with rfl | rfl
        · exact List.mem_append_left _ (mem_partEdges.2 ⟨e, he, hx⟩)
        · exact List.mem_append_right _ (mem_partEdges.2 ⟨e, he, hx⟩)
      · rintro ⟨x, hx, rfl, hp⟩
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
          exact ⟨e, he, (Edge.part_label hx).symm, Edge.part_segment_subset (Or.inl rfl)
            (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx hp⟩
        · obtain ⟨e, he, hx⟩ := mem_partEdges.1 hx
          exact ⟨e, he, (Edge.part_label hx).symm, Edge.part_segment_subset (Or.inr rfl)
            (hce e he _ (Or.inl rfl)) (hce e he _ (Or.inr rfl)) hx hp⟩
  · ext p
    constructor
    · rintro ⟨hl, hr, h⟩
      exact ⟨⟨hl, hr.trans h₂, (D.part_vertex_iff hcb (inside_one.2 hr)).1 h⟩, hr⟩
    · rintro ⟨⟨hl, -, h⟩, hr⟩
      exact ⟨hl, hr, (D.part_vertex_iff hcb (inside_one.2 hr)).2 h⟩
  · ext p
    constructor
    · rintro ⟨hl, hr, h⟩
      exact ⟨⟨h₁.trans hl, hr, (D.part_vertex_iff hcb (inside_neg_one.2 hl)).1 h⟩, hl⟩
    · rintro ⟨⟨-, hr, h⟩, hl⟩
      exact ⟨hl, hr, (D.part_vertex_iff hcb (inside_neg_one.2 hl)).2 h⟩

end Diagram

end Autonomous
