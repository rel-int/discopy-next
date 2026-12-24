/-
The sweep of a valid configuration at a generic tilt is a typed path.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.Autonomous.Segment
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Max

/-!
# The sweep of a valid configuration is a path

For a configuration that is valid for the sweep lines of a generic tilt, the sweep is a path of
the word category from the labels of the inputs to the labels of the outputs
(`Cfg.Valid.isPath_sweepAt`).  More precisely, at every level that lies between the inputs and
the outputs and is not the level of an inner vertex, the slabs of the events passed so far form
a path from the domain to the labels of the cut at that level (`Static.isPath_of_good`); in
particular the number of strands after these slabs is the number of edges that the sweep line
crosses (`Cfg.Valid.length_foldState`).

The proof is an induction over the inner vertices in the order of their levels: the first cut
is the list of the edges at the inputs, passing a vertex replaces the edges that end at it by
the edges that start at it (`Static.Strip.exists_decomp`), and the last cut is the list of the
edges at the outputs.

The sections of this file are: the heights at which a line meets the sweep lines
(`Static.lineHgt`); the cut of a valid configuration at a level, the list of the edges that
cross the sweep line of that level (`Static.IsCut`); the two fans of edges at an inner vertex
(`Static.exists_fans`); the change of the cut when the sweep line passes an inner vertex
(`Static.Strip.exists_decomp`); the first and the last cut (`Static.IsCut.map_lab_of_ins`,
`Static.IsCut.map_lab_of_outs`); the induction.
-/

section Heights

/-!
## Heights on the sweep lines

A line of the plane that is not a sweep line meets the sweep line of each level `c` in one
point; `Static.lineHgt δ c a b` is the height (second coordinate) of that point for the line
through `a` and `b`.  It is an affine function of the level, the point lies on the segment from
`a` to `b` when `c` is between the levels of `a` and `b`, and the side of the line on which a
point `p` lies is read off from the height of the line at the level of `p`
(`Static.cross_eq_mul`).

The section also contains the facts on lists that are used to compare the lists of edges met by
two sweep lines: uniqueness of a list ordered by a relation with given members, and the
splitting of a list ordered by a real function at a value.
-/

namespace Autonomous

namespace Static

universe u

/-! ### Lists -/

/-- Two lists ordered by a relation that is asymmetric on the members of the first one, with the
same members, are equal. -/
theorem eq_of_pairwise_of_mem_iff {β : Type*} {r : β → β → Prop} {l₁ l₂ : List β}
    (hr : ∀ a ∈ l₁, ∀ b ∈ l₁, r a b → r b a → False) (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r)
    (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  have hn₁ : l₁.Nodup := h₁.imp_of_mem fun {a b} ha _ hab heq => by
    subst heq
    exact hr a ha a ha hab hab
  have hn₂ : l₂.Nodup := h₂.imp_of_mem fun {a b} ha _ hab heq => by
    subst heq
    exact hr a ((h a).2 ha) a ((h a).2 ha) hab hab
  have hp : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hn₁ hn₂).2 h
  exact hp.eq_of_pairwise (fun a b ha hb hab hba => (hr a ha b ((h b).2 hb) hab hba).elim) h₁ h₂

/-- A list on which a real function is weakly decreasing splits into the part where the
function is above a value, the part where it takes the value, and the part where it is below
the value. -/
theorem eq_filter_append_of_pairwise {β : Type*} (φ : β → ℝ) (a : ℝ) {l : List β}
    (h : l.Pairwise fun x y => φ y ≤ φ x) :
    l = l.filter (fun x => a < φ x) ++ (l.filter (fun x => φ x = a) ++
      l.filter (fun x => φ x < a)) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at h
    have ih' := ih h.2
    rcases lt_trichotomy a (φ x) with hx | hx | hx
    · have e1 : (x :: t).filter (fun x => a < φ x) = x :: t.filter (fun x => a < φ x) :=
        List.filter_cons_of_pos (by simpa using hx)
      have e2 : (x :: t).filter (fun x => φ x = a) = t.filter (fun x => φ x = a) :=
        List.filter_cons_of_neg (by simpa using hx.ne')
      have e3 : (x :: t).filter (fun x => φ x < a) = t.filter (fun x => φ x < a) :=
        List.filter_cons_of_neg (by simpa using hx.le)
      rw [e1, e2, e3, List.cons_append, ← ih']
    · have e1 : (x :: t).filter (fun x => a < φ x) = t.filter (fun x => a < φ x) :=
        List.filter_cons_of_neg (by simpa using hx.ge)
      have e2 : (x :: t).filter (fun x => φ x = a) = x :: t.filter (fun x => φ x = a) :=
        List.filter_cons_of_pos (by simpa using hx.symm)
      have e3 : (x :: t).filter (fun x => φ x < a) = t.filter (fun x => φ x < a) :=
        List.filter_cons_of_neg (by simpa using hx.le)
      have h4 : t.filter (fun x => a < φ x) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using (h.1 y hy).trans hx.ge
      rw [h4, List.nil_append] at ih'
      rw [e1, e2, e3, h4, List.nil_append, List.cons_append, ← ih']
    · have h1 : ∀ y ∈ t, φ y < a := fun y hy => (h.1 y hy).trans_lt hx
      have e1 : (x :: t).filter (fun x => a < φ x) = t.filter (fun x => a < φ x) :=
        List.filter_cons_of_neg (by simpa using hx.le)
      have e2 : (x :: t).filter (fun x => φ x = a) = t.filter (fun x => φ x = a) :=
        List.filter_cons_of_neg (by simpa using hx.ne)
      have e3 : (x :: t).filter (fun x => φ x < a) = x :: t.filter (fun x => φ x < a) :=
        List.filter_cons_of_pos (by simpa using hx)
      have h4 : t.filter (fun x => a < φ x) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using (h1 y hy).le
      have h5 : t.filter (fun x => φ x = a) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using (h1 y hy).ne
      rw [h4, h5, List.nil_append, List.nil_append] at ih'
      rw [e1, e2, e3, h4, h5, List.nil_append, List.nil_append, ← ih']

/-- The length of a list without repetitions whose members are the members of another list
without repetitions that satisfy a condition. -/
theorem length_eq_countP {β : Type*} {l es : List β} {P : β → Bool} (hl : l.Nodup)
    (hes : es.Nodup) (h : ∀ e, e ∈ l ↔ e ∈ es ∧ P e = true) : l.length = es.countP P := by
  rw [List.countP_eq_length_filter]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup hl (hes.filter _)).2 fun e => ?_)
  rw [h, List.mem_filter]

/-! ### Heights -/

/-- The height at which the line through the points `a` and `b` meets the sweep line of level
`c` and tilt `δ`. -/
noncomputable def lineHgt (δ c : ℝ) (a b : ℝ × ℝ) : ℝ :=
  a.2 + (c - lev δ a) / (lev δ b - lev δ a) * (b.2 - a.2)

/-- The height of a line does not depend on the order of the two points that span it. -/
theorem lineHgt_comm {δ : ℝ} (c : ℝ) {a b : ℝ × ℝ} (h : lev δ a ≠ lev δ b) :
    lineHgt δ c a b = lineHgt δ c b a := by
  have h1 : lev δ b - lev δ a ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : lev δ a - lev δ b ≠ 0 := sub_ne_zero.2 h
  unfold lineHgt
  field_simp
  ring

/-- At the level of its first point the line has the height of that point. -/
theorem lineHgt_left (δ : ℝ) (a b : ℝ × ℝ) : lineHgt δ (lev δ a) a b = a.2 := by
  simp [lineHgt]

/-- At the level of its second point the line has the height of that point. -/
theorem lineHgt_right {δ : ℝ} {a b : ℝ × ℝ} (h : lev δ a ≠ lev δ b) :
    lineHgt δ (lev δ b) a b = b.2 := by
  rw [lineHgt_comm _ h, lineHgt_left]

/-- The side of the line through `a` and `b` on which a point `p` lies, in terms of the height
of the line at the level of `p`. -/
theorem cross_eq_mul {δ : ℝ} {a b : ℝ × ℝ} (h : lev δ a ≠ lev δ b) (p : ℝ × ℝ) :
    cross (b - a) (p - a) = (lev δ b - lev δ a) * (p.2 - lineHgt δ (lev δ p) a b) := by
  have h1 : lev δ b - lev δ a ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : (lev δ b - lev δ a) * ((lev δ p - lev δ a) / (lev δ b - lev δ a) * (b.2 - a.2)) =
      (lev δ p - lev δ a) * (b.2 - a.2) := by
    field_simp
  unfold lineHgt
  rw [mul_sub, mul_add, h2]
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The height of a line is an affine function of the level. -/
theorem lineHgt_affine (δ s t μ : ℝ) (a b : ℝ × ℝ) :
    lineHgt δ (s + μ * (t - s)) a b =
      lineHgt δ s a b + μ * (lineHgt δ t a b - lineHgt δ s a b) := by
  unfold lineHgt
  ring

/-- The point of the line through `a` and `b` on the sweep line of a level between the levels
of `a` and `b` lies on the segment from `a` to `b`. -/
theorem mem_segment_lineHgt {δ c : ℝ} {a b : ℝ × ℝ} (h : lev δ a ≠ lev δ b)
    (hc : c ∈ Set.uIcc (lev δ a) (lev δ b)) :
    (c - δ * lineHgt δ c a b, lineHgt δ c a b) ∈ segment ℝ a b := by
  have h1 : lev δ b - lev δ a ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : (c - lev δ a) / (lev δ b - lev δ a) * (lev δ b - lev δ a) = c - lev δ a :=
    div_mul_cancel₀ _ h1
  rw [mem_segment_iff_exists]
  refine ⟨(c - lev δ a) / (lev δ b - lev δ a), ?_, ?_, ?_, rfl⟩
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [Set.uIcc_of_le h'.le] at hc
      exact div_nonneg (sub_nonneg.2 hc.1) (sub_pos.2 h').le
    · rw [Set.uIcc_of_ge h'.le] at hc
      exact div_nonneg_of_nonpos (sub_nonpos.2 hc.2) (sub_neg.2 h').le
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [Set.uIcc_of_le h'.le] at hc
      exact (div_le_one (sub_pos.2 h')).2 (by linarith [hc.2])
    · rw [Set.uIcc_of_ge h'.le] at hc
      exact (div_le_one_of_neg (sub_neg.2 h')).2 (by linarith [hc.1])
  · simp only [lineHgt]
    simp only [lev] at h2 ⊢
    linear_combination -h2

/-- The level of the point of height `y` on the sweep line of level `c`. -/
theorem lev_mk (δ c y : ℝ) : lev δ (c - δ * y, y) = c := by
  simp [lev]

/-- The difference of the heights of two lines through a point `p`, at a level `c`, in terms of
the cross product of their directions. -/
theorem lineHgt_sub_lineHgt {δ : ℝ} (c : ℝ) {p q₁ q₂ : ℝ × ℝ} (h₁ : lev δ p ≠ lev δ q₁)
    (h₂ : lev δ p ≠ lev δ q₂) :
    (lineHgt δ c p q₁ - lineHgt δ c p q₂) * ((lev δ q₁ - lev δ p) * (lev δ q₂ - lev δ p)) =
      -(c - lev δ p) * cross (q₁ - p) (q₂ - p) := by
  have h1 : lev δ q₁ - lev δ p ≠ 0 := sub_ne_zero.2 h₁.symm
  have h2 : lev δ q₂ - lev δ p ≠ 0 := sub_ne_zero.2 h₂.symm
  unfold lineHgt
  field_simp
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub]
  ring

end Static

end Autonomous

end Heights

section Cuts

/-!
## Cuts of a valid configuration

For a configuration that is valid for the sweep lines of a generic tilt `δ`, every edge has its
two end points on different sweep lines.  The cut at a level `c` is the list of the edges that
cross the sweep line of level `c`, ordered from top to bottom by the height at which they meet
it (`Static.IsCut`).  It exists and is unique.

The order of two edges in the cuts at two levels can only differ if the edges have a common end
point at a level in between (`Static.exists_endsAt_of_swap`): where the difference of the
heights, an affine function of the level, vanishes, the edges have a common point, and distinct
edges of a valid configuration only meet in common end points.
-/

namespace Autonomous

namespace Static

universe u

/-- In a list ordered by a relation, two distinct members are related in one of the two
orders. -/
theorem pairwise_or {β : Type*} {R : β → β → Prop} {l : List β} (h : l.Pairwise R) {a b : β}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  have : Std.Symm (fun a b => R a b ∨ R b a) := ⟨fun _ _ h => h.symm⟩
  exact (h.imp (S := fun a b => R a b ∨ R b a) Or.inl).forall ha hb hab

/-- The cross product of a vector with itself vanishes. -/
theorem cross_self (v : ℝ × ℝ) : cross v v = 0 := by
  simp only [cross]
  ring

/-- The cross product with the zero vector vanishes. -/
theorem cross_zero_right (v : ℝ × ℝ) : cross v 0 = 0 := by
  simp [cross]

/-- The cross product is antisymmetric. -/
theorem cross_comm (u v : ℝ × ℝ) : cross u v = -cross v u := by
  simp only [cross]
  ring

/-- The zero vector does not run forward. -/
theorem not_fwd_zero (δ : ℝ) : ¬ Fwd δ (0 : ℝ × ℝ) := by
  simp [Fwd, lev]

section Edge

variable {α : Type u} {δ : ℝ}

/-- The height at which the line of the edge meets the sweep line of level `c`. -/
noncomputable def hgt (δ c : ℝ) (e : Edge α) : ℝ := lineHgt δ c e.src e.tgt

/-- The sweep line of level `c` meets the edge between its two end points. -/
def Crosses (δ c : ℝ) (e : Edge α) : Prop :=
  (lev δ e.src < c ∧ c < lev δ e.tgt) ∨ (lev δ e.tgt < c ∧ c < lev δ e.src)

/-- The label of an edge: its object variable and its winding number `ν e`. -/
def lab (ν : Edge α → ℤ) (e : Edge α) : α × ℤ := (e.obj, ν e)

/-- An edge joins its source and its target. -/
theorem joins_src_tgt (e : Edge α) : e.Joins e.src e.tgt := Or.inl ⟨rfl, rfl⟩

/-- An edge joins its target and its source. -/
theorem joins_tgt_src (e : Edge α) : e.Joins e.tgt e.src := Or.inr ⟨rfl, rfl⟩

/-- An edge that joins `p` and `q` joins `q` and `p`. -/
theorem joins_symm {e : Edge α} {p q : ℝ × ℝ} (h : e.Joins p q) : e.Joins q p := Or.symm h

/-- An edge that joins `p` and `q` ends at `p`. -/
theorem endsAt_of_joins {e : Edge α} {p q : ℝ × ℝ} (h : e.Joins p q) : e.EndsAt p := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- An edge that ends at `p` joins `p` and another point. -/
theorem exists_joins_of_endsAt {e : Edge α} {p : ℝ × ℝ} (h : e.EndsAt p) :
    ∃ q, e.Joins p q ∧ e.EndsAt q := by
  rcases h with h | h
  · exact ⟨e.tgt, Or.inl ⟨h, rfl⟩, Or.inr rfl⟩
  · exact ⟨e.src, Or.inr ⟨rfl, h⟩, Or.inl rfl⟩

/-- The height of an edge that joins `a` and `b` is the height of the line through `a` and
`b`. -/
theorem hgt_of_joins {e : Edge α} {a b : ℝ × ℝ} (h : e.Joins a b) (hab : lev δ a ≠ lev δ b)
    (c : ℝ) : hgt δ c e = lineHgt δ c a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hgt, h1, h2]
  · rw [hgt, h1, h2, lineHgt_comm _ hab.symm]

/-- At the level of one of its end points an edge has the height of that point. -/
theorem hgt_of_endsAt {e : Edge α} {q : ℝ × ℝ} (h : e.EndsAt q)
    (hne : lev δ e.src ≠ lev δ e.tgt) : hgt δ (lev δ q) e = q.2 := by
  rcases h with h | h
  · rw [← h]
    exact lineHgt_left _ _ _
  · rw [← h]
    exact lineHgt_right hne

/-- A level at which the sweep line crosses an edge lies between the levels of its ends. -/
theorem Crosses.mem_uIcc {c : ℝ} {e : Edge α} (h : Crosses δ c e) :
    c ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
  · exact Set.mem_uIcc.2 (Or.inr ⟨h1.le, h2.le⟩)

/-- A sweep line that crosses an edge does not pass through its end points. -/
theorem Crosses.lev_ne {c : ℝ} {e : Edge α} (h : Crosses δ c e) {q : ℝ × ℝ} (hq : e.EndsAt q) :
    lev δ q ≠ c := by
  rcases hq with rfl | rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1.ne
  · exact h2.ne'
  · exact h2.ne'
  · exact h1.ne

/-- An edge whose ends lie on the two sides of a sweep line crosses it. -/
theorem crosses_of_joins {c : ℝ} {e : Edge α} {a b : ℝ × ℝ} (h : e.Joins a b) (ha : lev δ a < c)
    (hb : c < lev δ b) : Crosses δ c e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1 ▸ ha, h2 ▸ hb⟩
  · exact Or.inr ⟨h2 ▸ ha, h1 ▸ hb⟩

/-- An edge that joins `a` and `b` meets the sweep lines of the levels between those of `a`
and `b`. -/
theorem mem_uIcc_of_joins {e : Edge α} {a b : ℝ × ℝ} (hj : e.Joins a b) {x : ℝ}
    (h1 : lev δ a ≤ x) (h2 : x ≤ lev δ b) : x ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt) := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Set.mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
  · exact Set.mem_uIcc.2 (Or.inr ⟨h1, h2⟩)

/-- The two points joined by an edge that crosses a sweep line lie on the two sides of the
line. -/
theorem Crosses.of_joins {c : ℝ} {e : Edge α} (h : Crosses δ c e) {a b : ℝ × ℝ}
    (hj : e.Joins a b) : (lev δ a < c ∧ c < lev δ b) ∨ (lev δ b < c ∧ c < lev δ a) := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- An edge that crosses a sweep line joins a point before the line and a point after it. -/
theorem Crosses.exists_joins {c : ℝ} {e : Edge α} (h : Crosses δ c e) :
    ∃ a b, e.Joins a b ∧ lev δ a < c ∧ c < lev δ b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e.src, e.tgt, joins_src_tgt e, h1, h2⟩
  · exact ⟨e.tgt, e.src, joins_tgt_src e, h1, h2⟩

end Edge

section Valid

variable {S : Signature.{u}} {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}

/-- The two ends of an edge of a valid configuration are distinct. -/
theorem src_ne_tgt (h : C.Valid δ ν) {e : Edge S.Obj} (he : e ∈ C.edges) : e.src ≠ e.tgt := by
  intro heq
  have h1 := h.runs e he
  rw [heq, sub_self] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact not_fwd_zero δ h1
  · exact not_fwd_zero δ (by simpa using h1)

/-- The two points joined by an edge of a valid configuration are distinct. -/
theorem ne_of_joins (h : C.Valid δ ν) {e : Edge S.Obj} (he : e ∈ C.edges) {p q : ℝ × ℝ}
    (hj : e.Joins p q) : p ≠ q := by
  rintro rfl
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact src_ne_tgt h he (h1.trans h2.symm)

/-- The end points of the edges are vertices. -/
theorem isVertex_of_endsAt {e : Edge S.Obj} (he : e ∈ C.edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    C.IsVertex p := Or.inl ⟨e, he, hp⟩

/-- No edge of a valid configuration joins two input points. -/
theorem not_isIn_of_joins (h : C.Valid δ ν) {e : Edge S.Obj} (he : e ∈ C.edges) {p q : ℝ × ℝ}
    (hj : e.Joins p q) (hp : C.IsIn p) : ¬ C.IsIn q := by
  intro hq
  have hpq := ne_of_joins h he hj
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
  have hne : a ≠ b := fun hab => hpq (by rw [hab])
  rcases pairwise_or h.ins_order ha hb hne with h1 | h1
  · have h2 := (h1 b.1 a.1 ⟨e, he, hj⟩ ⟨e, he, joins_symm hj⟩).1
    rw [cross_self] at h2
    exact lt_irrefl _ h2
  · have h2 := (h1 a.1 b.1 ⟨e, he, joins_symm hj⟩ ⟨e, he, hj⟩).1
    rw [cross_self] at h2
    exact lt_irrefl _ h2

/-- No edge of a valid configuration joins two output points. -/
theorem not_isOut_of_joins (h : C.Valid δ ν) {e : Edge S.Obj} (he : e ∈ C.edges) {p q : ℝ × ℝ}
    (hj : e.Joins p q) (hp : C.IsOut p) : ¬ C.IsOut q := by
  intro hq
  have hpq := ne_of_joins h he hj
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
  have hne : a ≠ b := fun hab => hpq (by rw [hab])
  rcases pairwise_or h.outs_order ha hb hne with h1 | h1
  · have h2 := (h1 b.1 a.1 ⟨e, he, hj⟩ ⟨e, he, joins_symm hj⟩).1
    rw [sub_self, cross_zero_right] at h2
    exact lt_irrefl _ h2
  · have h2 := (h1 a.1 b.1 ⟨e, he, joins_symm hj⟩ ⟨e, he, hj⟩).1
    rw [sub_self, cross_zero_right] at h2
    exact lt_irrefl _ h2

/-- An input point is passed before every vertex that is not an input point. -/
theorem lev_lt_of_isIn (h : C.Valid δ ν) {p q : ℝ × ℝ} (hp : C.IsIn p) (hq : C.IsVertex q)
    (hq' : ¬ C.IsIn q) : lev δ p < lev δ q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact h.ins_before a ha q hq hq'

/-- An output point is passed after every vertex that is not an output point. -/
theorem lev_lt_of_isOut (h : C.Valid δ ν) {p q : ℝ × ℝ} (hp : C.IsOut p) (hq : C.IsVertex q)
    (hq' : ¬ C.IsOut q) : lev δ q < lev δ p := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact h.outs_after a ha q hq hq'

/-- The two points joined by an edge of a valid configuration at a generic tilt lie on
different sweep lines. -/
theorem lev_ne_of_joins (h : C.Valid δ ν) (hg : C.Generic δ) {e : Edge S.Obj} (he : e ∈ C.edges)
    {p q : ℝ × ℝ} (hj : e.Joins p q) : lev δ p ≠ lev δ q := by
  have hp : C.IsVertex p := isVertex_of_endsAt he (endsAt_of_joins hj)
  have hq : C.IsVertex q := isVertex_of_endsAt he (endsAt_of_joins (joins_symm hj))
  by_cases h1 : C.IsIn p
  · exact (lev_lt_of_isIn h h1 hq (not_isIn_of_joins h he hj h1)).ne
  by_cases h2 : C.IsIn q
  · exact (lev_lt_of_isIn h h2 hp h1).ne'
  by_cases h3 : C.IsOut p
  · exact (lev_lt_of_isOut h h3 hq (not_isOut_of_joins h he hj h3)).ne'
  by_cases h4 : C.IsOut q
  · exact (lev_lt_of_isOut h h4 hp h3).ne
  exact fun hl => ne_of_joins h he hj (hg p q ⟨hp, h1, h3⟩ ⟨hq, h2, h4⟩ hl)

/-- The two ends of an edge of a valid configuration at a generic tilt lie on different sweep
lines. -/
theorem lev_src_ne_lev_tgt (h : C.Valid δ ν) (hg : C.Generic δ) {e : Edge S.Obj}
    (he : e ∈ C.edges) : lev δ e.src ≠ lev δ e.tgt :=
  lev_ne_of_joins h hg he (joins_src_tgt e)

/-- At a generic tilt no other vertex lies on the sweep line of an inner vertex. -/
theorem lev_ne_of_isInner (h : C.Valid δ ν) (hg : C.Generic δ) {p q : ℝ × ℝ} (hp : C.IsInner p)
    (hq : C.IsVertex q) (hne : q ≠ p) : lev δ q ≠ lev δ p := by
  by_cases h1 : C.IsIn q
  · exact (lev_lt_of_isIn h h1 hp.1 hp.2.1).ne
  by_cases h2 : C.IsOut q
  · exact (lev_lt_of_isOut h h2 hp.1 hp.2.2).ne'
  exact fun hl => hne (hg q p ⟨hq, h1, h2⟩ hp hl)

/-- An input or output point is not a box. -/
theorem not_isBox_of_isIn_or_isOut (h : C.Valid δ ν) {p : ℝ × ℝ} (hp : C.IsIn p ∨ C.IsOut p) :
    ¬ C.IsBox p := by
  intro hb
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
  rcases hp with hp | hp
  · exact (h.box_inner b hb').1 hp
  · exact (h.box_inner b hb').2 hp

/-- At most one edge ends at an input or output point. -/
theorem eq_of_endsAt_of_isIn_or_isOut (h : C.Valid δ ν) {e e' : Edge S.Obj} (he : e ∈ C.edges)
    (he' : e' ∈ C.edges) {p : ℝ × ℝ} (hp : C.IsIn p ∨ C.IsOut p) (h1 : e.EndsAt p)
    (h2 : e'.EndsAt p) : e = e' := by
  have hb := not_isBox_of_isIn_or_isOut h hp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h.src_inj e he e' he' (h1.trans h2.symm) (h1 ▸ hb)
  · have h3 := h.joint_inner e' he' e he (h2.trans h1.symm)
    rw [h2] at h3
    rcases hp with hp | hp
    · exact (h3.1 hp).elim
    · exact (h3.2 hp).elim
  · have h3 := h.joint_inner e he e' he' (h1.trans h2.symm)
    rw [h1] at h3
    rcases hp with hp | hp
    · exact (h3.1 hp).elim
    · exact (h3.2 hp).elim
  · exact h.tgt_inj e he e' he' (h1.trans h2.symm) (h1 ▸ hb)

/-- At an inner vertex that is not a box exactly one edge ends and exactly one edge starts, and
the two edges satisfy the law of the winding numbers. -/
theorem exists_joint (h : C.Valid δ ν) {p : ℝ × ℝ} (hp : C.IsInner p) (hb : ¬ C.IsBox p) :
    ∃ e ∈ C.edges, ∃ e' ∈ C.edges, e.tgt = p ∧ e'.src = p ∧ e'.obj = e.obj ∧
      Turn (e.tgt - e.src) (ν e) (e'.tgt - e'.src) (ν e') ∧
      (∀ f ∈ C.edges, f.tgt = p → f = e) ∧ ∀ f ∈ C.edges, f.src = p → f = e' := by
  have key : ∀ e ∈ C.edges, e.tgt = p → ∃ e ∈ C.edges, ∃ e' ∈ C.edges, e.tgt = p ∧ e'.src = p ∧
      e'.obj = e.obj ∧ Turn (e.tgt - e.src) (ν e) (e'.tgt - e'.src) (ν e') ∧
      (∀ f ∈ C.edges, f.tgt = p → f = e) ∧ ∀ f ∈ C.edges, f.src = p → f = e' := by
    intro e he het
    obtain ⟨e', he', h1, h2, h3⟩ := h.joint_tgt e he (het ▸ hb) (het ▸ hp.2.1) (het ▸ hp.2.2)
    refine ⟨e, he, e', he', het, h1.trans het, h2, h3, fun f hf hft => ?_, fun f hf hfs => ?_⟩
    · exact h.tgt_inj f hf e he (hft.trans het.symm) (hft ▸ hb)
    · exact h.src_inj f hf e' he' (hfs.trans (h1.trans het).symm) (hfs ▸ hb)
  rcases hp.1 with ⟨f, hf, hfp | hfp⟩ | hbox
  · obtain ⟨e, he, het⟩ := h.joint_src f hf (hfp ▸ hb) (hfp ▸ hp.2.1) (hfp ▸ hp.2.2)
    exact key e he (het.trans hfp)
  · exact key f hf hfp
  · exact (hb hbox).elim

/-- A vertex of a valid configuration that lies on an edge is an end point of that edge. -/
theorem endsAt_of_mem_segment (h : C.Valid δ ν) {p : ℝ × ℝ} (hp : C.IsVertex p) {e : Edge S.Obj}
    (he : e ∈ C.edges) (hmem : p ∈ segment ℝ e.src e.tgt) : e.EndsAt p := by
  rcases hp with ⟨f, hf, hfp⟩ | hbox
  · by_cases hfe : f = e
    · exact hfe ▸ hfp
    · have hmem' : p ∈ segment ℝ f.src f.tgt := by
        rcases hfp with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact (h.planar f hf e he hfe p hmem' hmem).2
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hbox
    exact h.box_planar b hb e he hmem

/-- Two distinct edges of a valid configuration that have the same height on a sweep line that
meets both of them have a common end point on that line. -/
theorem exists_endsAt_of_hgt_eq (h : C.Valid δ ν) {e f : Edge S.Obj} (he : e ∈ C.edges)
    (hf : f ∈ C.edges) (hne : e ≠ f) (hle : lev δ e.src ≠ lev δ e.tgt)
    (hlf : lev δ f.src ≠ lev δ f.tgt) {r : ℝ} (hr : r ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (hr' : r ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt)) (heq : hgt δ r e = hgt δ r f) :
    ∃ q, e.EndsAt q ∧ f.EndsAt q ∧ lev δ q = r := by
  have h1 : (r - δ * hgt δ r e, hgt δ r e) ∈ segment ℝ e.src e.tgt := mem_segment_lineHgt hle hr
  have h2 : (r - δ * hgt δ r e, hgt δ r e) ∈ segment ℝ f.src f.tgt := by
    rw [heq]
    exact mem_segment_lineHgt hlf hr'
  have h3 := h.planar e he f hf hne _ h1 h2
  exact ⟨_, h3.1, h3.2, lev_mk δ r _⟩

/-- If the order of the heights of two edges of a valid configuration is not the same on two
sweep lines that meet both edges, the edges have a common end point on a sweep line in between,
where their heights agree. -/
theorem exists_endsAt_of_swap (h : C.Valid δ ν) {e f : Edge S.Obj} (he : e ∈ C.edges)
    (hf : f ∈ C.edges) (hle : lev δ e.src ≠ lev δ e.tgt) (hlf : lev δ f.src ≠ lev δ f.tgt)
    {s t : ℝ} (hs : s ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (ht : t ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (hs' : s ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (ht' : t ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (h1 : hgt δ s f < hgt δ s e) (h2 : hgt δ t e ≤ hgt δ t f) :
    ∃ q, e.EndsAt q ∧ f.EndsAt q ∧ lev δ q ∈ Set.uIcc s t ∧
      hgt δ (lev δ q) e = hgt δ (lev δ q) f := by
  have hne : e ≠ f := by
    rintro rfl
    exact lt_irrefl _ h1
  have hgs0 : 0 < hgt δ s e - hgt δ s f := sub_pos.2 h1
  have hgt0 : hgt δ t e - hgt δ t f ≤ 0 := sub_nonpos.2 h2
  have hd : 0 < hgt δ s e - hgt δ s f - (hgt δ t e - hgt δ t f) := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (hgt δ s e - hgt δ s f) /
      (hgt δ s e - hgt δ s f - (hgt δ t e - hgt δ t f)) := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := hμ ▸ div_nonneg hgs0.le hd.le
  have hμ1 : μ ≤ 1 := hμ ▸ (div_le_one hd).2 (by linarith)
  have hμd : μ * (hgt δ s e - hgt δ s f - (hgt δ t e - hgt δ t f)) = hgt δ s e - hgt δ s f :=
    hμ ▸ div_mul_cancel₀ _ hd.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s + μ * (t - s) := ⟨_, rfl⟩
  have hr1 : r ∈ Set.uIcc s t := by
    rcases le_total s t with hst | hst
    · rw [Set.uIcc_of_le hst]
      constructor
      · have := mul_nonneg hμ0 (sub_nonneg.2 hst)
        linarith
      · have := mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hst)
        nlinarith
    · rw [Set.uIcc_of_ge hst]
      constructor
      · have := mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hst)
        nlinarith
      · have := mul_nonneg hμ0 (sub_nonneg.2 hst)
        nlinarith
  have hr2 : hgt δ r e = hgt δ r f := by
    have e1 : hgt δ r e = hgt δ s e + μ * (hgt δ t e - hgt δ s e) :=
      hr ▸ lineHgt_affine _ _ _ _ _ _
    have e2 : hgt δ r f = hgt δ s f + μ * (hgt δ t f - hgt δ s f) :=
      hr ▸ lineHgt_affine _ _ _ _ _ _
    rw [e1, e2]
    linear_combination -hμd
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_endsAt_of_hgt_eq h he hf hne hle hlf
    (Set.uIcc_subset_uIcc hs ht hr1) (Set.uIcc_subset_uIcc hs' ht' hr1) hr2
  exact ⟨q, hq1, hq2, hq3 ▸ hr1, hq3 ▸ hr2⟩

/-- The order of the heights of two edges of a valid configuration is the same on two sweep
lines that meet both edges, when the edges have no common end point with equal heights in
between. -/
theorem hgt_lt_of_hgt_lt (h : C.Valid δ ν) {e f : Edge S.Obj} (he : e ∈ C.edges)
    (hf : f ∈ C.edges) (hle : lev δ e.src ≠ lev δ e.tgt) (hlf : lev δ f.src ≠ lev δ f.tgt)
    {s t : ℝ} (hs : s ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (ht : t ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (hs' : s ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (ht' : t ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (hno : ∀ q, e.EndsAt q → f.EndsAt q → lev δ q ∈ Set.uIcc s t →
      hgt δ (lev δ q) e ≠ hgt δ (lev δ q) f)
    (h1 : hgt δ s f < hgt δ s e) : hgt δ t f < hgt δ t e := by
  by_contra h2
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ :=
    exists_endsAt_of_swap h he hf hle hlf hs ht hs' ht' h1 (not_lt.1 h2)
  exact hno q hq1 hq2 hq3 hq4

/-- The order of the heights of two edges of a valid configuration on a sweep line is weakly
kept on another sweep line that meets both edges, when every common end point of the edges in
between lies on that other line. -/
theorem hgt_le_of_hgt_lt (h : C.Valid δ ν) {e f : Edge S.Obj} (he : e ∈ C.edges)
    (hf : f ∈ C.edges) (hle : lev δ e.src ≠ lev δ e.tgt) (hlf : lev δ f.src ≠ lev δ f.tgt)
    {s t : ℝ} (hs : s ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (ht : t ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (hs' : s ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (ht' : t ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (hno : ∀ q, e.EndsAt q → f.EndsAt q → lev δ q ∈ Set.uIcc s t → lev δ q = t)
    (h1 : hgt δ s f < hgt δ s e) : hgt δ t f ≤ hgt δ t e := by
  by_contra h2
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ :=
    exists_endsAt_of_swap h he hf hle hlf hs ht hs' ht' h1 (not_le.1 h2).le
  rw [hno q hq1 hq2 hq3] at hq4
  exact h2 hq4.ge

/-! ### Cuts -/

/-- The list `l` is the cut of the configuration at the level `c`: the edges that cross the
sweep line of level `c`, from top to bottom. -/
def IsCut (C : Cfg S) (δ c : ℝ) (l : List (Edge S.Obj)) : Prop :=
  l.Pairwise (fun e f => hgt δ c f < hgt δ c e) ∧ ∀ e, e ∈ l ↔ e ∈ C.edges ∧ Crosses δ c e

/-- Two distinct edges of a valid configuration that cross a sweep line meet it at different
heights. -/
theorem hgt_ne_of_crosses (h : C.Valid δ ν) (hg : C.Generic δ) {e f : Edge S.Obj}
    (he : e ∈ C.edges) (hf : f ∈ C.edges) (hne : e ≠ f) {c : ℝ} (hce : Crosses δ c e)
    (hcf : Crosses δ c f) : hgt δ c e ≠ hgt δ c f := by
  intro heq
  obtain ⟨q, hq1, -, hq3⟩ := exists_endsAt_of_hgt_eq h he hf hne (lev_src_ne_lev_tgt h hg he)
    (lev_src_ne_lev_tgt h hg hf) hce.mem_uIcc hcf.mem_uIcc heq
  exact hce.lev_ne hq1 hq3

/-- A valid configuration at a generic tilt has a cut at every level. -/
theorem exists_isCut (h : C.Valid δ ν) (hg : C.Generic δ) (c : ℝ) : ∃ l, IsCut C δ c l := by
  classical
  have : Std.Total (fun e f : Edge S.Obj => hgt δ c f ≤ hgt δ c e) :=
    ⟨fun e f => le_total _ _⟩
  have : IsTrans (Edge S.Obj) (fun e f : Edge S.Obj => hgt δ c f ≤ hgt δ c e) :=
    ⟨fun e f g hef hfg => hfg.trans hef⟩
  set l₀ := C.edges.filter (fun e => Crosses δ c e) with hl₀
  set l := l₀.insertionSort (fun e f : Edge S.Obj => hgt δ c f ≤ hgt δ c e) with hl
  have hmem : ∀ e, e ∈ l ↔ e ∈ C.edges ∧ Crosses δ c e := by
    intro e
    rw [hl, List.mem_insertionSort, hl₀, List.mem_filter]
    simp
  have hnd : l.Nodup := (List.perm_insertionSort _ _).nodup_iff.2 (h.edges_nodup.filter _)
  have hpw : l.Pairwise (fun e f : Edge S.Obj => hgt δ c f ≤ hgt δ c e) :=
    List.pairwise_insertionSort _ _
  refine ⟨l, (hpw.and hnd).imp_of_mem fun {e f} hel hfl hef => ?_, hmem⟩
  exact lt_of_le_of_ne hef.1
    (hgt_ne_of_crosses h hg ((hmem f).1 hfl).1 ((hmem e).1 hel).1 (Ne.symm hef.2)
      ((hmem f).1 hfl).2 ((hmem e).1 hel).2)

/-- A cut has no repetitions. -/
theorem IsCut.nodup {c : ℝ} {l : List (Edge S.Obj)} (hl : IsCut C δ c l) : l.Nodup :=
  hl.1.imp fun h heq => by
    rw [heq] at h
    exact lt_irrefl _ h

end Valid

end Static

end Autonomous

end Cuts

section Fans

/-!
## The edges at an inner vertex

At an inner vertex of a configuration that is valid at a generic tilt, the edges that arrive
from before the vertex and the edges that leave after it form two fans (`IsFanAt`), whose labels
are the domain and the codomain of the generator at the vertex, or the same single label when
the vertex carries no generator (`Static.exists_fans`).  The labels of a fan are read off from
the cut at a level close to the vertex: they are the labels of the edges of the cut that end at
the vertex, in the order of the cut (`Static.IsCut.map_lab_of_isFanAt`).
-/

namespace Autonomous

namespace Static

universe u

open WordCat

variable {S : Signature.{u}} {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}

/-- The order in which the two ends of a piece of wire are passed, in terms of the parity of
its winding number. -/
theorem lev_lt_of_runsAt {a b : ℝ × ℝ} {n : ℤ} (h : RunsAt δ (b - a) n)
    (hne : lev δ a ≠ lev δ b) :
    (Even n → lev δ a < lev δ b) ∧ (Odd n → lev δ b < lev δ a) := by
  rcases h with ⟨hn, hf⟩ | ⟨hn, hf⟩
  · refine ⟨fun _ => ?_, fun ho => ((Int.not_even_iff_odd.2 ho) hn).elim⟩
    rcases hf with hf | ⟨hf, -⟩
    · rw [lev_sub] at hf
      linarith
    · rw [lev_sub] at hf
      exact (hne (by linarith)).elim
  · refine ⟨fun he => ((Int.not_even_iff_odd.2 hn) he).elim, fun _ => ?_⟩
    rcases hf with hf | ⟨hf, -⟩
    · rw [neg_sub, lev_sub] at hf
      linarith
    · rw [neg_sub, lev_sub] at hf
      exact (hne (by linarith)).elim

/-- A list of far ends with labels of the two edges at a joint, ordered from top to bottom and
containing exactly those on one side, is a fan. -/
theorem isFanAt_of_joint {p : ℝ × ℝ} {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C.edges)
    (het : e.tgt = p) (hes : e'.src = p) (hu : ∀ f ∈ C.edges, f.tgt = p → f = e)
    (hu' : ∀ f ∈ C.edges, f.src = p → f = e') (s : ℝ) (l : List ((ℝ × ℝ) × S.Obj × ℤ))
    (hpw : l.Pairwise fun a b => s * cross (a.1 - p) (b.1 - p) < 0)
    (hmem : ∀ x ∈ l, 0 < s * lev δ (x.1 - p) ∧ (x = (e.src, lab ν e) ∨ x = (e'.tgt, lab ν e')))
    (hc : 0 < s * lev δ (e.src - p) → (e.src, lab ν e) ∈ l)
    (hc' : 0 < s * lev δ (e'.tgt - p) → (e'.tgt, lab ν e') ∈ l) :
    IsFanAt δ ν C.edges p s (l.map Prod.snd) := by
  refine ⟨l, rfl, hpw, fun x hx => ⟨(hmem x hx).1, ?_⟩, fun f hf q hj hq => ?_⟩
  · rcases (hmem x hx).2 with rfl | rfl
    · exact ⟨e, he, Or.inr ⟨rfl, het⟩, rfl⟩
    · exact ⟨e', he', Or.inl ⟨hes, rfl⟩, rfl⟩
  · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := hu' f hf h1
      rw [← h2] at hq ⊢
      exact hc' hq
    · obtain rfl := hu f hf h2
      rw [← h1] at hq ⊢
      exact hc hq

/-- At an inner vertex of a valid configuration at a generic tilt, the edges from before the
vertex and the edges to after the vertex form two fans; their labels are the domain and the
codomain of the generator at the vertex, and agree when there is no generator. -/
theorem exists_fans (h : C.Valid δ ν) (hg : C.Generic δ) {p : ℝ × ℝ} (hp : C.IsInner p) :
    ∃ ws ws' : List (S.Obj × ℤ), IsFanAt δ ν C.edges p (-1) ws ∧ IsFanAt δ ν C.edges p 1 ws' ∧
      (∀ g, genAt ν C.edges C.boxes p = some g → ws = g.dom ∧ ws' = g.cod) ∧
      (genAt ν C.edges C.boxes p = none → ws = ws') := by
  by_cases hb : C.IsBox p
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    have hgen := genAt_of_box (ν := ν) (es := C.edges) hb' rfl h.boxes_nodup
    refine ⟨_, _, h.box_dom b hb', h.box_cod b hb', fun g hg' => ?_, fun hn => ?_⟩
    · rw [hgen] at hg'
      obtain rfl := Option.some.inj hg'
      exact ⟨rfl, rfl⟩
    · rw [hgen] at hn
      exact (Option.some_ne_none _ hn).elim
  · obtain ⟨e, he, e', he', het, hes, hobj, hturn, hu, hu'⟩ := exists_joint h hp hb
    have hgen := genAt_of_joint (ν := ν) hb he he' het hes hu hu'
    have hr := lev_lt_of_runsAt (h.runs e he) (lev_src_ne_lev_tgt h hg he)
    have hr' := lev_lt_of_runsAt (h.runs e' he') (lev_src_ne_lev_tgt h hg he')
    have ha : lev δ (e.src - p) = lev δ e.src - lev δ e.tgt := by rw [lev_sub, het]
    have ha' : lev δ (e'.tgt - p) = lev δ e'.tgt - lev δ e'.src := by rw [lev_sub, hes]
    have hc1 : cross (e'.tgt - p) (e.src - p) = cross (e.tgt - e.src) (e'.tgt - e'.src) := by
      rw [hes, het]
      simp only [cross, Prod.fst_sub, Prod.snd_sub]
      ring
    have hc2 : cross (e.src - p) (e'.tgt - p) = -cross (e.tgt - e.src) (e'.tgt - e'.src) := by
      rw [cross_comm, hc1]
    -- the possible fans on one side
    have fan_nil : ∀ s : ℝ, s * lev δ (e.src - p) < 0 → s * lev δ (e'.tgt - p) < 0 →
        IsFanAt δ ν C.edges p s [] := fun s h1 h2 =>
      isFanAt_of_joint he he' het hes hu hu' s [] List.Pairwise.nil (by simp)
        (fun h3 => absurd h3 (not_lt.2 h1.le)) (fun h3 => absurd h3 (not_lt.2 h2.le))
    have fan_e : ∀ s : ℝ, 0 < s * lev δ (e.src - p) → s * lev δ (e'.tgt - p) < 0 →
        IsFanAt δ ν C.edges p s [lab ν e] := fun s h1 h2 =>
      isFanAt_of_joint he he' het hes hu hu' s [(e.src, lab ν e)] (List.pairwise_singleton _ _)
        (fun x hx => by
          obtain rfl := List.mem_singleton.1 hx
          exact ⟨h1, Or.inl rfl⟩)
        (fun _ => List.mem_singleton_self _) (fun h3 => absurd h3 (not_lt.2 h2.le))
    have fan_e' : ∀ s : ℝ, s * lev δ (e.src - p) < 0 → 0 < s * lev δ (e'.tgt - p) →
        IsFanAt δ ν C.edges p s [lab ν e'] := fun s h1 h2 =>
      isFanAt_of_joint he he' het hes hu hu' s [(e'.tgt, lab ν e')] (List.pairwise_singleton _ _)
        (fun x hx => by
          obtain rfl := List.mem_singleton.1 hx
          exact ⟨h2, Or.inr rfl⟩)
        (fun h3 => absurd h3 (not_lt.2 h1.le)) (fun _ => List.mem_singleton_self _)
    have fan_ee' : ∀ s : ℝ, 0 < s * lev δ (e.src - p) → 0 < s * lev δ (e'.tgt - p) →
        s * cross (e.src - p) (e'.tgt - p) < 0 → IsFanAt δ ν C.edges p s [lab ν e, lab ν e'] :=
      fun s h1 h2 h3 =>
      isFanAt_of_joint he he' het hes hu hu' s [(e.src, lab ν e), (e'.tgt, lab ν e')]
        (List.pairwise_pair.2 h3)
        (fun x hx => by
          rcases List.mem_pair.1 hx with rfl | rfl
          · exact ⟨h1, Or.inl rfl⟩
          · exact ⟨h2, Or.inr rfl⟩)
        (fun _ => by simp) (fun _ => by simp)
    have fan_e'e : ∀ s : ℝ, 0 < s * lev δ (e.src - p) → 0 < s * lev δ (e'.tgt - p) →
        s * cross (e'.tgt - p) (e.src - p) < 0 → IsFanAt δ ν C.edges p s [lab ν e', lab ν e] :=
      fun s h1 h2 h3 =>
      isFanAt_of_joint he he' het hes hu hu' s [(e'.tgt, lab ν e'), (e.src, lab ν e)]
        (List.pairwise_pair.2 h3)
        (fun x hx => by
          rcases List.mem_pair.1 hx with rfl | rfl
          · exact ⟨h2, Or.inr rfl⟩
          · exact ⟨h1, Or.inl rfl⟩)
        (fun _ => by simp) (fun _ => by simp)
    rcases Int.even_or_odd (ν e) with hev | hod
    · have h1 := hr.1 hev
      rcases hturn with ht | ⟨ht, hcr⟩ | ⟨ht, hcr⟩
      · -- the wire passes the vertex from before to after
        have h2 := hr'.1 (ht ▸ hev)
        rw [if_pos ht.symm] at hgen
        refine ⟨[lab ν e], [lab ν e'], fan_e (-1) (by rw [ha]; linarith) (by rw [ha']; linarith),
          fan_e' 1 (by rw [ha]; linarith) (by rw [ha']; linarith), fun g hg' => ?_, fun _ => ?_⟩
        · rw [hgen] at hg'
          exact (Option.some_ne_none _ hg'.symm).elim
        · simp only [lab, hobj, ht]
      · -- a cap, the second edge above the first
        have hodd' : Odd (ν e') := ht ▸ hev.add_one
        have h2 := hr'.2 hodd'
        have hne : ¬ ν e = ν e' := by omega
        rw [if_neg hne, if_pos hev] at hgen
        refine ⟨[lab ν e', lab ν e], [], fan_e'e (-1) (by rw [ha]; linarith) (by rw [ha']; linarith)
          (by rw [hc1]; linarith), fan_nil 1 (by rw [ha]; linarith) (by rw [ha']; linarith),
          fun g hg' => ?_, fun hn => ?_⟩
        · rw [hgen] at hg'
          obtain rfl := Option.some.inj hg'
          have hmin : min (ν e) (ν e') = ν e := min_eq_left (by omega)
          have h4 : lab ν e' = (e.obj, ν e + 1) := by simp only [lab, hobj, ht]
          rw [hmin, h4]
          exact ⟨rfl, rfl⟩
        · rw [hgen] at hn
          exact (Option.some_ne_none _ hn).elim
      · -- a cap, the first edge above the second
        have hodd' : Odd (ν e') := ht ▸ hev.sub_odd odd_one
        have h2 := hr'.2 hodd'
        have hne : ¬ ν e = ν e' := by omega
        rw [if_neg hne, if_pos hev] at hgen
        refine ⟨[lab ν e, lab ν e'], [], fan_ee' (-1) (by rw [ha]; linarith) (by rw [ha']; linarith)
          (by rw [hc2]; linarith), fan_nil 1 (by rw [ha]; linarith) (by rw [ha']; linarith),
          fun g hg' => ?_, fun hn => ?_⟩
        · rw [hgen] at hg'
          obtain rfl := Option.some.inj hg'
          have hmin : min (ν e) (ν e') = ν e' := min_eq_right (by omega)
          have h3 : ν e = ν e' + 1 := by omega
          have h4 : lab ν e = (e.obj, ν e' + 1) := by simp only [lab, h3]
          have h5 : lab ν e' = (e.obj, ν e') := by simp only [lab, hobj]
          rw [hmin, h4, h5]
          exact ⟨rfl, rfl⟩
        · rw [hgen] at hn
          exact (Option.some_ne_none _ hn).elim
    · have h1 := hr.2 hod
      have hnev : ¬ Even (ν e) := Int.not_even_iff_odd.2 hod
      rcases hturn with ht | ⟨ht, hcr⟩ | ⟨ht, hcr⟩
      · -- the wire passes the vertex from after to before
        have h2 := hr'.2 (ht ▸ hod)
        rw [if_pos ht.symm] at hgen
        refine ⟨[lab ν e'], [lab ν e], fan_e' (-1) (by rw [ha]; linarith) (by rw [ha']; linarith),
          fan_e 1 (by rw [ha]; linarith) (by rw [ha']; linarith), fun g hg' => ?_, fun _ => ?_⟩
        · rw [hgen] at hg'
          exact (Option.some_ne_none _ hg'.symm).elim
        · simp only [lab, hobj, ht]
      · -- a cup, the first edge above the second
        have hev' : Even (ν e') := ht ▸ hod.add_one
        have h2 := hr'.1 hev'
        have hne : ¬ ν e = ν e' := by omega
        rw [if_neg hne, if_neg hnev] at hgen
        refine ⟨[], [lab ν e, lab ν e'],
          fan_nil (-1) (by rw [ha]; linarith) (by rw [ha']; linarith),
          fan_ee' 1 (by rw [ha]; linarith) (by rw [ha']; linarith) (by rw [hc2]; linarith),
          fun g hg' => ?_, fun hn => ?_⟩
        · rw [hgen] at hg'
          obtain rfl := Option.some.inj hg'
          have hmin : min (ν e) (ν e') = ν e := min_eq_left (by omega)
          have h4 : lab ν e' = (e.obj, ν e + 1) := by simp only [lab, hobj, ht]
          rw [hmin, h4]
          exact ⟨rfl, rfl⟩
        · rw [hgen] at hn
          exact (Option.some_ne_none _ hn).elim
      · -- a cup, the second edge above the first
        have hev' : Even (ν e') := ht ▸ hod.sub_odd odd_one
        have h2 := hr'.1 hev'
        have hne : ¬ ν e = ν e' := by omega
        rw [if_neg hne, if_neg hnev] at hgen
        refine ⟨[], [lab ν e', lab ν e],
          fan_nil (-1) (by rw [ha]; linarith) (by rw [ha']; linarith),
          fan_e'e 1 (by rw [ha]; linarith) (by rw [ha']; linarith) (by rw [hc1]; linarith),
          fun g hg' => ?_, fun hn => ?_⟩
        · rw [hgen] at hg'
          obtain rfl := Option.some.inj hg'
          have hmin : min (ν e) (ν e') = ν e' := min_eq_right (by omega)
          have h3 : ν e = ν e' + 1 := by omega
          have h4 : lab ν e = (e.obj, ν e' + 1) := by simp only [lab, h3]
          have h5 : lab ν e' = (e.obj, ν e') := by simp only [lab, hobj]
          rw [hmin, h4, h5]
          exact ⟨rfl, rfl⟩
        · rw [hgen] at hn
          exact (Option.some_ne_none _ hn).elim

/-- The edges of the cut at a level next to an inner vertex that pass through the vertex are
the edges that join the vertex to a point on the side of that level, when no vertex lies
between that level and the vertex. -/
theorem IsCut.mem_filter_hgt_eq_iff (h : C.Valid δ ν) (hg : C.Generic δ) {p : ℝ × ℝ}
    (hp : C.IsInner p) {s : ℝ} (hs : s = 1 ∨ s = -1) {c₁ : ℝ} (hc₁ : 0 < s * (c₁ - lev δ p))
    (hsep : ∀ q, C.IsVertex q → 0 < s * (lev δ q - lev δ p) → 0 < s * (lev δ q - c₁))
    {L : List (Edge S.Obj)} (hL : IsCut C δ c₁ L) (e : Edge S.Obj) :
    e ∈ L.filter (fun e => hgt δ (lev δ p) e = p.2) ↔
      e ∈ C.edges ∧ ∃ x, e.Joins p x ∧ 0 < s * (lev δ x - lev δ p) := by
  rw [List.mem_filter, hL.2, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨he, hcr⟩, hh⟩
    have hspan : lev δ p ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt) := by
      obtain ⟨a, b, hj, h1, h2⟩ := hcr.exists_joins
      have hav := isVertex_of_endsAt he (endsAt_of_joins hj)
      have hbv := isVertex_of_endsAt he (endsAt_of_joins (joins_symm hj))
      rcases hs with rfl | rfl
      · have h3 : lev δ a ≤ lev δ p := by
          by_contra hcon
          have := hsep a hav (by linarith)
          linarith
        exact mem_uIcc_of_joins hj h3 (by linarith)
      · have h3 : lev δ p ≤ lev δ b := by
          by_contra hcon
          have := hsep b hbv (by linarith)
          linarith
        exact mem_uIcc_of_joins hj (by linarith) h3
    have hle := lev_src_ne_lev_tgt h hg he
    have hmemseg : p ∈ segment ℝ e.src e.tgt := by
      have h1 := mem_segment_lineHgt hle hspan
      have h2 : lineHgt δ (lev δ p) e.src e.tgt = p.2 := hh
      have h3 : (lev δ p - δ * p.2, p.2) = p := by
        ext <;> simp [lev]
      rwa [h2, h3] at h1
    obtain ⟨x, hj, hx⟩ := exists_joins_of_endsAt (endsAt_of_mem_segment h hp.1 he hmemseg)
    refine ⟨he, x, hj, ?_⟩
    rcases hcr.of_joins hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs with rfl | rfl <;> linarith
  · rintro ⟨he, x, hj, hx⟩
    have hxv := isVertex_of_endsAt he (endsAt_of_joins (joins_symm hj))
    have h1 := hsep x hxv hx
    refine ⟨⟨he, ?_⟩, hgt_of_endsAt (endsAt_of_joins hj) (lev_src_ne_lev_tgt h hg he)⟩
    rcases hs with rfl | rfl
    · exact crosses_of_joins hj (by linarith) (by linarith)
    · exact crosses_of_joins (joins_symm hj) (by linarith) (by linarith)

/-- The labels of a fan at an inner vertex are the labels of the edges that end at the vertex
in the cut at a level on the side of the fan, when no vertex lies between that level and the
vertex. -/
theorem IsCut.map_lab_of_isFanAt (h : C.Valid δ ν) (hg : C.Generic δ) {p : ℝ × ℝ}
    (hp : C.IsInner p) {s : ℝ} (hs : s = 1 ∨ s = -1) {c₁ : ℝ} (hc₁ : 0 < s * (c₁ - lev δ p))
    (hsep : ∀ q, C.IsVertex q → 0 < s * (lev δ q - lev δ p) → 0 < s * (lev δ q - c₁))
    {L : List (Edge S.Obj)} (hL : IsCut C δ c₁ L) {ws : List (S.Obj × ℤ)}
    (hfan : IsFanAt δ ν C.edges p s ws) :
    (L.filter (fun e => hgt δ (lev δ p) e = p.2)).map (lab ν) = ws := by
  obtain ⟨l0, rfl, hpw, hmem, hcompl⟩ := hfan
  obtain ⟨far, hfar⟩ : ∃ far : Edge S.Obj → ℝ × ℝ, ∀ e : Edge S.Obj, ∀ x, e.Joins p x → x ≠ p →
      far e = x := by
    classical
    refine ⟨fun e => if e.src = p then e.tgt else e.src, fun e x hj hx => ?_⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (if_pos h1).trans h2
    · exact (if_neg (h1 ▸ hx)).trans h1
  have hside : ∀ x : ℝ × ℝ, 0 < s * (lev δ x - lev δ p) → x ≠ p := by
    rintro x hx rfl
    rw [sub_self, mul_zero] at hx
    exact lt_irrefl _ hx
  have hI := hL.mem_filter_hgt_eq_iff h hg hp hs hc₁ hsep
  have hJ : (L.filter (fun e => hgt δ (lev δ p) e = p.2)).map (fun e => (far e, lab ν e)) = l0 := by
    refine eq_of_pairwise_of_mem_iff (fun a _ b _ h1 h2 => ?_) ?_ hpw fun x => ?_
    · rw [cross_comm] at h2
      linarith
    · rw [List.pairwise_map]
      refine (hL.1.sublist List.filter_sublist).imp_of_mem ?_
      intro e f hem hfm hef
      obtain ⟨he, x, hjx, hx⟩ := (hI e).1 hem
      obtain ⟨hf, y, hjy, hy⟩ := (hI f).1 hfm
      have hxp := hside x hx
      have hyp := hside y hy
      have hlx : lev δ p ≠ lev δ x := lev_ne_of_joins h hg he hjx
      have hly : lev δ p ≠ lev δ y := lev_ne_of_joins h hg hf hjy
      have key := lineHgt_sub_lineHgt c₁ hlx hly
      rw [← hgt_of_joins hjx hlx c₁, ← hgt_of_joins hjy hly c₁] at key
      show s * cross (far e - p) (far f - p) < 0
      rw [hfar e x hjx hxp, hfar f y hjy hyp]
      have hpos : 0 < (lev δ x - lev δ p) * (lev δ y - lev δ p) := by
        rcases hs with rfl | rfl
        · exact mul_pos (by linarith) (by linarith)
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have h5 : (c₁ - lev δ p) * cross (x - p) (y - p) < 0 := by
        have := mul_pos (sub_pos.2 hef) hpos
        rw [key] at this
        linarith
      rcases hs with rfl | rfl
      · have h6 : 0 < c₁ - lev δ p := by linarith
        have h7 : cross (x - p) (y - p) < 0 := by
          by_contra hcon
          exact absurd (mul_nonneg h6.le (not_lt.1 hcon)) (not_le.2 h5)
        linarith
      · have h6 : c₁ - lev δ p < 0 := by linarith
        have h7 : 0 < cross (x - p) (y - p) := by
          by_contra hcon
          exact absurd (mul_nonneg_of_nonpos_of_nonpos h6.le (not_lt.1 hcon)) (not_le.2 h5)
        linarith
    · rw [List.mem_map]
      constructor
      · rintro ⟨e, hem, rfl⟩
        obtain ⟨he, y, hjy, hy⟩ := (hI e).1 hem
        rw [hfar e y hjy (hside y hy)]
        exact hcompl e he y hjy (by rw [lev_sub]; exact hy)
      · intro hx
        obtain ⟨hx1, e, he, hj, hlab⟩ := hmem x hx
        rw [lev_sub] at hx1
        refine ⟨e, (hI e).2 ⟨he, x.1, hj, hx1⟩, ?_⟩
        rw [hfar e x.1 hj (hside x.1 hx1)]
        exact Prod.ext rfl hlab
  rw [← hJ, List.map_map]
  rfl

end Static

end Autonomous

end Fans

section Vertices

/-!
## Passing an inner vertex

Let `p` be an inner vertex of a configuration that is valid at a generic tilt, and let `c' < c`
be two levels such that `p` is the only vertex between the sweep lines of these levels
(`Static.Strip`).  Then the labels of the cut at `c'` are `A ++ ws ++ B` and those of the cut at
`c` are `A ++ ws' ++ B`, where `A` consists of the labels of the edges that pass above `p`, and
`ws`, `ws'` are the domain and the codomain of the generator at `p`, or one and the same label
when there is none (`Static.Strip.exists_decomp`).
-/

namespace Autonomous

namespace Static

universe u

open WordCat

variable {S : Signature.{u}} {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}

/-- Another vertex is passed before (after) an inner vertex exactly when it lies on a lower
(higher) sweep line. -/
theorem before_iff_of_isInner (h : C.Valid δ ν) (hg : C.Generic δ) {p q : ℝ × ℝ}
    (hp : C.IsInner p) (hq : C.IsVertex q) :
    (Before δ q p ↔ lev δ q < lev δ p) ∧ (Before δ p q ↔ lev δ p < lev δ q) := by
  constructor
  · constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1
      · by_cases hqp : q = p
        · rw [hqp] at h2
          exact (lt_irrefl _ h2).elim
        · exact (lev_ne_of_isInner h hg hp hq hqp h1).elim
    · exact Or.inl
  · constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1
      · by_cases hqp : q = p
        · rw [hqp] at h2
          exact (lt_irrefl _ h2).elim
        · exact (lev_ne_of_isInner h hg hp hq hqp h1.symm).elim
    · exact Or.inl

/-- The inner vertex `p` is the only vertex between the sweep lines of the levels `c'` and
`c`. -/
structure Strip (C : Cfg S) (δ : ℝ) (p : ℝ × ℝ) (c' c : ℝ) : Prop where
  /-- The point `p` is an inner vertex. -/
  inner : C.IsInner p
  /-- The first side of the strip lies before `p`. -/
  lt_left : c' < lev δ p
  /-- The second side of the strip lies after `p`. -/
  lt_right : lev δ p < c
  /-- Every other vertex lies before the first side or after the second side. -/
  sep : ∀ q, C.IsVertex q → q ≠ p → lev δ q < c' ∨ c < lev δ q

namespace Strip

variable {p : ℝ × ℝ} {c' c : ℝ}

/-- An edge that crosses a sweep line of the strip meets the sweep line of its vertex. -/
theorem mem_uIcc (hS : Strip C δ p c' c) {c₁ : ℝ} (hc₁ : c₁ ∈ Set.Icc c' c) {e : Edge S.Obj}
    (he : e ∈ C.edges) (hcr : Crosses δ c₁ e) :
    lev δ p ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt) := by
  obtain ⟨a, b, hj, h1, h2⟩ := hcr.exists_joins
  have ha : lev δ a ≤ lev δ p := by
    by_cases hap : a = p
    · rw [hap]
    · rcases hS.sep a (isVertex_of_endsAt he (endsAt_of_joins hj)) hap with h3 | h3
      · exact (h3.trans hS.lt_left).le
      · linarith [hc₁.2]
  have hb : lev δ p ≤ lev δ b := by
    by_cases hbp : b = p
    · rw [hbp]
    · rcases hS.sep b (isVertex_of_endsAt he (endsAt_of_joins (joins_symm hj))) hbp with h3 | h3
      · linarith [hc₁.1]
      · exact (hS.lt_right.trans h3).le
  exact mem_uIcc_of_joins hj ha hb

/-- The order of two edges on a sweep line of the strip is weakly kept on the sweep line of
its vertex. -/
theorem hgt_le (h : C.Valid δ ν) (hg : C.Generic δ) (hS : Strip C δ p c' c) {c₁ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc c' c) {e f : Edge S.Obj} (he : e ∈ C.edges) (hf : f ∈ C.edges)
    (hce : Crosses δ c₁ e) (hcf : Crosses δ c₁ f) (hlt : hgt δ c₁ f < hgt δ c₁ e) :
    hgt δ (lev δ p) f ≤ hgt δ (lev δ p) e := by
  refine hgt_le_of_hgt_lt h he hf (lev_src_ne_lev_tgt h hg he) (lev_src_ne_lev_tgt h hg hf)
    hce.mem_uIcc (hS.mem_uIcc hc₁ he hce) hcf.mem_uIcc (hS.mem_uIcc hc₁ hf hcf)
    (fun q hq1 _ hq3 => ?_) hlt
  by_contra hne
  have hqp : q ≠ p := fun hqp => hne (by rw [hqp])
  have hsub : Set.uIcc c₁ (lev δ p) ⊆ Set.Icc c' c :=
    Set.uIcc_subset_Icc hc₁ ⟨hS.lt_left.le, hS.lt_right.le⟩
  have h4 := hsub hq3
  rcases hS.sep q (isVertex_of_endsAt he hq1) hqp with h3 | h3
  · linarith [h4.1]
  · linarith [h4.2]

/-- On the sweep line of the vertex of a strip, an edge that does not pass through the vertex
has a height different from that of every other edge. -/
theorem hgt_ne (h : C.Valid δ ν) (hg : C.Generic δ) (hS : Strip C δ p c' c) {e f : Edge S.Obj}
    (he : e ∈ C.edges) (hf : f ∈ C.edges) (hne : e ≠ f)
    (hse : lev δ p ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (hsf : lev δ p ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt)) (hp' : hgt δ (lev δ p) e ≠ p.2) :
    hgt δ (lev δ p) e ≠ hgt δ (lev δ p) f := by
  intro heq
  obtain ⟨q, hq1, -, hq3⟩ := exists_endsAt_of_hgt_eq h he hf hne (lev_src_ne_lev_tgt h hg he)
    (lev_src_ne_lev_tgt h hg hf) hse hsf heq
  have hqp : q = p := by
    by_contra hqp
    exact lev_ne_of_isInner h hg hS.inner (isVertex_of_endsAt he hq1) hqp hq3
  rw [hqp] at hq1
  exact hp' (hgt_of_endsAt hq1 (lev_src_ne_lev_tgt h hg he))

/-- An edge that does not pass through the vertex of a strip crosses both sides of the strip
or none. -/
theorem crosses_iff (h : C.Valid δ ν) (hg : C.Generic δ) (hS : Strip C δ p c' c)
    {e : Edge S.Obj} (he : e ∈ C.edges) (hp' : hgt δ (lev δ p) e ≠ p.2) :
    Crosses δ c' e ↔ Crosses δ c e := by
  have hnp : ∀ q, e.EndsAt q → q ≠ p := fun q hq hqp =>
    hp' (hgt_of_endsAt (hqp ▸ hq) (lev_src_ne_lev_tgt h hg he))
  constructor
  · intro hcr
    obtain ⟨a, b, hj, h1, h2⟩ := hcr.exists_joins
    have hb := endsAt_of_joins (joins_symm hj)
    rcases hS.sep b (isVertex_of_endsAt he hb) (hnp b hb) with h3 | h3
    · exact absurd h3 (not_lt.2 h2.le)
    · exact crosses_of_joins hj (by linarith [hS.lt_left, hS.lt_right]) h3
  · intro hcr
    obtain ⟨a, b, hj, h1, h2⟩ := hcr.exists_joins
    have ha := endsAt_of_joins hj
    rcases hS.sep a (isVertex_of_endsAt he ha) (hnp a ha) with h3 | h3
    · exact crosses_of_joins hj h3 (by linarith [hS.lt_left, hS.lt_right])
    · exact absurd h3 (not_lt.2 h1.le)

/-- The edges that pass above the vertex of a strip are the edges that cross the first side of
the strip and are above the vertex on its sweep line. -/
theorem passesAbove_iff (h : C.Valid δ ν) (hg : C.Generic δ) (hS : Strip C δ p c' c)
    {e : Edge S.Obj} (he : e ∈ C.edges) :
    e.PassesAbove δ p ↔ Crosses δ c' e ∧ p.2 < hgt δ (lev δ p) e := by
  have hle := lev_src_ne_lev_tgt h hg he
  have hsv : C.IsVertex e.src := isVertex_of_endsAt he (Or.inl rfl)
  have htv : C.IsVertex e.tgt := isVertex_of_endsAt he (Or.inr rfl)
  have hbs := before_iff_of_isInner h hg hS.inner hsv
  have hbt := before_iff_of_isInner h hg hS.inner htv
  have hc1 : cross (e.tgt - e.src) (p - e.src) =
      (lev δ e.tgt - lev δ e.src) * (p.2 - hgt δ (lev δ p) e) := cross_eq_mul hle p
  have hc2 : cross (e.src - e.tgt) (p - e.tgt) =
      (lev δ e.src - lev δ e.tgt) * (p.2 - hgt δ (lev δ p) e) := by
    rw [cross_eq_mul hle.symm p, lineHgt_comm _ hle.symm]
    rfl
  have hlt : ∀ q, C.IsVertex q → lev δ q < lev δ p → lev δ q < c' := by
    intro q hq hql
    rcases hS.sep q hq (fun hqp => by rw [hqp] at hql; exact lt_irrefl _ hql) with h3 | h3
    · exact h3
    · linarith [hS.lt_right]
  unfold Edge.PassesAbove
  rw [hbs.1, hbs.2, hbt.1, hbt.2, hc1, hc2]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨Or.inl ⟨hlt _ hsv h1, by linarith [hS.lt_left]⟩, ?_⟩
      by_contra hcon
      have := mul_nonneg (sub_nonneg.2 (h1.trans h2).le) (sub_nonneg.2 (not_lt.1 hcon))
      linarith
    · refine ⟨Or.inr ⟨hlt _ htv h1, by linarith [hS.lt_left]⟩, ?_⟩
      by_contra hcon
      have := mul_nonneg (sub_nonneg.2 (h1.trans h2).le) (sub_nonneg.2 (not_lt.1 hcon))
      linarith
  · rintro ⟨hcr, hab⟩
    have hnp : ∀ q, e.EndsAt q → q ≠ p := fun q hq hqp =>
      hab.ne' (hgt_of_endsAt (hqp ▸ hq) hle)
    have hgt' : ∀ q, e.EndsAt q → c' < lev δ q → lev δ p < lev δ q := by
      intro q hq hql
      rcases hS.sep q (isVertex_of_endsAt he hq) (hnp q hq) with h3 | h3
      · exact absurd h3 (not_lt.2 hql.le)
      · exact hS.lt_right.trans h3
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.trans hS.lt_left, hgt' _ (Or.inr rfl) h2,
        mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
    · exact Or.inr ⟨h1.trans hS.lt_left, hgt' _ (Or.inl rfl) h2,
        mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩

/-- The parts of the cuts on the two sides of a strip that lie above (or below) its vertex
agree. -/
theorem filter_eq (h : C.Valid δ ν) (hg : C.Generic δ) (hS : Strip C δ p c' c)
    {l' l : List (Edge S.Obj)} (hl' : IsCut C δ c' l') (hl : IsCut C δ c l) (P : ℝ → Bool)
    (hP : ∀ x, P x = true → x ≠ p.2) :
    l'.filter (fun e => P (hgt δ (lev δ p) e)) = l.filter (fun e => P (hgt δ (lev δ p) e)) := by
  have hc'mem : c' ∈ Set.Icc c' c := ⟨le_rfl, (hS.lt_left.trans hS.lt_right).le⟩
  have hcmem : c ∈ Set.Icc c' c := ⟨(hS.lt_left.trans hS.lt_right).le, le_rfl⟩
  have key : ∀ {c₁ : ℝ}, c₁ ∈ Set.Icc c' c → ∀ {L : List (Edge S.Obj)}, IsCut C δ c₁ L →
      (L.filter (fun e => P (hgt δ (lev δ p) e))).Pairwise
        (fun e f => hgt δ (lev δ p) f < hgt δ (lev δ p) e) := by
    intro c₁ hc₁ L hL
    refine (hL.1.sublist List.filter_sublist).imp_of_mem ?_
    intro e f hem hfm hef
    rw [List.mem_filter] at hem hfm
    have he := (hL.2 e).1 hem.1
    have hf := (hL.2 f).1 hfm.1
    have hne : e ≠ f := by
      rintro rfl
      exact lt_irrefl _ hef
    exact lt_of_le_of_ne (hS.hgt_le h hg hc₁ he.1 hf.1 he.2 hf.2 hef)
      (hS.hgt_ne h hg he.1 hf.1 hne (hS.mem_uIcc hc₁ he.1 he.2) (hS.mem_uIcc hc₁ hf.1 hf.2)
        (hP _ hem.2)).symm
  refine eq_of_pairwise_of_mem_iff (fun _ _ _ _ h1 h2 => lt_asymm h1 h2) (key hc'mem hl')
    (key hcmem hl) fun e => ?_
  rw [List.mem_filter, List.mem_filter, hl'.2, hl.2]
  constructor
  · rintro ⟨⟨he, hcr⟩, hd⟩
    exact ⟨⟨he, (hS.crosses_iff h hg he (hP _ hd)).1 hcr⟩, hd⟩
  · rintro ⟨⟨he, hcr⟩, hd⟩
    exact ⟨⟨he, (hS.crosses_iff h hg he (hP _ hd)).2 hcr⟩, hd⟩

open Classical in
/-- The labels of the cuts on the two sides of a strip: the labels of the edges above the
vertex, the labels of the edges that end at the vertex from before (resp. start from it to
after), and the labels of the edges below the vertex.  The labels at the vertex are the domain
and the codomain of its generator, or agree when it has none; they are the labels of the two
fans at the vertex, and there are as many of them as edges on that side of the vertex. -/
theorem exists_decomp (h : C.Valid δ ν) (hg : C.Generic δ) (hS : Strip C δ p c' c)
    {l' l : List (Edge S.Obj)} (hl' : IsCut C δ c' l') (hl : IsCut C δ c l) :
    ∃ A B ws ws' : List (S.Obj × ℤ), l'.map (lab ν) = A ++ (ws ++ B) ∧
      l.map (lab ν) = A ++ (ws' ++ B) ∧ A.length = above δ C.edges p ∧
      (∀ g, genAt ν C.edges C.boxes p = some g → ws = g.dom ∧ ws' = g.cod) ∧
      (genAt ν C.edges C.boxes p = none → ws = ws') ∧
      IsFanAt δ ν C.edges p (-1) ws ∧ IsFanAt δ ν C.edges p 1 ws' ∧
      ws.length = C.edges.countP (fun e => ∃ x, e.Joins p x ∧ lev δ x < lev δ p) ∧
      ws'.length = C.edges.countP (fun e => ∃ x, e.Joins p x ∧ lev δ p < lev δ x) := by
  have hc'mem : c' ∈ Set.Icc c' c := ⟨le_rfl, (hS.lt_left.trans hS.lt_right).le⟩
  have hcmem : c ∈ Set.Icc c' c := ⟨(hS.lt_left.trans hS.lt_right).le, le_rfl⟩
  have hw' : l'.Pairwise (fun e f => hgt δ (lev δ p) f ≤ hgt δ (lev δ p) e) :=
    hl'.1.imp_of_mem fun {e f} he hf hef => hS.hgt_le h hg hc'mem ((hl'.2 e).1 he).1
      ((hl'.2 f).1 hf).1 ((hl'.2 e).1 he).2 ((hl'.2 f).1 hf).2 hef
  have hw : l.Pairwise (fun e f => hgt δ (lev δ p) f ≤ hgt δ (lev δ p) e) :=
    hl.1.imp_of_mem fun {e f} he hf hef => hS.hgt_le h hg hcmem ((hl.2 e).1 he).1
      ((hl.2 f).1 hf).1 ((hl.2 e).1 he).2 ((hl.2 f).1 hf).2 hef
  have e' := eq_filter_append_of_pairwise (fun e => hgt δ (lev δ p) e) p.2 hw'
  have e := eq_filter_append_of_pairwise (fun e => hgt δ (lev δ p) e) p.2 hw
  have hA : l'.filter (fun e => p.2 < hgt δ (lev δ p) e) =
      l.filter (fun e => p.2 < hgt δ (lev δ p) e) :=
    hS.filter_eq h hg hl' hl (fun x => decide (p.2 < x)) fun x hx => (of_decide_eq_true hx).ne'
  have hB : l'.filter (fun e => hgt δ (lev δ p) e < p.2) =
      l.filter (fun e => hgt δ (lev δ p) e < p.2) :=
    hS.filter_eq h hg hl' hl (fun x => decide (x < p.2)) fun x hx => (of_decide_eq_true hx).ne
  have hlen : (l'.filter (fun e => p.2 < hgt δ (lev δ p) e)).length = above δ C.edges p := by
    unfold above
    refine length_eq_countP (hl'.nodup.filter _) h.edges_nodup fun e => ?_
    rw [List.mem_filter, hl'.2]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨he, hcr⟩, hd⟩
      exact ⟨he, (hS.passesAbove_iff h hg he).2 ⟨hcr, hd⟩⟩
    · rintro ⟨he, hpa⟩
      have h1 := (hS.passesAbove_iff h hg he).1 hpa
      exact ⟨⟨he, h1.1⟩, h1.2⟩
  obtain ⟨ws, ws', hf1, hf2, hg1, hg2⟩ := exists_fans h hg hS.inner
  have hc1 : 0 < (-1 : ℝ) * (c' - lev δ p) := by linarith [hS.lt_left]
  have hc2 : 0 < (1 : ℝ) * (c - lev δ p) := by linarith [hS.lt_right]
  have hs1 : ∀ q, C.IsVertex q → 0 < (-1 : ℝ) * (lev δ q - lev δ p) →
      0 < (-1 : ℝ) * (lev δ q - c') := fun q hq hql => by
    rcases hS.sep q hq (fun hqp => by rw [hqp] at hql; linarith) with h3 | h3
    · linarith
    · linarith [hS.lt_right]
  have hs2 : ∀ q, C.IsVertex q → 0 < (1 : ℝ) * (lev δ q - lev δ p) →
      0 < (1 : ℝ) * (lev δ q - c) := fun q hq hql => by
    rcases hS.sep q hq (fun hqp => by rw [hqp] at hql; linarith) with h3 | h3
    · linarith [hS.lt_left]
    · linarith
  have hI := hl'.map_lab_of_isFanAt h hg hS.inner (Or.inr rfl) hc1 hs1 hf1
  have hO := hl.map_lab_of_isFanAt h hg hS.inner (Or.inl rfl) hc2 hs2 hf2
  refine ⟨(l'.filter (fun e => p.2 < hgt δ (lev δ p) e)).map (lab ν),
    (l'.filter (fun e => hgt δ (lev δ p) e < p.2)).map (lab ν), ws, ws', ?_, ?_, ?_, hg1, hg2,
    hf1, hf2, ?_, ?_⟩
  · conv_lhs => rw [e']
    rw [List.map_append, List.map_append, hI]
  · conv_lhs => rw [e]
    rw [List.map_append, List.map_append, hO, hA, hB]
  · rw [List.length_map, hlen]
  · rw [← hI, List.length_map]
    refine length_eq_countP (hl'.nodup.filter _) h.edges_nodup fun e => ?_
    rw [hl'.mem_filter_hgt_eq_iff h hg hS.inner (Or.inr rfl) hc1 hs1 e]
    simp only [decide_eq_true_eq]
    refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
    constructor <;> intro h1 <;> linarith
  · rw [← hO, List.length_map]
    refine length_eq_countP (hl.nodup.filter _) h.edges_nodup fun e => ?_
    rw [hl.mem_filter_hgt_eq_iff h hg hS.inner (Or.inl rfl) hc2 hs2 e]
    simp only [decide_eq_true_eq]
    refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
    constructor <;> intro h1 <;> linarith

end Strip

end Static

end Autonomous

end Vertices

section Boundary

/-!
## The first and the last cut

For a configuration that is valid at a generic tilt, the cut at a level between the input points
and all other vertices consists of the edges at the input points, in the order of the list of
inputs, so its labels are the domain of the configuration (`Static.IsCut.map_lab_of_ins`).  The
cut at a level between the output points and all other vertices gives the codomain
(`Static.IsCut.map_lab_of_outs`).  Both are instances of one statement on a list of points on
one side of a sweep line (`Static.IsCut.map_lab_of_boundary`).
-/

namespace Autonomous

namespace Static

universe u

variable {S : Signature.{u}} {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}

/-- The level of an end point of an edge is between the levels of its two ends. -/
theorem mem_uIcc_of_endsAt {e : Edge S.Obj} {q : ℝ × ℝ} (hq : e.EndsAt q) :
    lev δ q ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt) := by
  rcases hq with rfl | rfl
  · exact Set.left_mem_uIcc
  · exact Set.right_mem_uIcc

/-- An end point of an edge that joins `a` and `b` is `a` or `b`. -/
theorem eq_or_eq_of_joins {e : Edge S.Obj} {a b q : ℝ × ℝ} (hj : e.Joins a b) (hq : e.EndsAt q) :
    q = a ∨ q = b := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with rfl | rfl <;> simp

/-- An edge of a valid configuration that crosses a sweep line keeps its position relative to
another edge from the level of one of its end points up to that sweep line. -/
theorem hgt_lt_of_crosses (h : C.Valid δ ν) (hg : C.Generic δ) {e f : Edge S.Obj}
    (he : e ∈ C.edges) (hf : f ∈ C.edges) {c : ℝ} (hce : Crosses δ c e) (hcf : Crosses δ c f)
    {q : ℝ × ℝ} (hq : e.EndsAt q ∨ f.EndsAt q)
    (hs : lev δ q ∈ Set.uIcc (lev δ e.src) (lev δ e.tgt))
    (hs' : lev δ q ∈ Set.uIcc (lev δ f.src) (lev δ f.tgt))
    (hlt : hgt δ (lev δ q) f < hgt δ (lev δ q) e) : hgt δ c f < hgt δ c e := by
  refine hgt_lt_of_hgt_lt h he hf (lev_src_ne_lev_tgt h hg he) (lev_src_ne_lev_tgt h hg hf) hs
    hce.mem_uIcc hs' hcf.mem_uIcc (fun q' hq1 hq2 hq3 => ?_) hlt
  -- a common end point between the level of `q` and `c` is `q`
  have key : ∀ g : Edge S.Obj, Crosses δ c g → g.EndsAt q → g.EndsAt q' → lev δ q' = lev δ q := by
    intro g hcg hgq hgq'
    obtain ⟨y, hj, -⟩ := exists_joins_of_endsAt hgq
    rcases eq_or_eq_of_joins hj hgq' with rfl | rfl
    · rfl
    · rcases hcg.of_joins hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Set.uIcc_of_le h1.le] at hq3
        linarith [hq3.2]
      · rw [Set.uIcc_of_ge h2.le] at hq3
        linarith [hq3.1]
  have hlev : lev δ q' = lev δ q := by
    rcases hq with hq | hq
    · exact key e hce hq hq1
    · exact key f hcf hq hq2
  rw [hlev]
  exact hlt.ne'

/-- The labels of the cut at a level next to a list of points on one side of the sweep line of
that level: if every point of the list is an end point of exactly one edge, these edges are
the edges that cross the sweep line, and the list is ordered so that the edge of an earlier
point is above the edge of a later point at the levels of both points, then the labels of the
cut are the labels of the points. -/
theorem IsCut.map_lab_of_boundary (h : C.Valid δ ν) (hg : C.Generic δ) {c : ℝ}
    {pts : List ((ℝ × ℝ) × S.Obj × ℤ)}
    (h1 : ∀ x ∈ pts, ∃ e ∈ C.edges, e.EndsAt x.1 ∧ lab ν e = x.2)
    (h2 : ∀ e ∈ C.edges, ∀ q, e.EndsAt q → q ∈ pts.map Prod.fst → (q, lab ν e) ∈ pts)
    (h3 : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, ∀ q ∈ pts.map Prod.fst, e.EndsAt q → e'.EndsAt q →
      e = e')
    (h4 : pts.Pairwise fun a b => ∀ e ∈ C.edges, ∀ f ∈ C.edges, e.EndsAt a.1 → f.EndsAt b.1 →
      hgt δ (lev δ a.1) f < hgt δ (lev δ a.1) e ∧ hgt δ (lev δ b.1) f < hgt δ (lev δ b.1) e)
    (h5 : ∀ e ∈ C.edges, Crosses δ c e ↔ ∃ q ∈ pts.map Prod.fst, e.EndsAt q)
    (h6 : ∀ x ∈ pts, ∀ y ∈ pts, 0 < (lev δ x.1 - c) * (lev δ y.1 - c))
    {l : List (Edge S.Obj)} (hl : IsCut C δ c l) : l.map (lab ν) = pts.map Prod.snd := by
  -- the end point of an edge in the list
  obtain ⟨near, hnear⟩ : ∃ near : Edge S.Obj → ℝ × ℝ, ∀ e ∈ C.edges, ∀ q ∈ pts.map Prod.fst,
      e.EndsAt q → near e = q := by
    classical
    refine ⟨fun e => if e.src ∈ pts.map Prod.fst then e.src else e.tgt, fun e he q hq hqe => ?_⟩
    rcases hqe with rfl | rfl
    · exact if_pos hq
    · have hsrc : e.src ∉ pts.map Prod.fst := by
        intro hsrc
        obtain ⟨x, hx, hx'⟩ := List.mem_map.1 hsrc
        obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hq
        have h7 := h6 x hx y hy
        rw [hx', hy'] at h7
        rcases (h5 e he).2 ⟨_, hq, Or.inr rfl⟩ with ⟨h8, h9⟩ | ⟨h8, h9⟩
        · exact absurd h7 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
        · exact absurd h7 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
      exact if_neg hsrc
  have hmemJ : ∀ e ∈ l, e ∈ C.edges ∧ near e ∈ pts.map Prod.fst ∧ e.EndsAt (near e) := by
    intro e hel
    obtain ⟨he, hcr⟩ := (hl.2 e).1 hel
    obtain ⟨q, hq, hqe⟩ := (h5 e he).1 hcr
    rw [hnear e he q hq hqe]
    exact ⟨he, hq, hqe⟩
  have hJ : l.map (fun e => (near e, lab ν e)) = pts := by
    refine eq_of_pairwise_of_mem_iff
      (r := fun a b => ∀ e ∈ C.edges, ∀ f ∈ C.edges, e.EndsAt a.1 → f.EndsAt b.1 →
        hgt δ c f < hgt δ c e) (fun a ha b hb hab hba => ?_) ?_ ?_ fun x => ?_
    · obtain ⟨e, hel, rfl⟩ := List.mem_map.1 ha
      obtain ⟨f, hfl, rfl⟩ := List.mem_map.1 hb
      obtain ⟨he, -, hee⟩ := hmemJ e hel
      obtain ⟨hf, -, hfe⟩ := hmemJ f hfl
      exact lt_asymm (hab e he f hf hee hfe) (hba f hf e he hfe hee)
    · rw [List.pairwise_map]
      refine hl.1.imp_of_mem ?_
      intro e f hel hfl hef e₂ he₂ f₂ hf₂ hee₂ hfe₂
      obtain ⟨he, hne, hee⟩ := hmemJ e hel
      obtain ⟨hf, hnf, hfe⟩ := hmemJ f hfl
      rw [h3 e₂ he₂ e he _ hne hee₂ hee, h3 f₂ hf₂ f hf _ hnf hfe₂ hfe]
      exact hef
    · refine h4.imp_of_mem ?_
      intro a b ha hb hab e he f hf hea hfb
      obtain ⟨hab1, hab2⟩ := hab e he f hf hea hfb
      have hce : Crosses δ c e := (h5 e he).2 ⟨a.1, List.mem_map_of_mem ha, hea⟩
      have hcf : Crosses δ c f := (h5 f hf).2 ⟨b.1, List.mem_map_of_mem hb, hfb⟩
      have hside := h6 a ha b hb
      have hac := hce.lev_ne hea
      have hbc := hcf.lev_ne hfb
      -- the level of one of the two points is between the level of the other one and `c`
      have hcase : lev δ b.1 ∈ Set.uIcc (lev δ a.1) c ∨ lev δ a.1 ∈ Set.uIcc (lev δ b.1) c := by
        rcases lt_or_gt_of_ne hac with h7 | h7
        · have h8 : lev δ b.1 < c := by
            by_contra hcon
            exact absurd hside (not_lt.2
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
          rcases le_total (lev δ a.1) (lev δ b.1) with h9 | h9
          · exact Or.inl (Set.mem_uIcc.2 (Or.inl ⟨h9, h8.le⟩))
          · exact Or.inr (Set.mem_uIcc.2 (Or.inl ⟨h9, h7.le⟩))
        · have h8 : c < lev δ b.1 := by
            by_contra hcon
            exact absurd hside (not_lt.2
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
          rcases le_total (lev δ a.1) (lev δ b.1) with h9 | h9
          · exact Or.inr (Set.mem_uIcc.2 (Or.inr ⟨h7.le, h9⟩))
          · exact Or.inl (Set.mem_uIcc.2 (Or.inr ⟨h8.le, h9⟩))
      rcases hcase with h7 | h7
      · exact hgt_lt_of_crosses h hg he hf hce hcf (Or.inr hfb)
          (Set.uIcc_subset_uIcc (mem_uIcc_of_endsAt hea) hce.mem_uIcc h7)
          (mem_uIcc_of_endsAt hfb) hab2
      · exact hgt_lt_of_crosses h hg he hf hce hcf (Or.inl hea) (mem_uIcc_of_endsAt hea)
          (Set.uIcc_subset_uIcc (mem_uIcc_of_endsAt hfb) hcf.mem_uIcc h7) hab1
    · rw [List.mem_map]
      constructor
      · rintro ⟨e, hel, rfl⟩
        obtain ⟨he, hne, hee⟩ := hmemJ e hel
        exact h2 e he _ hee hne
      · intro hx
        obtain ⟨e, he, hex, hlab⟩ := h1 x hx
        have hq : x.1 ∈ pts.map Prod.fst := List.mem_map_of_mem hx
        refine ⟨e, (hl.2 e).2 ⟨he, (h5 e he).2 ⟨x.1, hq, hex⟩⟩, ?_⟩
        rw [hnear e he x.1 hq hex]
        exact Prod.ext rfl hlab
  rw [← hJ, List.map_map]
  rfl

/-- No input point of a valid configuration is an output point. -/
theorem not_isOut_of_isIn (h : C.Valid δ ν) {q : ℝ × ℝ} (hq : C.IsIn q) : ¬ C.IsOut q := by
  intro hq'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  obtain ⟨e, he, hex, -⟩ := h.ins_edge x hx
  obtain ⟨y, hj, hy⟩ := exists_joins_of_endsAt hex
  have hyv := isVertex_of_endsAt he hy
  have h1 := lev_lt_of_isIn h hq hyv (not_isIn_of_joins h he hj hq)
  have h2 := lev_lt_of_isOut h hq' hyv (not_isOut_of_joins h he hj hq')
  exact lt_asymm h1 h2

/-- The labels of the cut at a level between the input points and all other vertices are the
domain of the configuration. -/
theorem IsCut.map_lab_of_ins (h : C.Valid δ ν) (hg : C.Generic δ) {c : ℝ}
    (hin : ∀ x ∈ C.ins, lev δ x.1 < c) (hout : ∀ x ∈ C.outs, c < lev δ x.1)
    (hinner : ∀ q, C.IsInner q → c < lev δ q) {l : List (Edge S.Obj)} (hl : IsCut C δ c l) :
    l.map (lab ν) = C.dom := by
  have hafter : ∀ q, C.IsVertex q → ¬ C.IsIn q → c < lev δ q := by
    intro q hq hq'
    by_cases hqo : C.IsOut q
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hqo
      exact hout x hx
    · exact hinner q ⟨hq, hq', hqo⟩
  refine hl.map_lab_of_boundary h hg h.ins_edge
    (fun e he q hq hq' => h.edge_ins e he q hq hq')
    (fun e he e' he' q hq hqe hqe' => eq_of_endsAt_of_isIn_or_isOut h he he' (Or.inl hq) hqe hqe')
    ?_ (fun e he => ⟨fun hcr => ?_, ?_⟩)
    (fun x hx y hy => mul_pos_of_neg_of_neg (sub_neg.2 (hin x hx)) (sub_neg.2 (hin y hy)))
  · refine h.ins_order.imp_of_mem ?_
    intro a b ha hb hab e he f hf hea hfb
    obtain ⟨a', hja, ha'⟩ := exists_joins_of_endsAt hea
    obtain ⟨b', hjb, hb'⟩ := exists_joins_of_endsAt hfb
    obtain ⟨hX, hY⟩ := hab a' b' ⟨e, he, hja⟩ ⟨f, hf, hjb⟩
    have hIa : C.IsIn a.1 := List.mem_map_of_mem ha
    have hIb : C.IsIn b.1 := List.mem_map_of_mem hb
    have hla : lev δ a.1 < lev δ a' :=
      lev_lt_of_isIn h hIa (isVertex_of_endsAt he ha') (not_isIn_of_joins h he hja hIa)
    have hlb : lev δ b.1 < lev δ b' :=
      lev_lt_of_isIn h hIb (isVertex_of_endsAt hf hb') (not_isIn_of_joins h hf hjb hIb)
    rw [cross_eq_mul hla.ne b.1, ← hgt_of_joins hja hla.ne] at hX
    rw [cross_eq_mul hlb.ne a.1, ← hgt_of_joins hjb hlb.ne] at hY
    rw [hgt_of_endsAt hea (lev_src_ne_lev_tgt h hg he),
      hgt_of_endsAt hfb (lev_src_ne_lev_tgt h hg hf)]
    constructor
    · by_contra hcon
      exact absurd hY (not_lt.2
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
    · by_contra hcon
      exact absurd hX (not_lt.2 (mul_nonneg (by linarith) (by linarith)))
  · obtain ⟨a, b, hj, hla, hlb⟩ := hcr.exists_joins
    have hae := endsAt_of_joins hj
    refine ⟨a, ?_, hae⟩
    by_contra hcon
    exact absurd (hafter a (isVertex_of_endsAt he hae) hcon) (not_lt.2 hla.le)
  · rintro ⟨q, hq, hqe⟩
    obtain ⟨y, hj, hy⟩ := exists_joins_of_endsAt hqe
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact crosses_of_joins hj (hin x hx)
      (hafter y (isVertex_of_endsAt he hy) (not_isIn_of_joins h he hj hq))

/-- The labels of the cut at a level between the output points and all other vertices are the
codomain of the configuration. -/
theorem IsCut.map_lab_of_outs (h : C.Valid δ ν) (hg : C.Generic δ) {c : ℝ}
    (hin : ∀ x ∈ C.ins, lev δ x.1 < c) (hout : ∀ x ∈ C.outs, c < lev δ x.1)
    (hinner : ∀ q, C.IsInner q → lev δ q < c) {l : List (Edge S.Obj)} (hl : IsCut C δ c l) :
    l.map (lab ν) = C.cod := by
  have hbefore : ∀ q, C.IsVertex q → ¬ C.IsOut q → lev δ q < c := by
    intro q hq hq'
    by_cases hqi : C.IsIn q
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hqi
      exact hin x hx
    · exact hinner q ⟨hq, hqi, hq'⟩
  refine hl.map_lab_of_boundary h hg h.outs_edge
    (fun e he q hq hq' => h.edge_outs e he q hq hq')
    (fun e he e' he' q hq hqe hqe' => eq_of_endsAt_of_isIn_or_isOut h he he' (Or.inr hq) hqe hqe')
    ?_ (fun e he => ⟨fun hcr => ?_, ?_⟩)
    (fun x hx y hy => mul_pos (sub_pos.2 (hout x hx)) (sub_pos.2 (hout y hy)))
  · refine h.outs_order.imp_of_mem ?_
    intro a b ha hb hab e he f hf hea hfb
    obtain ⟨a', hja, ha'⟩ := exists_joins_of_endsAt hea
    obtain ⟨b', hjb, hb'⟩ := exists_joins_of_endsAt hfb
    obtain ⟨hX, hY⟩ := hab a' b' ⟨e, he, hja⟩ ⟨f, hf, hjb⟩
    have hOa : C.IsOut a.1 := List.mem_map_of_mem ha
    have hOb : C.IsOut b.1 := List.mem_map_of_mem hb
    have hla : lev δ a' < lev δ a.1 :=
      lev_lt_of_isOut h hOa (isVertex_of_endsAt he ha') (not_isOut_of_joins h he hja hOa)
    have hlb : lev δ b' < lev δ b.1 :=
      lev_lt_of_isOut h hOb (isVertex_of_endsAt hf hb') (not_isOut_of_joins h hf hjb hOb)
    rw [cross_eq_mul hla.ne b.1, ← hgt_of_joins (joins_symm hja) hla.ne] at hX
    rw [cross_eq_mul hlb.ne a.1, ← hgt_of_joins (joins_symm hjb) hlb.ne] at hY
    rw [hgt_of_endsAt hea (lev_src_ne_lev_tgt h hg he),
      hgt_of_endsAt hfb (lev_src_ne_lev_tgt h hg hf)]
    constructor
    · by_contra hcon
      exact absurd hY (not_lt.2
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
    · by_contra hcon
      exact absurd hX (not_lt.2 (mul_nonneg (by linarith) (by linarith)))
  · obtain ⟨a, b, hj, hla, hlb⟩ := hcr.exists_joins
    have hbe := endsAt_of_joins (joins_symm hj)
    refine ⟨b, ?_, hbe⟩
    by_contra hcon
    exact absurd (hbefore b (isVertex_of_endsAt he hbe) hcon) (not_lt.2 hlb.le)
  · rintro ⟨q, hq, hqe⟩
    obtain ⟨y, hj, hy⟩ := exists_joins_of_endsAt hqe
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact crosses_of_joins (joins_symm hj)
      (hbefore y (isVertex_of_endsAt he hy) (not_isOut_of_joins h he hj hq)) (hout x hx)

end Static

end Autonomous

end Boundary

section Path

/-! ## The induction over the inner vertices -/

namespace Autonomous

universe u

open WordCat

variable {S : Signature.{u}}

namespace Static

variable {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}

/-- Between two finite sets of real numbers, the first below the second, there is a number. -/
theorem exists_between_finsets (A B : Finset ℝ) (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ c, (∀ a ∈ A, a < c) ∧ ∀ b ∈ B, c < b := by
  rcases A.eq_empty_or_nonempty with rfl | hA <;> rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨B.min' hB - 1, by simp, fun b hb => by linarith [Finset.min'_le B b hb]⟩
  · exact ⟨A.max' hA + 1, fun a ha => by linarith [Finset.le_max' A a ha], by simp⟩
  · have h1 := hAB _ (A.max'_mem hA) _ (B.min'_mem hB)
    exact ⟨(A.max' hA + B.min' hB) / 2, fun a ha => by linarith [Finset.le_max' A a ha],
      fun b hb => by linarith [Finset.min'_le B b hb]⟩

/-- A point that carries a generator is an inner vertex. -/
theorem isInner_of_genAt_isSome (h : C.Valid δ ν) {p : ℝ × ℝ}
    (hp : (genAt ν C.edges C.boxes p).isSome) : C.IsInner p := by
  by_cases hb : C.IsBox p
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    exact ⟨Or.inr hb, (h.box_inner b hb').1, (h.box_inner b hb').2⟩
  · have h1 : ∃ e ∈ C.edges, e.tgt = p := by
      by_contra hcon
      rw [genAt_eq_none_of_forall_tgt_ne hb fun e he het => hcon ⟨e, he, het⟩] at hp
      exact absurd hp (by simp)
    have h2 : ∃ e ∈ C.edges, e.src = p := by
      by_contra hcon
      rw [genAt_eq_none_of_forall_src_ne hb fun e he hes => hcon ⟨e, he, hes⟩] at hp
      exact absurd hp (by simp)
    obtain ⟨e, he, rfl⟩ := h1
    obtain ⟨e', he', he'p⟩ := h2
    have h3 := h.joint_inner e he e' he' he'p.symm
    exact ⟨Or.inl ⟨e, he, Or.inr rfl⟩, h3.1, h3.2⟩

/-- The level `c` lies after the input points and before the output points, and no inner vertex
lies on the sweep line of level `c`. -/
structure Good (C : Cfg S) (δ c : ℝ) : Prop where
  /-- The input points lie before the level. -/
  ins : ∀ x ∈ C.ins, lev δ x.1 < c
  /-- The output points lie after the level. -/
  outs : ∀ x ∈ C.outs, c < lev δ x.1
  /-- No inner vertex lies on the sweep line of the level. -/
  inner : ∀ q, C.IsInner q → lev δ q ≠ c

/-- The levels of the vertices of a configuration form a finite set. -/
theorem exists_finset_lev (C : Cfg S) (δ : ℝ) :
    ∃ V : Finset ℝ, ∀ q, C.IsVertex q → lev δ q ∈ V := by
  classical
  refine ⟨((C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst).map
    (lev δ)).toFinset, fun q hq => ?_⟩
  rw [List.mem_toFinset]
  refine List.mem_map_of_mem ?_
  rcases hq with ⟨e, he, rfl | rfl⟩ | hq
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  · exact List.mem_append_right _ hq

/-- The skeleton of the sweep along a list of points followed by a point with a generator. -/
theorem skelOf_append_singleton {es : List (Edge S.Obj)} {bs : List ((ℝ × ℝ) × S.Mor)}
    (l : List (ℝ × ℝ)) {p : ℝ × ℝ} {g : Gen S.wordSig} (hg : genAt ν es bs p = some g) :
    skelOf δ ν es bs (l ++ [p]) = skelOf δ ν es bs l ++ [(above δ es p, g)] := by
  simp [skelOf, List.filterMap_append, hg]

/-- A path to a list of strands is a path to an equal list. -/
theorem isPath_congr {T : Sig.{u}} {X Y Y' : List T.Label} {w : List (Slab T)}
    (h : IsPath X w Y) (e : Y = Y') : IsPath X w Y' := e ▸ h

/-- A path given by positions and generators, followed by one more slab that fits the list of
strands that it reaches. -/
theorem isPath_foldWord_snoc {T : Sig.{u}} {X Y A B : List T.Label} {sk : List (ℕ × Gen T)}
    {k : ℕ} {g : Gen T} (h : IsPath X (foldWord X sk) (A ++ (g.dom ++ B))) (hk : A.length = k)
    (hY : Y = A ++ (g.cod ++ B)) : IsPath X (foldWord X (sk ++ [(k, g)])) Y := by
  subst hk hY
  rw [isPath_foldWord_append]
  refine ⟨h.to_foldState, ?_⟩
  rw [h.foldState_eq, foldWord_cons_append]
  exact ⟨rfl, rfl⟩

/-- At every level between the inputs and the outputs that is not the level of an inner vertex,
the slabs of the events passed before that level form a path from the domain to the labels of
the cut at that level. -/
theorem isPath_of_good (h : C.Valid δ ν) (hg : C.Generic δ) (c : ℝ) (hgood : Good C δ c)
    (l : List (Edge S.Obj)) (hl : IsCut C δ c l) :
    IsPath C.dom (foldWord C.dom (skelOf δ ν C.edges C.boxes
      ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c))) (l.map (lab ν)) := by
  obtain ⟨V, hV⟩ := exists_finset_lev C δ
  suffices main : ∀ n : ℕ, ∀ c, Good C δ c → ∀ l, IsCut C δ c l → (V.filter (· < c)).card = n →
      IsPath C.dom (foldWord C.dom (skelOf δ ν C.edges C.boxes
        ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c))) (l.map (lab ν)) from
    main _ c hgood l hl rfl
  clear hgood hl l c
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro c hgood l hl hn
  by_cases hex : ∃ q, C.IsInner q ∧ lev δ q < c
  · -- the last inner vertex before the level `c`
    obtain ⟨p, hp, hpc, hmax⟩ : ∃ p, C.IsInner p ∧ lev δ p < c ∧
        ∀ q, C.IsInner q → lev δ q < c → lev δ q ≤ lev δ p := by
      classical
      have hne : (V.filter fun x => x < c ∧ ∃ q, C.IsInner q ∧ lev δ q = x).Nonempty := by
        obtain ⟨q, hq, hqc⟩ := hex
        exact ⟨lev δ q, Finset.mem_filter.2 ⟨hV q hq.1, hqc, q, hq, rfl⟩⟩
      obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image _ id hne
      obtain ⟨-, hmc, p, hp, rfl⟩ := Finset.mem_filter.1 hm
      exact ⟨p, hp, hmc, fun q hq hqc =>
        hmmax _ (Finset.mem_filter.2 ⟨hV q hq.1, hqc, q, hq, rfl⟩)⟩
    -- a level just before that vertex
    obtain ⟨c', hc'V, hc'p⟩ : ∃ c', (∀ x ∈ V, x < lev δ p → x < c') ∧ c' < lev δ p := by
      obtain ⟨c', h1, h2⟩ := exists_between_finsets (V.filter (· < lev δ p)) {lev δ p}
        (fun a ha b hb => by
          rw [Finset.mem_singleton.1 hb]
          exact (Finset.mem_filter.1 ha).2)
      exact ⟨c', fun x hx hxp => h1 x (Finset.mem_filter.2 ⟨hx, hxp⟩),
        h2 _ (Finset.mem_singleton_self _)⟩
    have hsep : ∀ q, C.IsVertex q → q ≠ p → lev δ q < c' ∨ c < lev δ q := by
      intro q hq hqp
      by_cases hqi : C.IsIn q
      · exact Or.inl (hc'V _ (hV q hq) (lev_lt_of_isIn h hqi hp.1 hp.2.1))
      by_cases hqo : C.IsOut q
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hqo
        exact Or.inr (hgood.outs x hx)
      have hqin : C.IsInner q := ⟨hq, hqi, hqo⟩
      rcases lt_or_gt_of_ne (lev_ne_of_isInner h hg hp hq hqp) with h1 | h1
      · exact Or.inl (hc'V _ (hV q hq) h1)
      · refine Or.inr (lt_of_le_of_ne (not_lt.1 fun h2 => ?_) (hgood.inner q hqin).symm)
        exact absurd (hmax q hqin h2) (not_le.2 h1)
    have hS : Strip C δ p c' c := ⟨hp, hc'p, hpc, hsep⟩
    have hgood' : Good C δ c' := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun q hq => ?_⟩
      · have hxi : C.IsIn x.1 := List.mem_map_of_mem hx
        obtain ⟨e, he, hex', -⟩ := h.ins_edge x hx
        exact hc'V _ (hV _ (isVertex_of_endsAt he hex')) (lev_lt_of_isIn h hxi hp.1 hp.2.1)
      · exact (hc'p.trans hpc).trans (hgood.outs x hx)
      · by_cases hqp : q = p
        · rw [hqp]
          exact hc'p.ne'
        · rcases hsep q hq.1 hqp with h1 | h1
          · exact h1.ne
          · exact ((hc'p.trans hpc).trans h1).ne'
    obtain ⟨l', hl'⟩ := exists_isCut h hg c'
    have hcard : (V.filter (· < c')).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
        ⟨lev δ p, Finset.mem_filter.2 ⟨hV p hp.1, hpc⟩, fun hx => ?_⟩)
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
          ((Finset.mem_filter.1 hx).2.trans hc'p).trans hpc⟩
      · exact absurd (Finset.mem_filter.1 hx).2 (not_lt.2 hc'p.le)
    have ih' := ih _ hcard c' hgood' l' hl' rfl
    obtain ⟨A, B, ws, ws', e1, e2, hlen, hg1, hg2, -⟩ := hS.exists_decomp h hg hl' hl
    have hev : ∀ q ∈ events δ ν C.edges C.boxes, q ≠ p → (lev δ q < c ↔ lev δ q < c') := by
      intro q hq hqp
      rcases hsep q (isInner_of_genAt_isSome h (mem_events.1 hq)).1 hqp with h1 | h1
      · exact iff_of_true (h1.trans (hc'p.trans hpc)) h1
      · exact iff_of_false (not_lt.2 h1.le) (not_lt.2 ((hc'p.trans hpc).trans h1).le)
    cases hgen : genAt ν C.edges C.boxes p with
    | none =>
      have hfil : ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c) =
          (events δ ν C.edges C.boxes).filter fun q => lev δ q < c' := by
        refine List.filter_congr fun q hq => ?_
        have hqp : q ≠ p := by
          rintro rfl
          have hq' := mem_events.1 hq
          rw [hgen] at hq'
          exact absurd hq' (by simp)
        exact decide_eq_decide.2 (hev q hq hqp)
      have hll : l'.map (lab ν) = l.map (lab ν) := by rw [e1, e2, hg2 hgen]
      rw [hfil]
      exact isPath_congr ih' hll
    | some g =>
      obtain ⟨rfl, rfl⟩ := hg1 g hgen
      have hpe : p ∈ events δ ν C.edges C.boxes := mem_events.2 (by rw [hgen]; rfl)
      have hfil : ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c) =
          ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c') ++ [p] := by
        refine eq_of_pairwise_before (δ := δ) (pairwise_events.sublist List.filter_sublist)
          ?_ fun q => ?_
        · refine List.pairwise_append.2 ⟨pairwise_events.sublist List.filter_sublist,
            List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.1 hb]
          exact Or.inl ((of_decide_eq_true (List.mem_filter.1 ha).2).trans hc'p)
        · rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_singleton,
            decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · rintro ⟨hq, hqc⟩
            by_cases hqp : q = p
            · exact Or.inr hqp
            · exact Or.inl ⟨hq, (hev q hq hqp).1 hqc⟩
          · rintro (⟨hq, hqc⟩ | rfl)
            · exact ⟨hq, hqc.trans (hc'p.trans hpc)⟩
            · exact ⟨hpe, hpc⟩
      rw [hfil, skelOf_append_singleton _ hgen]
      exact isPath_foldWord_snoc (isPath_congr ih' e1) hlen e2
  · -- no inner vertex before the level `c`: the cut consists of the edges at the inputs
    have hinner : ∀ q, C.IsInner q → c < lev δ q := fun q hq =>
      lt_of_le_of_ne (not_lt.1 fun h1 => hex ⟨q, hq, h1⟩) (hgood.inner q hq).symm
    have hfil : ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c) = [] := by
      refine List.filter_eq_nil_iff.2 fun q hq => ?_
      have := hinner q (isInner_of_genAt_isSome h (mem_events.1 hq))
      simpa using this.le
    rw [hfil]
    exact (hl.map_lab_of_ins h hg hgood.ins hgood.outs hinner).symm

end Static

/-- The sweep of a configuration that is valid for the sweep lines of a generic tilt is a path
of the word category from the labels of its inputs to the labels of its outputs. -/
theorem Cfg.Valid.isPath_sweepAt {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    (hg : C.Generic δ) : IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod := by
  -- a level after all vertices that are not output points and before the output points
  obtain ⟨c, hc1, hc2⟩ : ∃ c, (∀ q, C.IsVertex q → ¬ C.IsOut q → lev δ q < c) ∧
      ∀ x ∈ C.outs, c < lev δ x.1 := by
    classical
    obtain ⟨V, hV⟩ := Static.exists_finset_lev C δ
    obtain ⟨c, h1, h2⟩ := Static.exists_between_finsets
      (V.filter fun x => ∃ q, C.IsVertex q ∧ ¬ C.IsOut q ∧ lev δ q = x)
      (V.filter fun x => ∃ q, C.IsOut q ∧ lev δ q = x) (fun a ha b hb => by
        obtain ⟨-, q, hq, hqo, rfl⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, q', hq', rfl⟩ := Finset.mem_filter.1 hb
        exact Static.lev_lt_of_isOut h hq' hq hqo)
    refine ⟨c, fun q hq hqo => h1 _ (Finset.mem_filter.2 ⟨hV q hq, q, hq, hqo, rfl⟩),
      fun x hx => ?_⟩
    obtain ⟨e, he, hex, -⟩ := h.outs_edge x hx
    exact h2 _ (Finset.mem_filter.2 ⟨hV _ (Static.isVertex_of_endsAt he hex), x.1,
      List.mem_map_of_mem hx, rfl⟩)
  have hin : ∀ x ∈ C.ins, lev δ x.1 < c := by
    intro x hx
    obtain ⟨e, he, hex, -⟩ := h.ins_edge x hx
    exact hc1 _ (Static.isVertex_of_endsAt he hex)
      (Static.not_isOut_of_isIn h (List.mem_map_of_mem hx))
  have hinner : ∀ q, C.IsInner q → lev δ q < c := fun q hq => hc1 q hq.1 hq.2.2
  have hgood : Static.Good C δ c := ⟨hin, hc2, fun q hq => (hinner q hq).ne⟩
  obtain ⟨l, hl⟩ := Static.exists_isCut h hg c
  have key := Static.isPath_of_good h hg c hgood l hl
  have hfil : ((events δ ν C.edges C.boxes).filter fun q => lev δ q < c) =
      events δ ν C.edges C.boxes := by
    refine List.filter_eq_self.2 fun q hq => ?_
    simpa using hinner q (Static.isInner_of_genAt_isSome h (mem_events.1 hq))
  rw [hfil] at key
  exact Static.isPath_congr key (hl.map_lab_of_outs h hg hin hc2 hinner)

open Classical in
/-- For a configuration that is valid for the sweep lines of a generic tilt and a point `p`
whose sweep line lies after the inputs, before the outputs and contains no inner vertex, the
number of strands after the slabs of the events passed before `p` is the number of edges that
the sweep line through `p` meets. -/
theorem Cfg.Valid.length_foldState {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    (hg : C.Generic δ) (p : ℝ × ℝ) (h₁ : ∀ x ∈ C.ins, lev δ x.1 < lev δ p)
    (h₂ : ∀ x ∈ C.outs, lev δ p < lev δ x.1) (h₃ : ∀ q, C.IsInner q → lev δ q ≠ lev δ p) :
    (foldState C.dom (skelOf δ ν C.edges C.boxes
      ((events δ ν C.edges C.boxes).filter fun q => Before δ q p))).length =
      C.edges.countP fun e => e.Spans δ p := by
  obtain ⟨l, hl⟩ := Static.exists_isCut h hg (lev δ p)
  have key := Static.isPath_of_good h hg (lev δ p) ⟨h₁, h₂, h₃⟩ l hl
  have hfil : ((events δ ν C.edges C.boxes).filter fun q => Before δ q p) =
      (events δ ν C.edges C.boxes).filter fun q => lev δ q < lev δ p := by
    refine List.filter_congr fun q hq => ?_
    have hq' := Static.isInner_of_genAt_isSome h (mem_events.1 hq)
    refine decide_eq_decide.2 ⟨?_, Or.inl⟩
    rintro (h1 | ⟨h1, -⟩)
    · exact h1
    · exact absurd h1 (h₃ q hq')
  rw [hfil, key.foldState_eq]
  refine (List.length_map _).trans ?_
  refine Static.length_eq_countP hl.nodup h.edges_nodup fun e => ?_
  rw [hl.2]
  simp only [decide_eq_true_eq]
  refine and_congr_right fun he => ?_
  have hv : ∀ q, e.EndsAt q → (Before δ q p ↔ lev δ q < lev δ p) ∧
      (Before δ p q ↔ lev δ p < lev δ q) := by
    intro q hq
    have hne : lev δ q ≠ lev δ p := by
      have hqv := Static.isVertex_of_endsAt he hq
      by_cases hqi : C.IsIn q
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hqi
        exact (h₁ x hx).ne
      by_cases hqo : C.IsOut q
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hqo
        exact (h₂ x hx).ne'
      exact h₃ q ⟨hqv, hqi, hqo⟩
    constructor
    · refine ⟨?_, Or.inl⟩
      rintro (h1 | ⟨h1, -⟩)
      · exact h1
      · exact absurd h1 hne
    · refine ⟨?_, Or.inl⟩
      rintro (h1 | ⟨h1, -⟩)
      · exact h1
      · exact absurd h1.symm hne
  unfold Static.Crosses Edge.Spans
  rw [(hv _ (Or.inl rfl)).1, (hv _ (Or.inl rfl)).2, (hv _ (Or.inr rfl)).1, (hv _ (Or.inr rfl)).2]

end Autonomous

end Path
