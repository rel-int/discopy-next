/-
Diagrams without interior vertices are strips.
-/
import Canon.Lemmas.Autonomous.Strip
import Mathlib.Data.List.Sort

/-!
# Diagrams without interior vertices

A diagram in which no edge ends strictly between the two sides and which has no box is a strip:
its edges are straight wires from the left side to the right side, and they do not cross, so
the `i`-th input is joined to the `i`-th output.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- A diagram without interior vertices has no box. -/
theorem boxes_eq_nil_of_vertices_eq_empty (D : Diagram S) (h : D.vertices = ∅) :
    D.boxes = [] := by
  rcases hb : D.boxes with _ | ⟨b, l⟩
  · rfl
  · have : b.1 ∈ D.vertices := D.box_mem_vertices (by rw [hb]; exact List.mem_cons_self)
    rw [h] at this
    exact absurd this (Set.notMem_empty _)

/-- In a diagram without interior vertices every end point of an edge lies on one of the two
sides. -/
theorem fst_eq_left_or_right_of_vertices_eq_empty (D : Diagram S) (h : D.vertices = ∅)
    {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    p.1 = D.left ∨ p.1 = D.right := by
  by_contra hne
  rw [not_or] at hne
  have h1 := D.edge_mem e he p hp
  have : p ∈ D.vertices :=
    ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2.1 hne.2, Or.inl ⟨e, he, hp⟩⟩
  rw [h] at this
  exact absurd this (Set.notMem_empty _)

/-- In a diagram without interior vertices an edge that ends at a point of the left side joins
it to a point of the right side. -/
theorem exists_joins_of_endsAt_left (D : Diagram S) (h : D.vertices = ∅) {e : Edge S.Obj}
    (he : e ∈ D.edges) {y : ℝ} (hp : e.EndsAt (D.left, y)) :
    ∃ z : ℝ, e.Joins (D.left, y) (D.right, z) := by
  have hne := (D.edge_ins e he _ hp rfl).2
  rcases hp with hp | hp
  · have h1 : e.src.1 = D.left := by rw [hp]
    rcases D.fst_eq_left_or_right_of_vertices_eq_empty h he (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨e.tgt.2, Or.inl ⟨hp, Prod.ext h2 rfl⟩⟩
  · have h1 : e.tgt.1 = D.left := by rw [hp]
    rcases D.fst_eq_left_or_right_of_vertices_eq_empty h he (Or.inl rfl) with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · exact ⟨e.src.2, Or.inr ⟨Prod.ext h2 rfl, hp⟩⟩

/-- In a diagram without interior vertices an edge that ends at a point of the right side joins
a point of the left side to it. -/
theorem exists_joins_of_endsAt_right (D : Diagram S) (h : D.vertices = ∅) {e : Edge S.Obj}
    (he : e ∈ D.edges) {z : ℝ} (hp : e.EndsAt (D.right, z)) :
    ∃ y : ℝ, e.Joins (D.left, y) (D.right, z) := by
  have hne := (D.edge_outs e he _ hp rfl).2
  rcases hp with hp | hp
  · have h1 : e.src.1 = D.right := by rw [hp]
    rcases D.fst_eq_left_or_right_of_vertices_eq_empty h he (Or.inr rfl) with h2 | h2
    · exact ⟨e.tgt.2, Or.inr ⟨hp, Prod.ext h2 rfl⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  · have h1 : e.tgt.1 = D.right := by rw [hp]
    rcases D.fst_eq_left_or_right_of_vertices_eq_empty h he (Or.inl rfl) with h2 | h2
    · exact ⟨e.src.2, Or.inl ⟨Prod.ext h2 rfl, hp⟩⟩
    · exact absurd (h2.trans h1.symm) hne

/-- Every edge of a diagram without interior vertices joins a point of the left side to a point
of the right side. -/
theorem exists_joins_of_vertices_eq_empty (D : Diagram S) (h : D.vertices = ∅) {e : Edge S.Obj}
    (he : e ∈ D.edges) : ∃ y z : ℝ, e.Joins (D.left, y) (D.right, z) := by
  rcases D.fst_eq_left_or_right_of_vertices_eq_empty h he (Or.inl rfl) with h1 | h1
  · obtain ⟨z, hz⟩ := D.exists_joins_of_endsAt_left h he (y := e.src.2) (Or.inl (Prod.ext h1 rfl))
    exact ⟨_, z, hz⟩
  · obtain ⟨y, hy⟩ :=
      D.exists_joins_of_endsAt_right h he (z := e.src.2) (Or.inl (Prod.ext h1 rfl))
    exact ⟨y, _, hy⟩

/-- Distinct edges of a diagram without interior vertices have no common end point. -/
theorem eq_of_endsAt_of_vertices_eq_empty (D : Diagram S) (h : D.vertices = ∅)
    {e e' : Edge S.Obj} (he : e ∈ D.edges) (he' : e' ∈ D.edges) {p : ℝ × ℝ} (hp : e.EndsAt p)
    (hp' : e'.EndsAt p) : e = e' := by
  have hb : ∀ q : ℝ × ℝ, q ∉ D.boxes.map Prod.fst := by
    rw [D.boxes_eq_nil_of_vertices_eq_empty h]
    simp
  have hside := D.fst_eq_left_or_right_of_vertices_eq_empty h he hp
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · exact D.src_inj e he e' he' (hp.trans hp'.symm) (hb _)
  · have := D.joint_mem e' he' e he (hp'.trans hp.symm)
    rw [hp'] at this
    rcases hside with h1 | h1 <;> rw [h1] at this
    · exact absurd this.1 (lt_irrefl _)
    · exact absurd this.2 (lt_irrefl _)
  · have := D.joint_mem e he e' he' (hp.trans hp'.symm)
    rw [hp] at this
    rcases hside with h1 | h1 <;> rw [h1] at this
    · exact absurd this.1 (lt_irrefl _)
    · exact absurd this.2 (lt_irrefl _)
  · exact D.tgt_inj e he e' he' (hp.trans hp'.symm) (hb _)

/-- An edge of a diagram that joins a point to a point on its right is the standard edge with
its label between the two points. -/
theorem eq_mkEdge_of_joins (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) {p q : ℝ × ℝ}
    (hj : e.Joins p q) (hpq : p.1 < q.1) : e = mkEdge e.label p q := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hev : Even e.num := D.even_num_of_src_lt_tgt he (by rw [h1, h2]; exact hpq)
    rw [mkEdge_of_even e.label p q hev, ← h1, ← h2]
    rfl
  · have hodd : Odd e.num := D.odd_num_of_tgt_lt_src he (by rw [h1, h2]; exact hpq)
    rw [mkEdge_of_not_even e.label p q (Int.not_even_iff_odd.2 hodd), ← h1, ← h2]
    rfl

end Diagram

/-- The segment of an edge that joins two points is the segment between them. -/
theorem Edge.Joins.segment_eq {α : Type u} {e : Edge α} {p q : ℝ × ℝ} (h : e.Joins p q) :
    segment ℝ e.src e.tgt = segment ℝ p q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, segment_symm]

/-- An edge joins a point of one vertical line to at most one point of another. -/
theorem Edge.Joins.unique {α : Type u} {e : Edge α} {l r y z y' z' : ℝ} (hlr : l ≠ r)
    (h : e.Joins (l, y) (r, z)) (h' : e.Joins (l, y') (r, z')) : y = y' ∧ z = z' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨(Prod.mk.inj (h1.symm.trans h3)).2, (Prod.mk.inj (h2.symm.trans h4)).2⟩
  · exact absurd (Prod.mk.inj (h1.symm.trans h3)).1 hlr
  · exact absurd (Prod.mk.inj (h1.symm.trans h3)).1 (Ne.symm hlr)
  · exact ⟨(Prod.mk.inj (h2.symm.trans h4)).2, (Prod.mk.inj (h1.symm.trans h3)).2⟩

namespace Diagram

variable {S : Signature.{u}}

/-- The wires of a diagram without interior vertices do not cross: an edge that starts lower on
the left side ends lower on the right side. -/
theorem lt_of_joins_of_lt (D : Diagram S) (h : D.vertices = ∅) {e e' : Edge S.Obj}
    (he : e ∈ D.edges) (he' : e' ∈ D.edges) {y z y' z' : ℝ}
    (hj : e.Joins (D.left, y) (D.right, z)) (hj' : e'.Joins (D.left, y') (D.right, z'))
    (hy : y' < y) : z' < z := by
  by_contra hz
  rw [not_lt] at hz
  have hlr := D.left_lt_right
  have hne : e ≠ e' := by
    rintro rfl
    exact absurd (hj.unique hlr.ne hj').1 hy.ne'
  have hd : 0 < (y - y') + (z' - z) := by linarith
  set t : ℝ := (y - y') / ((y - y') + (z' - z)) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
  have hteq : t * ((y - y') + (z' - z)) = y - y' := by rw [ht]; field_simp
  have hp : ((D.left + t * (D.right - D.left), y + t * (z - y)) : ℝ × ℝ) ∈
      segment ℝ e.src e.tgt := by
    rw [hj.segment_eq, mem_segment_iff_exists]
    exact ⟨t, ht0, ht1, rfl, rfl⟩
  have hp' : ((D.left + t * (D.right - D.left), y + t * (z - y)) : ℝ × ℝ) ∈
      segment ℝ e'.src e'.tgt := by
    rw [hj'.segment_eq, mem_segment_iff_exists]
    refine ⟨t, ht0, ht1, rfl, ?_⟩
    show y + t * (z - y) = y' + t * (z' - y')
    linarith
  have := D.planar e he e' he' hne _ hp hp'
  exact hne (D.eq_of_endsAt_of_vertices_eq_empty h he he' this.1 this.2)

/-- A diagram without interior vertices shows the same picture as a strip. -/
theorem exists_strip_of_vertices_eq_empty (D : Diagram S) (h : D.vertices = ∅) :
    ∃ a b : ℕ → ℝ, StripOK D.left D.right D.dom.length a b ∧
      D.SamePicture (strip D.left D.right D.dom a b) := by
  have hlr := D.left_lt_right
  obtain ⟨a, hins, ha⟩ := exists_eq_hts D.ins D.ins_sorted
  change D.ins = hts D.dom a at hins
  have hlen : D.dom.length = D.ins.length := List.length_map _
  -- the edge at the `i`-th input ends on the right side at the height `b i`
  have key : ∀ i, ∃ z : ℝ, ∀ hi : i < D.dom.length,
      ∃ e ∈ D.edges, e.Joins (D.left, a i) (D.right, z) ∧ e.label = D.dom[i] := by
    intro i
    by_cases hi : i < D.dom.length
    · have hmem : (a i, D.dom[i]) ∈ D.ins := by
        rw [hins, mem_hts]
        exact ⟨i, hi, rfl⟩
      obtain ⟨e, he, hends, hl⟩ := D.ins_edge _ hmem
      obtain ⟨z, hz⟩ := D.exists_joins_of_endsAt_left h he hends
      exact ⟨z, fun _ => ⟨e, he, hz, hl⟩⟩
    · exact ⟨0, fun hi' => absurd hi' hi⟩
  choose b hb using key
  have hb_lt : ∀ i j, i < j → j < D.dom.length → b j < b i := by
    intro i j hij hj
    obtain ⟨e, he, hej, -⟩ := hb i (hij.trans hj)
    obtain ⟨e', he', hej', -⟩ := hb j hj
    exact D.lt_of_joins_of_lt h he he' hej hej' (ha i j hij (hlen ▸ hj))
  have hOK : StripOK D.left D.right D.dom.length a b :=
    ⟨hlr, fun i j hij hj => ha i j hij (hlen ▸ hj), hb_lt⟩
  -- the edges of the diagram are the wires of the strip
  have hedges : ∀ e, e ∈ D.edges ↔
      ∃ i, ∃ hi : i < D.dom.length, e = mkEdge D.dom[i] (D.left, a i) (D.right, b i) := by
    intro e
    constructor
    · intro he
      obtain ⟨y, z, hyz⟩ := D.exists_joins_of_vertices_eq_empty h he
      have hy : (y, e.label) ∈ D.ins := (D.edge_ins e he _ hyz.endsAt rfl).1
      rw [hins, mem_hts] at hy
      obtain ⟨i, hi, hyi⟩ := hy
      obtain ⟨e', he', hej', -⟩ := hb i hi
      obtain rfl : y = a i := (Prod.mk.inj hyi).1
      have hlab : e.label = D.dom[i] := (Prod.mk.inj hyi).2
      obtain rfl : e = e' :=
        D.eq_of_endsAt_of_vertices_eq_empty h he he' hyz.endsAt hej'.endsAt
      refine ⟨i, hi, ?_⟩
      rw [← hlab]
      exact D.eq_mkEdge_of_joins he hej' hlr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨e', he', hej', hl'⟩ := hb i hi
      rw [← hl', ← D.eq_mkEdge_of_joins he' hej' hlr]
      exact he'
  -- the outputs of the diagram are the right ends of the wires
  have houts : D.outs = hts D.dom b := by
    have : Std.Antisymm (fun x y : ℝ × S.Obj × ℤ => y.1 < x.1) :=
      ⟨fun _ _ h1 h2 => absurd h1 (lt_asymm h2)⟩
    have : Std.Irrefl (fun x y : ℝ × S.Obj × ℤ => y.1 < x.1) := ⟨fun _ => lt_irrefl _⟩
    refine List.Pairwise.eq_of_mem_iff D.outs_sorted (hts_pairwise hb_lt) fun x => ?_
    rw [mem_hts]
    constructor
    · intro hx
      obtain ⟨e, he, hends, hl⟩ := D.outs_edge x hx
      obtain ⟨i, hi, rfl⟩ := (hedges e).1 he
      rw [mkEdge_endsAt_iff] at hends
      rw [mkEdge_label] at hl
      rcases hends with h1 | h1
      · exact absurd (Prod.mk.inj h1).1 hlr.ne
      · exact ⟨i, hi, Prod.ext (Prod.mk.inj h1).2.symm hl.symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨e, he, hej, hl⟩ := hb i hi
      have hends : e.EndsAt (D.right, b i) := hej.elim (fun h => Or.inr h.2) fun h => Or.inl h.1
      have := (D.edge_outs e he _ hends rfl).1
      rwa [hl] at this
  refine ⟨a, b, hOK, SamePicture.of_mem_iff (strip_left hlr).symm (strip_right hlr).symm ?_ ?_
    (fun x => ?_) fun e => ?_⟩
  · rw [strip_ins hOK, hins]
  · rw [strip_outs hOK, houts]
  · rw [strip_boxes, D.boxes_eq_nil_of_vertices_eq_empty h]
  · rw [strip_edges hOK, mem_wires]
    exact hedges e

end Diagram

end Autonomous
