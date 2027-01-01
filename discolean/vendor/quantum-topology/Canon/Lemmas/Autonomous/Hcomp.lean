/-
Horizontal composition of diagrams of the graphical language of autonomous categories.
-/
import Canon.Autonomous.DiagramCategory
import Canon.Lemmas.Autonomous.Segment

/-!
# Horizontal composition of diagrams

Two diagrams such that the right side of the first is the left side of the second, with the
outputs of the first at the heights of the inputs of the second and with the same labels, can be
drawn side by side: `Autonomous.Diagram.hcomp` is the diagram that consists of the edges and the
boxes of both.  Every wire of the first diagram that reaches the common side is continued by a
wire of the second, in the same direction.

The file also contains the facts on one diagram that the construction uses: the edges stay
between the two sides and touch them only in end points, the parity of the winding number of an
edge that is not vertical is read off its direction, and an input or an output determines the
edge that ends there and whether it is the source or the target of that edge.
-/

namespace Autonomous

universe u

/-- A fan of edges at a point is still a fan after adding edges that do not end at the point. -/
theorem IsFan.mono {α : Type u} {edges edges' : List (Edge α)} {p : ℝ × ℝ} {s : ℝ}
    {ws : List (α × ℤ)} (h : IsFan edges p s ws) (hsub : ∀ e ∈ edges, e ∈ edges')
    (hnew : ∀ e ∈ edges', e ∉ edges → ¬e.EndsAt p) : IsFan edges' p s ws := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l, h1, h2, fun x hx => ⟨(h3 x hx).1, ?_⟩, fun e he q hq hs => ?_⟩
  · obtain ⟨e, he, hj, hl⟩ := (h3 x hx).2
    exact ⟨e, hsub e he, hj, hl⟩
  · by_cases hmem : e ∈ edges
    · exact h4 e hmem q hq hs
    · exact absurd (hq.elim (fun h => Or.inl h.1) fun h => Or.inr h.2) (hnew e he hmem)

/-- In a list of labelled heights that is strictly decreasing, two entries with the same height
are equal. -/
theorem eq_of_mem_of_pairwise_lt {β : Type*} {l : List (ℝ × β)}
    (hl : l.Pairwise fun a b => b.1 < a.1) {a b : ℝ × β} (ha : a ∈ l) (hb : b ∈ l)
    (h : a.1 = b.1) : a = b := by
  by_contra hne
  have : Std.Symm fun a b : ℝ × β => a.1 ≠ b.1 := ⟨fun _ _ h => h.symm⟩
  exact (hl.imp fun h => ne_of_gt h).forall ha hb hne h

namespace Diagram

variable {S : Signature.{u}}

/-- Two diagrams with the same data are equal. -/
theorem ext_data {D E : Diagram S} (h₁ : D.left = E.left) (h₂ : D.right = E.right)
    (h₃ : D.bottom = E.bottom) (h₄ : D.top = E.top) (h₅ : D.edges = E.edges)
    (h₆ : D.boxes = E.boxes) (h₇ : D.ins = E.ins) (h₈ : D.outs = E.outs) : D = E := by
  cases D; cases E; simp_all

/-- No point of an edge lies to the left of the left side. -/
theorem left_le_of_mem_segment (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ e.src e.tgt) : D.left ≤ p.1 := by
  have h1 := (D.edge_mem e he e.src (Or.inl rfl)).1
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).1
  have h := affine_nonpos_of_mem_segment hp (-1) 0 D.left (by linarith) (by linarith)
  linarith

/-- No point of an edge lies to the right of the right side. -/
theorem le_right_of_mem_segment (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ e.src e.tgt) : p.1 ≤ D.right := by
  have h1 := (D.edge_mem e he e.src (Or.inl rfl)).2.1
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
  have h := affine_nonpos_of_mem_segment hp 1 0 (-D.right) (by linarith) (by linarith)
  linarith

/-- A point of an edge that lies on the right side is an end point of the edge. -/
theorem endsAt_of_mem_segment_of_eq_right (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) (h : p.1 = D.right) : e.EndsAt p := by
  obtain ⟨t, h0, h1, hx, hy⟩ := mem_segment_iff_exists.1 hp
  have hs := (D.edge_mem e he e.src (Or.inl rfl)).2.1
  have ht := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · left
    ext
    · rw [hx]; ring
    · rw [hy]; ring
  · rcases eq_or_lt_of_le h1 with rfl | h1'
    · right
      ext
      · rw [hx]; ring
      · rw [hy]; ring
    · exfalso
      have hs' : e.src.1 = D.right := by nlinarith
      have ht' : e.tgt.1 = D.right := by nlinarith
      exact (D.edge_outs e he e.src (Or.inl rfl) hs').2 (hs'.trans ht'.symm)

/-- A point of an edge that lies on the left side is an end point of the edge. -/
theorem endsAt_of_mem_segment_of_eq_left (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) (h : p.1 = D.left) : e.EndsAt p := by
  obtain ⟨t, h0, h1, hx, hy⟩ := mem_segment_iff_exists.1 hp
  have hs := (D.edge_mem e he e.src (Or.inl rfl)).1
  have ht := (D.edge_mem e he e.tgt (Or.inr rfl)).1
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · left
    ext
    · rw [hx]; ring
    · rw [hy]; ring
  · rcases eq_or_lt_of_le h1 with rfl | h1'
    · right
      ext
      · rw [hx]; ring
      · rw [hy]; ring
    · exfalso
      have hs' : e.src.1 = D.left := by nlinarith
      have ht' : e.tgt.1 = D.left := by nlinarith
      exact (D.edge_ins e he e.src (Or.inl rfl) hs').2 (hs'.trans ht'.symm)

/-- An edge whose target lies to the right of its source has an even winding number. -/
theorem even_num_of_src_lt_tgt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.src.1 < e.tgt.1) : Even e.num := by
  rcases D.edge_runs e he with ⟨h1, -⟩ | ⟨-, h2 | ⟨h2, -⟩⟩
  · exact h1
  · simp only [Prod.fst_neg, Prod.fst_sub] at h2
    linarith
  · simp only [Prod.fst_neg, Prod.fst_sub] at h2
    linarith

/-- An edge whose target lies to the left of its source has an odd winding number. -/
theorem odd_num_of_tgt_lt_src (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.tgt.1 < e.src.1) : Odd e.num := by
  rcases D.edge_runs e he with ⟨-, h2 | ⟨h2, -⟩⟩ | ⟨h1, -⟩
  · simp only [Prod.fst_sub] at h2
    linarith
  · simp only [Prod.fst_sub] at h2
    linarith
  · exact h1

/-- The target of an edge that is not vertical and has an even winding number lies to the right
of its source. -/
theorem src_lt_tgt_of_even (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (hne : e.src.1 ≠ e.tgt.1) (h : Even e.num) : e.src.1 < e.tgt.1 := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h1
  · exact absurd h (Int.not_even_iff_odd.2 (D.odd_num_of_tgt_lt_src he h1))

/-- The target of an edge that is not vertical and has an odd winding number lies to the left
of its source. -/
theorem tgt_lt_src_of_odd (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (hne : e.src.1 ≠ e.tgt.1) (h : Odd e.num) : e.tgt.1 < e.src.1 := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact absurd (D.even_num_of_src_lt_tgt he h1) (Int.not_even_iff_odd.2 h)
  · exact h1

/-- An edge whose target lies on the right side ends at an output, and its winding number is
even. -/
theorem mem_outs_of_tgt_eq_right (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.tgt.1 = D.right) : (e.tgt.2, e.label) ∈ D.outs ∧ Even e.num := by
  have h1 := D.edge_outs e he e.tgt (Or.inr rfl) h
  have h2 := (D.edge_mem e he e.src (Or.inl rfl)).2.1
  exact ⟨h1.1, D.even_num_of_src_lt_tgt he (lt_of_le_of_ne (h2.trans h.ge) h1.2)⟩

/-- An edge whose source lies on the right side starts at an output, and its winding number is
odd. -/
theorem mem_outs_of_src_eq_right (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.src.1 = D.right) : (e.src.2, e.label) ∈ D.outs ∧ Odd e.num := by
  have h1 := D.edge_outs e he e.src (Or.inl rfl) h
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
  exact ⟨h1.1, D.odd_num_of_tgt_lt_src he (lt_of_le_of_ne (h2.trans h.ge) (Ne.symm h1.2))⟩

/-- An edge whose target lies on the left side ends at an input, and its winding number is
odd. -/
theorem mem_ins_of_tgt_eq_left (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.tgt.1 = D.left) : (e.tgt.2, e.label) ∈ D.ins ∧ Odd e.num := by
  have h1 := D.edge_ins e he e.tgt (Or.inr rfl) h
  have h2 := (D.edge_mem e he e.src (Or.inl rfl)).1
  exact ⟨h1.1, D.odd_num_of_tgt_lt_src he (lt_of_le_of_ne (h.le.trans h2) (Ne.symm h1.2))⟩

/-- An edge whose source lies on the left side starts at an input, and its winding number is
even. -/
theorem mem_ins_of_src_eq_left (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.src.1 = D.left) : (e.src.2, e.label) ∈ D.ins ∧ Even e.num := by
  have h1 := D.edge_ins e he e.src (Or.inl rfl) h
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).1
  exact ⟨h1.1, D.even_num_of_src_lt_tgt he (lt_of_le_of_ne (h.le.trans h2) h1.2)⟩

/-- An input with an even winding number is the source of an edge with its label. -/
theorem exists_src_eq_of_mem_ins (D : Diagram S) {x : ℝ × S.Obj × ℤ} (hx : x ∈ D.ins)
    (h : Even x.2.2) : ∃ e ∈ D.edges, e.src = (D.left, x.1) ∧ e.label = x.2 := by
  obtain ⟨e, he, hends, hl⟩ := D.ins_edge x hx
  have hne := (D.edge_ins e he _ hends rfl).2
  have hnum : e.num = x.2.2 := congrArg Prod.snd hl
  have hlt := D.src_lt_tgt_of_even he hne (hnum ▸ h)
  rcases hends with h1 | h1
  · exact ⟨e, he, h1, hl⟩
  · exfalso
    have h2 := (D.edge_mem e he e.src (Or.inl rfl)).1
    have h3 : e.tgt.1 = D.left := congrArg Prod.fst h1
    linarith

/-- An input with an odd winding number is the target of an edge with its label. -/
theorem exists_tgt_eq_of_mem_ins (D : Diagram S) {x : ℝ × S.Obj × ℤ} (hx : x ∈ D.ins)
    (h : Odd x.2.2) : ∃ e ∈ D.edges, e.tgt = (D.left, x.1) ∧ e.label = x.2 := by
  obtain ⟨e, he, hends, hl⟩ := D.ins_edge x hx
  have hne := (D.edge_ins e he _ hends rfl).2
  have hnum : e.num = x.2.2 := congrArg Prod.snd hl
  have hlt := D.tgt_lt_src_of_odd he hne (hnum ▸ h)
  rcases hends with h1 | h1
  · exfalso
    have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).1
    have h3 : e.src.1 = D.left := congrArg Prod.fst h1
    linarith
  · exact ⟨e, he, h1, hl⟩

/-- An output with an even winding number is the target of an edge with its label. -/
theorem exists_tgt_eq_of_mem_outs (D : Diagram S) {x : ℝ × S.Obj × ℤ} (hx : x ∈ D.outs)
    (h : Even x.2.2) : ∃ e ∈ D.edges, e.tgt = (D.right, x.1) ∧ e.label = x.2 := by
  obtain ⟨e, he, hends, hl⟩ := D.outs_edge x hx
  have hne := (D.edge_outs e he _ hends rfl).2
  have hnum : e.num = x.2.2 := congrArg Prod.snd hl
  have hlt := D.src_lt_tgt_of_even he hne (hnum ▸ h)
  rcases hends with h1 | h1
  · exfalso
    have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
    have h3 : e.src.1 = D.right := congrArg Prod.fst h1
    linarith
  · exact ⟨e, he, h1, hl⟩

/-- An output with an odd winding number is the source of an edge with its label. -/
theorem exists_src_eq_of_mem_outs (D : Diagram S) {x : ℝ × S.Obj × ℤ} (hx : x ∈ D.outs)
    (h : Odd x.2.2) : ∃ e ∈ D.edges, e.src = (D.right, x.1) ∧ e.label = x.2 := by
  obtain ⟨e, he, hends, hl⟩ := D.outs_edge x hx
  have hne := (D.edge_outs e he _ hends rfl).2
  have hnum : e.num = x.2.2 := congrArg Prod.snd hl
  have hlt := D.tgt_lt_src_of_odd he hne (hnum ▸ h)
  rcases hends with h1 | h1
  · exact ⟨e, he, h1, hl⟩
  · exfalso
    have h2 := (D.edge_mem e he e.src (Or.inl rfl)).2.1
    have h3 : e.tgt.1 = D.right := congrArg Prod.fst h1
    linarith

/-- The diagram `D` followed by the diagram `E`: when the right side of `D` is the left side of
`E` and the outputs of `D` are the inputs of `E`, the edges and the boxes of both form a diagram
between the left side of `D` and the right side of `E`, with the inputs of `D` and the outputs
of `E`. -/
def hcomp (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) : Diagram S where
  left := D.left
  right := E.right
  bottom := min D.bottom E.bottom
  top := max D.top E.top
  edges := D.edges ++ E.edges
  boxes := D.boxes ++ E.boxes
  ins := D.ins
  outs := E.outs
  left_lt_right := by
    have hD := D.left_lt_right
    have hE := E.left_lt_right
    linarith
  bottom_lt_top :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le D.bottom_lt_top (le_max_left _ _))
  edges_nodup := by
    refine List.nodup_append.2 ⟨D.edges_nodup, E.edges_nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (D.edge_mem a ha a.src (Or.inl rfl)).2.1
    have h2 := (E.edge_mem a hb a.src (Or.inl rfl)).1
    have h3 := (D.edge_mem a ha a.tgt (Or.inr rfl)).2.1
    have h4 := (E.edge_mem a hb a.tgt (Or.inr rfl)).1
    have hs : a.src.1 = D.right := le_antisymm h1 (h₁.le.trans h2)
    have ht : a.tgt.1 = D.right := le_antisymm h3 (h₁.le.trans h4)
    exact (D.edge_outs a ha a.src (Or.inl rfl) hs).2 (hs.trans ht.symm)
  boxes_nodup := by
    rw [List.map_append]
    refine List.nodup_append.2 ⟨D.boxes_nodup, E.boxes_nodup, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hb
    have h1 := (D.box_mem x hx).2.1
    have h2 := (E.box_mem y hy).1
    rw [hxy, ← hab] at h2
    linarith
  edge_ne := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact D.edge_ne e he
    · exact E.edge_ne e he
  edge_runs := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact D.edge_runs e he
    · exact E.edge_runs e he
  edge_mem := by
    intro e he p hp
    have hD := D.left_lt_right
    have hE := E.left_lt_right
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a1, a2, a3, a4⟩ := D.edge_mem e he p hp
      exact ⟨a1, by linarith, lt_of_le_of_lt (min_le_left _ _) a3,
        lt_of_lt_of_le a4 (le_max_left _ _)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := E.edge_mem e he p hp
      exact ⟨by linarith, a2, lt_of_le_of_lt (min_le_right _ _) a3,
        lt_of_lt_of_le a4 (le_max_right _ _)⟩
  box_mem := by
    intro b hb
    have hD := D.left_lt_right
    have hE := E.left_lt_right
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨a1, a2, a3, a4⟩ := D.box_mem b hb
      exact ⟨a1, by linarith, lt_of_le_of_lt (min_le_left _ _) a3,
        lt_of_lt_of_le a4 (le_max_left _ _)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := E.box_mem b hb
      exact ⟨by linarith, a2, lt_of_le_of_lt (min_le_right _ _) a3,
        lt_of_lt_of_le a4 (le_max_right _ _)⟩
  planar := by
    intro e he e' he' hne p hp hp'
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.planar e he e' he' hne p hp hp'
    · have h3 : p.1 = D.right := le_antisymm (D.le_right_of_mem_segment he hp)
        (h₁.le.trans (E.left_le_of_mem_segment he' hp'))
      exact ⟨D.endsAt_of_mem_segment_of_eq_right he hp h3,
        E.endsAt_of_mem_segment_of_eq_left he' hp' (h3.trans h₁)⟩
    · have h3 : p.1 = D.right := le_antisymm (D.le_right_of_mem_segment he' hp')
        (h₁.le.trans (E.left_le_of_mem_segment he hp))
      exact ⟨E.endsAt_of_mem_segment_of_eq_left he hp (h3.trans h₁),
        D.endsAt_of_mem_segment_of_eq_right he' hp' h3⟩
    · exact E.planar e he e' he' hne p hp hp'
  box_planar := by
    intro b hb e he hbe
    rcases List.mem_append.1 hb with hb | hb <;> rcases List.mem_append.1 he with he | he
    · exact D.box_planar b hb e he hbe
    · have h1 := (D.box_mem b hb).2.1
      have h2 := E.left_le_of_mem_segment he hbe
      linarith
    · have h1 := (E.box_mem b hb).1
      have h2 := D.le_right_of_mem_segment he hbe
      linarith
    · exact E.box_planar b hb e he hbe
  joint_tgt := by
    intro e he hl hr hb
    have hbD : e.tgt ∉ D.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_left _ h)
    have hbE : e.tgt ∉ E.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_right _ h)
    rcases List.mem_append.1 he with he | he
    · rcases lt_or_eq_of_le (D.edge_mem e he e.tgt (Or.inr rfl)).2.1 with h | h
      · obtain ⟨e', he', h1, h2, h3⟩ := D.joint_tgt e he hl h hbD
        exact ⟨e', List.mem_append_left _ he', h1, h2, h3⟩
      · obtain ⟨hm, hev⟩ := D.mem_outs_of_tgt_eq_right he h
        rw [h₂] at hm
        obtain ⟨e', he', h1, h2⟩ := E.exists_src_eq_of_mem_ins hm hev
        refine ⟨e', List.mem_append_right _ he', ?_, congrArg Prod.fst h2,
          Or.inl (congrArg Prod.snd h2)⟩
        rw [h1]
        exact Prod.ext (h.trans h₁).symm rfl
    · rcases lt_or_eq_of_le (E.edge_mem e he e.tgt (Or.inr rfl)).1 with h | h
      · obtain ⟨e', he', h1, h2, h3⟩ := E.joint_tgt e he h hr hbE
        exact ⟨e', List.mem_append_right _ he', h1, h2, h3⟩
      · obtain ⟨hm, hodd⟩ := E.mem_ins_of_tgt_eq_left he h.symm
        rw [← h₂] at hm
        obtain ⟨e', he', h1, h2⟩ := D.exists_src_eq_of_mem_outs hm hodd
        refine ⟨e', List.mem_append_left _ he', ?_, congrArg Prod.fst h2,
          Or.inl (congrArg Prod.snd h2)⟩
        rw [h1]
        exact Prod.ext (h₁.trans h) rfl
  joint_src := by
    intro e he hl hr hb
    have hbD : e.src ∉ D.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_left _ h)
    have hbE : e.src ∉ E.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_right _ h)
    rcases List.mem_append.1 he with he | he
    · rcases lt_or_eq_of_le (D.edge_mem e he e.src (Or.inl rfl)).2.1 with h | h
      · obtain ⟨e', he', h1⟩ := D.joint_src e he hl h hbD
        exact ⟨e', List.mem_append_left _ he', h1⟩
      · obtain ⟨hm, hodd⟩ := D.mem_outs_of_src_eq_right he h
        rw [h₂] at hm
        obtain ⟨e', he', h1, -⟩ := E.exists_tgt_eq_of_mem_ins hm hodd
        refine ⟨e', List.mem_append_right _ he', ?_⟩
        rw [h1]
        exact Prod.ext (h.trans h₁).symm rfl
    · rcases lt_or_eq_of_le (E.edge_mem e he e.src (Or.inl rfl)).1 with h | h
      · obtain ⟨e', he', h1⟩ := E.joint_src e he h hr hbE
        exact ⟨e', List.mem_append_right _ he', h1⟩
      · obtain ⟨hm, hev⟩ := E.mem_ins_of_src_eq_left he h.symm
        rw [← h₂] at hm
        obtain ⟨e', he', h1, -⟩ := D.exists_tgt_eq_of_mem_outs hm hev
        refine ⟨e', List.mem_append_left _ he', ?_⟩
        rw [h1]
        exact Prod.ext (h₁.trans h) rfl
  tgt_inj := by
    intro e he e' he' h hb
    have hbD : e.tgt ∉ D.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_left _ h)
    have hbE : e.tgt ∉ E.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_right _ h)
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.tgt_inj e he e' he' h hbD
    · exfalso
      have h1 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
      have h2 := (E.edge_mem e' he' e'.tgt (Or.inr rfl)).1
      have h3 : e.tgt.1 = D.right := le_antisymm h1 (by rw [h]; exact h₁.le.trans h2)
      have h4 : e'.tgt.1 = E.left := by rw [← h, h3, h₁]
      obtain ⟨hm, hev⟩ := D.mem_outs_of_tgt_eq_right he h3
      obtain ⟨hm', hodd⟩ := E.mem_ins_of_tgt_eq_left he' h4
      rw [← h₂] at hm'
      have h5 := eq_of_mem_of_pairwise_lt D.outs_sorted hm hm' (congrArg Prod.snd h)
      have h6 : e.num = e'.num := congrArg (fun x => x.2.2) h5
      exact Int.not_even_iff_odd.2 hodd (h6 ▸ hev)
    · exfalso
      have h1 := (E.edge_mem e he e.tgt (Or.inr rfl)).1
      have h2 := (D.edge_mem e' he' e'.tgt (Or.inr rfl)).2.1
      have h3 : e'.tgt.1 = D.right := le_antisymm h2 (by rw [← h]; exact h₁.le.trans h1)
      have h4 : e.tgt.1 = E.left := by rw [h, h3, h₁]
      obtain ⟨hm, hev⟩ := D.mem_outs_of_tgt_eq_right he' h3
      obtain ⟨hm', hodd⟩ := E.mem_ins_of_tgt_eq_left he h4
      rw [← h₂] at hm'
      have h5 := eq_of_mem_of_pairwise_lt D.outs_sorted hm hm' (congrArg Prod.snd h.symm)
      have h6 : e'.num = e.num := congrArg (fun x => x.2.2) h5
      exact Int.not_even_iff_odd.2 hodd (h6 ▸ hev)
    · exact E.tgt_inj e he e' he' h hbE
  src_inj := by
    intro e he e' he' h hb
    have hbD : e.src ∉ D.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_left _ h)
    have hbE : e.src ∉ E.boxes.map Prod.fst := fun h =>
      hb (by rw [List.map_append]; exact List.mem_append_right _ h)
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.src_inj e he e' he' h hbD
    · exfalso
      have h1 := (D.edge_mem e he e.src (Or.inl rfl)).2.1
      have h2 := (E.edge_mem e' he' e'.src (Or.inl rfl)).1
      have h3 : e.src.1 = D.right := le_antisymm h1 (by rw [h]; exact h₁.le.trans h2)
      have h4 : e'.src.1 = E.left := by rw [← h, h3, h₁]
      obtain ⟨hm, hodd⟩ := D.mem_outs_of_src_eq_right he h3
      obtain ⟨hm', hev⟩ := E.mem_ins_of_src_eq_left he' h4
      rw [← h₂] at hm'
      have h5 := eq_of_mem_of_pairwise_lt D.outs_sorted hm hm' (congrArg Prod.snd h)
      have h6 : e.num = e'.num := congrArg (fun x => x.2.2) h5
      exact Int.not_even_iff_odd.2 hodd (h6 ▸ hev)
    · exfalso
      have h1 := (E.edge_mem e he e.src (Or.inl rfl)).1
      have h2 := (D.edge_mem e' he' e'.src (Or.inl rfl)).2.1
      have h3 : e'.src.1 = D.right := le_antisymm h2 (by rw [← h]; exact h₁.le.trans h1)
      have h4 : e.src.1 = E.left := by rw [h, h3, h₁]
      obtain ⟨hm, hodd⟩ := D.mem_outs_of_src_eq_right he' h3
      obtain ⟨hm', hev⟩ := E.mem_ins_of_src_eq_left he h4
      rw [← h₂] at hm'
      have h5 := eq_of_mem_of_pairwise_lt D.outs_sorted hm hm' (congrArg Prod.snd h.symm)
      have h6 : e'.num = e.num := congrArg (fun x => x.2.2) h5
      exact Int.not_even_iff_odd.2 hodd (h6 ▸ hev)
    · exact E.src_inj e he e' he' h hbE
  joint_mem := by
    intro e he e' he' h
    have hD := D.left_lt_right
    have hE := E.left_lt_right
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · have h1 := D.joint_mem e he e' he' h
      exact ⟨h1.1, by linarith [h1.2]⟩
    · have h1 := D.edge_mem e he e.tgt (Or.inr rfl)
      have h2 := E.edge_mem e' he' e'.src (Or.inl rfl)
      rw [← h] at h2
      exact ⟨by linarith [h2.1], by linarith [h1.2.1]⟩
    · have h1 := E.edge_mem e he e.tgt (Or.inr rfl)
      have h2 := D.edge_mem e' he' e'.src (Or.inl rfl)
      rw [← h] at h2
      exact ⟨by linarith [h1.1], by linarith [h2.2.1]⟩
    · have h1 := E.joint_mem e he e' he' h
      exact ⟨by linarith [h1.1], h1.2⟩
  ins_sorted := D.ins_sorted
  outs_sorted := E.outs_sorted
  ins_edge := by
    intro x hx
    obtain ⟨e, he, h⟩ := D.ins_edge x hx
    exact ⟨e, List.mem_append_left _ he, h⟩
  outs_edge := by
    intro x hx
    obtain ⟨e, he, h⟩ := E.outs_edge x hx
    exact ⟨e, List.mem_append_right _ he, h⟩
  edge_ins := by
    intro e he p hp hpl
    rcases List.mem_append.1 he with he | he
    · exact D.edge_ins e he p hp hpl
    · have h1 := (E.edge_mem e he p hp).1
      have hD := D.left_lt_right
      linarith
  edge_outs := by
    intro e he p hp hpr
    rcases List.mem_append.1 he with he | he
    · have h1 := (D.edge_mem e he p hp).2.1
      have hE := E.left_lt_right
      linarith
    · exact E.edge_outs e he p hp hpr
  box_side := by
    intro b hb e he hbe
    rcases List.mem_append.1 hb with hb | hb <;> rcases List.mem_append.1 he with he | he
    · exact D.box_side b hb e he hbe
    · have h1 := (D.box_mem b hb).2.1
      have h2 := (E.edge_mem e he b.1 hbe).1
      linarith
    · have h1 := (E.box_mem b hb).1
      have h2 := (D.edge_mem e he b.1 hbe).2.1
      linarith
    · exact E.box_side b hb e he hbe
  box_dom := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · refine (D.box_dom b hb).mono (fun e he => List.mem_append_left _ he) fun e he hne hbe => ?_
      have h1 := (D.box_mem b hb).2.1
      have h2 := (E.edge_mem e ((List.mem_append.1 he).resolve_left hne) b.1 hbe).1
      linarith
    · refine (E.box_dom b hb).mono (fun e he => List.mem_append_right _ he) fun e he hne hbe => ?_
      have h1 := (E.box_mem b hb).1
      have h2 := (D.edge_mem e ((List.mem_append.1 he).resolve_right hne) b.1 hbe).2.1
      linarith
  box_cod := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · refine (D.box_cod b hb).mono (fun e he => List.mem_append_left _ he) fun e he hne hbe => ?_
      have h1 := (D.box_mem b hb).2.1
      have h2 := (E.edge_mem e ((List.mem_append.1 he).resolve_left hne) b.1 hbe).1
      linarith
    · refine (E.box_cod b hb).mono (fun e he => List.mem_append_right _ he) fun e he hne hbe => ?_
      have h1 := (E.box_mem b hb).1
      have h2 := (D.edge_mem e ((List.mem_append.1 he).resolve_right hne) b.1 hbe).2.1
      linarith

/-- The diagram `hcomp D E` is the diagram `D` followed by the diagram `E`. -/
theorem hcomp_isComp (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    (hcomp D E h₁ h₂).IsComp D E :=
  ⟨h₁, h₂, rfl, rfl, rfl, rfl, fun _ => List.mem_append, fun _ => List.mem_append⟩

end Diagram

end Autonomous
