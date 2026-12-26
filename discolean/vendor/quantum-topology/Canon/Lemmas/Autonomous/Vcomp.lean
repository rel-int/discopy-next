import Canon.Autonomous.DiagramCategory
import Canon.Lemmas.Autonomous.Segment
import Canon.Autonomous.Diagram

section

/-
The vertical composition of two diagrams separated by a line.
-/

/-!
# One diagram drawn above another

Two diagrams of the graphical language of autonomous categories with the same left and right
sides, the first lying strictly above a line and the second strictly below it, form one diagram:
its edges and boxes are those of both, and its inputs and outputs are those of the first followed
by those of the second.  When the line is horizontal this is the diagram of a tensor product.

A slanted line is allowed because the pieces of a standard diagram are moved independently.

## Main definitions and results

* `Autonomous.Diagram.Separated`: a line separates two diagrams.
* `Autonomous.Diagram.vcomp`: the first diagram drawn above the second.
* `Autonomous.Diagram.vcomp_isTensor`: for rectangles one above the other this is a tensor
  product of diagrams.
-/

namespace Autonomous

universe u

namespace Edge

variable {α : Type u}

/-- An end point of an edge lies on its segment. -/
theorem EndsAt.mem_segment {e : Edge α} {p : ℝ × ℝ} (h : e.EndsAt p) :
    p ∈ segment ℝ e.src e.tgt := by
  rcases h with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- An edge that joins `p` to a point ends at `p`. -/
theorem Joins.endsAt {e : Edge α} {p q : ℝ × ℝ} (h : e.Joins p q) : e.EndsAt p := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

end Edge

/-- A fan at a point is still a fan when edges that do not end at the point are added after the
given ones. -/
theorem IsFan.append_right {α : Type u} {edges edges' : List (Edge α)} {p : ℝ × ℝ} {s : ℝ}
    {ws : List (α × ℤ)} (h : IsFan edges p s ws) (h' : ∀ e ∈ edges', ¬ e.EndsAt p) :
    IsFan (edges ++ edges') p s ws := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l, h1, h2, fun x hx => ?_, fun e he q hq hs => ?_⟩
  · obtain ⟨hpos, e, he, hj⟩ := h3 x hx
    exact ⟨hpos, e, List.mem_append_left _ he, hj⟩
  · rcases List.mem_append.1 he with he | he
    · exact h4 e he q hq hs
    · exact absurd hq.endsAt (h' e he)

/-- A fan at a point is still a fan when edges that do not end at the point are added before the
given ones. -/
theorem IsFan.append_left {α : Type u} {edges edges' : List (Edge α)} {p : ℝ × ℝ} {s : ℝ}
    {ws : List (α × ℤ)} (h : IsFan edges p s ws) (h' : ∀ e ∈ edges', ¬ e.EndsAt p) :
    IsFan (edges' ++ edges) p s ws := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l, h1, h2, fun x hx => ?_, fun e he q hq hs => ?_⟩
  · obtain ⟨hpos, e, he, hj⟩ := h3 x hx
    exact ⟨hpos, e, List.mem_append_right _ he, hj⟩
  · rcases List.mem_append.1 he with he | he
    · exact absurd hq.endsAt (h' e he)
    · exact h4 e he q hq hs

namespace Diagram

variable {S : Signature.{u}}

/-- The diagram `D` lies above the line `y = α * x + β` and the diagram `E` below it. -/
def Separated (D E : Diagram S) (α β : ℝ) : Prop :=
  (∀ e ∈ D.edges, ∀ p, e.EndsAt p → α * p.1 + β < p.2) ∧
  (∀ b ∈ D.boxes, α * b.1.1 + β < b.1.2) ∧
  (∀ e ∈ E.edges, ∀ p, e.EndsAt p → p.2 < α * p.1 + β) ∧
  (∀ b ∈ E.boxes, b.1.2 < α * b.1.1 + β)

namespace Separated

variable {D E : Diagram S} {α β : ℝ}

/-- Every point of an edge of the upper diagram lies above the separating line. -/
theorem lt_of_mem_segment (h : Separated D E α β) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) : α * p.1 + β < p.2 := by
  have h1 := h.1 e he e.src (Or.inl rfl)
  have h2 := h.1 e he e.tgt (Or.inr rfl)
  have := affine_pos_of_mem_segment hp (-α) 1 (-β) (by linarith) (by linarith)
  linarith

/-- Every point of an edge of the lower diagram lies below the separating line. -/
theorem lt_of_mem_segment' (h : Separated D E α β) {e : Edge S.Obj} (he : e ∈ E.edges)
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) : p.2 < α * p.1 + β := by
  have h1 := h.2.2.1 e he e.src (Or.inl rfl)
  have h2 := h.2.2.1 e he e.tgt (Or.inr rfl)
  have := affine_pos_of_mem_segment hp α (-1) β (by linarith) (by linarith)
  linarith

/-- An edge of the upper diagram and an edge of the lower diagram have no common point. -/
theorem not_mem_segment (h : Separated D E α β) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ E.edges) {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt)
    (hp' : p ∈ segment ℝ e'.src e'.tgt) : False :=
  absurd (h.lt_of_mem_segment he hp) (not_lt.2 (h.lt_of_mem_segment' he' hp').le)

/-- No edge of the upper diagram passes through a box of the lower diagram. -/
theorem not_mem_segment_box (h : Separated D E α β) {e : Edge S.Obj} (he : e ∈ D.edges)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ E.boxes) (hp : b.1 ∈ segment ℝ e.src e.tgt) : False :=
  absurd (h.lt_of_mem_segment he hp) (not_lt.2 (h.2.2.2 b hb).le)

/-- No edge of the lower diagram passes through a box of the upper diagram. -/
theorem not_mem_segment_box' (h : Separated D E α β) {e : Edge S.Obj} (he : e ∈ E.edges)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) (hp : b.1 ∈ segment ℝ e.src e.tgt) : False :=
  absurd (h.lt_of_mem_segment' he hp) (not_lt.2 (h.2.1 b hb).le)

end Separated

/-- The diagram `D` drawn above the diagram `E`, the two having the same left and right sides and
being separated by a line: the edges and boxes of both, the inputs of `D` followed by those of
`E`, and likewise for the outputs. -/
def vcomp (D E : Diagram S) (h₁ : D.left = E.left) (h₂ : D.right = E.right)
    (h₃ : ∃ α β : ℝ, Separated D E α β) : Diagram S where
  left := D.left
  right := D.right
  bottom := min D.bottom E.bottom
  top := max D.top E.top
  edges := D.edges ++ E.edges
  boxes := D.boxes ++ E.boxes
  ins := D.ins ++ E.ins
  outs := D.outs ++ E.outs
  left_lt_right := D.left_lt_right
  bottom_lt_top :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le D.bottom_lt_top (le_max_left _ _))
  edges_nodup := by
    obtain ⟨α, β, h⟩ := h₃
    refine List.nodup_append.2 ⟨D.edges_nodup, E.edges_nodup, fun e he e' he' hee' => ?_⟩
    subst hee'
    exact h.not_mem_segment he he' (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  boxes_nodup := by
    obtain ⟨α, β, h⟩ := h₃
    rw [List.map_append]
    refine List.nodup_append.2 ⟨D.boxes_nodup, E.boxes_nodup, fun p hp p' hp' hpp' => ?_⟩
    subst hpp'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b', hb', hbb'⟩ := List.mem_map.1 hp'
    have h1 := h.2.1 b hb
    have h2 := h.2.2.2 b' hb'
    rw [hbb'] at h2
    exact absurd h1 (not_lt.2 h2.le)
  edge_ne := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact D.edge_ne e he
    · exact E.edge_ne e he
  edge_runs := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact D.edge_runs e he
    · exact E.edge_runs e he
  edge_mem := fun e he p hp => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨k1, k2, k3, k4⟩ := D.edge_mem e he p hp
      exact ⟨k1, k2, lt_of_le_of_lt (min_le_left _ _) k3, lt_of_lt_of_le k4 (le_max_left _ _)⟩
    · obtain ⟨k1, k2, k3, k4⟩ := E.edge_mem e he p hp
      exact ⟨h₁ ▸ k1, h₂ ▸ k2, lt_of_le_of_lt (min_le_right _ _) k3,
        lt_of_lt_of_le k4 (le_max_right _ _)⟩
  box_mem := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨k1, k2, k3, k4⟩ := D.box_mem b hb
      exact ⟨k1, k2, lt_of_le_of_lt (min_le_left _ _) k3, lt_of_lt_of_le k4 (le_max_left _ _)⟩
    · obtain ⟨k1, k2, k3, k4⟩ := E.box_mem b hb
      exact ⟨h₁ ▸ k1, h₂ ▸ k2, lt_of_le_of_lt (min_le_right _ _) k3,
        lt_of_lt_of_le k4 (le_max_right _ _)⟩
  planar := fun e he e' he' hne p hp hp' => by
    obtain ⟨α, β, h⟩ := h₃
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.planar e he e' he' hne p hp hp'
    · exact (h.not_mem_segment he he' hp hp').elim
    · exact (h.not_mem_segment he' he hp' hp).elim
    · exact E.planar e he e' he' hne p hp hp'
  box_planar := fun b hb e he hp => by
    obtain ⟨α, β, h⟩ := h₃
    rcases List.mem_append.1 hb with hb | hb <;> rcases List.mem_append.1 he with he | he
    · exact D.box_planar b hb e he hp
    · exact (h.not_mem_segment_box' he hb hp).elim
    · exact (h.not_mem_segment_box he hb hp).elim
    · exact E.box_planar b hb e he hp
  joint_tgt := fun e he hl hr hb => by
    rw [List.map_append, List.mem_append, not_or] at hb
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e', he', k⟩ := D.joint_tgt e he hl hr hb.1
      exact ⟨e', List.mem_append_left _ he', k⟩
    · obtain ⟨e', he', k⟩ := E.joint_tgt e he (h₁ ▸ hl) (h₂ ▸ hr) hb.2
      exact ⟨e', List.mem_append_right _ he', k⟩
  joint_src := fun e he hl hr hb => by
    rw [List.map_append, List.mem_append, not_or] at hb
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e', he', k⟩ := D.joint_src e he hl hr hb.1
      exact ⟨e', List.mem_append_left _ he', k⟩
    · obtain ⟨e', he', k⟩ := E.joint_src e he (h₁ ▸ hl) (h₂ ▸ hr) hb.2
      exact ⟨e', List.mem_append_right _ he', k⟩
  tgt_inj := fun e he e' he' hee' hb => by
    obtain ⟨α, β, h⟩ := h₃
    rw [List.map_append, List.mem_append, not_or] at hb
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.tgt_inj e he e' he' hee' hb.1
    · exact (h.not_mem_segment he he' (right_mem_segment ℝ _ _)
        (hee' ▸ right_mem_segment ℝ _ _)).elim
    · exact (h.not_mem_segment he' he (hee' ▸ right_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)).elim
    · exact E.tgt_inj e he e' he' hee' hb.2
  src_inj := fun e he e' he' hee' hb => by
    obtain ⟨α, β, h⟩ := h₃
    rw [List.map_append, List.mem_append, not_or] at hb
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.src_inj e he e' he' hee' hb.1
    · exact (h.not_mem_segment he he' (left_mem_segment ℝ _ _)
        (hee' ▸ left_mem_segment ℝ _ _)).elim
    · exact (h.not_mem_segment he' he (hee' ▸ left_mem_segment ℝ _ _)
        (left_mem_segment ℝ _ _)).elim
    · exact E.src_inj e he e' he' hee' hb.2
  joint_mem := fun e he e' he' hee' => by
    obtain ⟨α, β, h⟩ := h₃
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
    · exact D.joint_mem e he e' he' hee'
    · exact (h.not_mem_segment he he' (right_mem_segment ℝ _ _)
        (hee' ▸ left_mem_segment ℝ _ _)).elim
    · exact (h.not_mem_segment he' he (hee' ▸ left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)).elim
    · exact h₁ ▸ h₂ ▸ E.joint_mem e he e' he' hee'
  ins_sorted := by
    obtain ⟨α, β, h⟩ := h₃
    refine List.pairwise_append.2 ⟨D.ins_sorted, E.ins_sorted, fun a ha b hb => ?_⟩
    obtain ⟨e, he, hea, -⟩ := D.ins_edge a ha
    obtain ⟨e', he', heb, -⟩ := E.ins_edge b hb
    have k1 := h.1 e he _ hea
    have k2 := h.2.2.1 e' he' _ heb
    simp only at k1 k2
    rw [← h₁] at k2
    linarith
  outs_sorted := by
    obtain ⟨α, β, h⟩ := h₃
    refine List.pairwise_append.2 ⟨D.outs_sorted, E.outs_sorted, fun a ha b hb => ?_⟩
    obtain ⟨e, he, hea, -⟩ := D.outs_edge a ha
    obtain ⟨e', he', heb, -⟩ := E.outs_edge b hb
    have k1 := h.1 e he _ hea
    have k2 := h.2.2.1 e' he' _ heb
    simp only at k1 k2
    rw [← h₂] at k2
    linarith
  ins_edge := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨e, he, k⟩ := D.ins_edge x hx
      exact ⟨e, List.mem_append_left _ he, k⟩
    · obtain ⟨e, he, k⟩ := E.ins_edge x hx
      exact ⟨e, List.mem_append_right _ he, h₁ ▸ k⟩
  outs_edge := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨e, he, k⟩ := D.outs_edge x hx
      exact ⟨e, List.mem_append_left _ he, k⟩
    · obtain ⟨e, he, k⟩ := E.outs_edge x hx
      exact ⟨e, List.mem_append_right _ he, h₂ ▸ k⟩
  edge_ins := fun e he p hp hpl => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨k1, k2⟩ := D.edge_ins e he p hp hpl
      exact ⟨List.mem_append_left _ k1, k2⟩
    · obtain ⟨k1, k2⟩ := E.edge_ins e he p hp (hpl.trans h₁)
      exact ⟨List.mem_append_right _ k1, k2⟩
  edge_outs := fun e he p hp hpr => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨k1, k2⟩ := D.edge_outs e he p hp hpr
      exact ⟨List.mem_append_left _ k1, k2⟩
    · obtain ⟨k1, k2⟩ := E.edge_outs e he p hp (hpr.trans h₂)
      exact ⟨List.mem_append_right _ k1, k2⟩
  box_side := fun b hb e he hp => by
    obtain ⟨α, β, h⟩ := h₃
    rcases List.mem_append.1 hb with hb | hb <;> rcases List.mem_append.1 he with he | he
    · exact D.box_side b hb e he hp
    · exact (h.not_mem_segment_box' he hb hp.mem_segment).elim
    · exact (h.not_mem_segment_box he hb hp.mem_segment).elim
    · exact E.box_side b hb e he hp
  box_dom := fun b hb => by
    obtain ⟨α, β, h⟩ := h₃
    rcases List.mem_append.1 hb with hb | hb
    · exact (D.box_dom b hb).append_right fun e he hp =>
        h.not_mem_segment_box' he hb hp.mem_segment
    · exact (E.box_dom b hb).append_left fun e he hp =>
        h.not_mem_segment_box he hb hp.mem_segment
  box_cod := fun b hb => by
    obtain ⟨α, β, h⟩ := h₃
    rcases List.mem_append.1 hb with hb | hb
    · exact (D.box_cod b hb).append_right fun e he hp =>
        h.not_mem_segment_box' he hb hp.mem_segment
    · exact (E.box_cod b hb).append_left fun e he hp =>
        h.not_mem_segment_box he hb hp.mem_segment

/-- Two diagrams whose rectangles lie one above the other are separated by a horizontal line. -/
theorem separated_of_top_le (D E : Diagram S) (h : E.top ≤ D.bottom) : Separated D E 0 E.top := by
  refine ⟨fun e he p hp => ?_, fun b hb => ?_, fun e he p hp => ?_, fun b hb => ?_⟩
  · have := (D.edge_mem e he p hp).2.2.1; linarith
  · have := (D.box_mem b hb).2.2.1; linarith
  · have := (E.edge_mem e he p hp).2.2.2; linarith
  · have := (E.box_mem b hb).2.2.2; linarith

/-- The diagram `D` drawn above the diagram `E`, when the rectangle of `E` lies below that of
`D`, is a tensor product of the two diagrams. -/
theorem vcomp_isTensor (D E : Diagram S) (h₁ : D.left = E.left) (h₂ : D.right = E.right)
    (h : E.top ≤ D.bottom) :
    (vcomp D E h₁ h₂ ⟨0, E.top, separated_of_top_le D E h⟩).IsTensor D E :=
  ⟨h₁, h₂, h, rfl, rfl, rfl, rfl, fun _ => List.mem_append, fun _ => List.mem_append⟩

end Diagram

end Autonomous


end

section

/-
The interior vertices of a diagram; generic and collared diagrams.
-/

/-!
# Interior vertices of a diagram

The interior vertices of a diagram of the graphical language of autonomous categories are its
boxes and the end points of its edges that lie on neither side of the rectangle.  A diagram is
generic when distinct interior vertices have distinct abscissas, so that a vertical line meets at
most one of them, and collared when the edges at the two sides are horizontal.

These notions serve to cut a diagram into slabs with one vertex each.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- The interior vertices of a diagram: the boxes and the end points of edges that lie on
neither side. -/
def vertices (D : Diagram S) : Set (ℝ × ℝ) :=
  {p | D.left < p.1 ∧ p.1 < D.right ∧ ((∃ e ∈ D.edges, e.EndsAt p) ∨ p ∈ D.boxes.map Prod.fst)}

/-- A diagram is generic when distinct interior vertices have distinct abscissas. -/
def IsGeneric (D : Diagram S) : Prop :=
  ∀ p ∈ D.vertices, ∀ q ∈ D.vertices, p.1 = q.1 → p = q

/-- The edges at the two sides are horizontal. -/
def IsCollared (D : Diagram S) : Prop :=
  ∀ e ∈ D.edges, (e.src.1 = D.left ∨ e.tgt.1 = D.left ∨ e.src.1 = D.right ∨ e.tgt.1 = D.right) →
    e.src.2 = e.tgt.2

/-- A box is an interior vertex. -/
theorem box_mem_vertices (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) :
    b.1 ∈ D.vertices :=
  ⟨(D.box_mem b hb).1, (D.box_mem b hb).2.1, Or.inr (List.mem_map_of_mem hb)⟩

/-- The interior vertices lie among the end points of the edges and the boxes, which are finitely
many. -/
theorem vertices_subset (D : Diagram S) :
    D.vertices ⊆
      {p | p ∈ D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst} := by
  rintro p ⟨-, -, ⟨e, he, rfl | rfl⟩ | hp⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  · exact List.mem_append_right _ hp

/-- A diagram has finitely many interior vertices. -/
theorem finite_vertices (D : Diagram S) : D.vertices.Finite :=
  (List.finite_toSet _).subset D.vertices_subset

end Diagram

end Autonomous


end
