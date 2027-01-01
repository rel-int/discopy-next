/-
Slabs: their data, continuity in the parameters, and convexity of the conditions in the heights.
-/
import Canon.Lemmas.Autonomous.Strip

/-!
# Slabs

A slab `tslab x₀ ξ x₁ l k r a b η` satisfying `TSlabOK` has the expected sides, edges, boxes,
inputs and outputs.  It depends continuously on its parameters, and for fixed abscissas the
conditions `TSlabOK` are convex in the heights.  The standard slab satisfies them.
-/

namespace Autonomous

universe u

/-- Finitely many points strictly above a line lie strictly above a parallel line that is a
little higher. -/
theorem exists_pos_forall_add_lt (pts : List (ℝ × ℝ)) (α β : ℝ)
    (h : ∀ p ∈ pts, α * p.1 + β < p.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ pts, α * p.1 + (β + ε) < p.2 := by
  induction pts with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p ps ih =>
    obtain ⟨ε, hε, hps⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    refine ⟨min ε ((p.2 - (α * p.1 + β)) / 2), lt_min hε (by linarith), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · have := min_le_right ε ((q.2 - (α * q.1 + β)) / 2)
      linarith
    · have := hps q hq
      have := min_le_left ε ((p.2 - (α * p.1 + β)) / 2)
      linarith

/-- Finitely many points strictly below a line lie strictly below a parallel line that is a
little lower. -/
theorem exists_pos_forall_lt_sub (pts : List (ℝ × ℝ)) (α β : ℝ)
    (h : ∀ p ∈ pts, p.2 < α * p.1 + β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ pts, p.2 < α * p.1 + (β - ε) := by
  induction pts with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p ps ih =>
    obtain ⟨ε, hε, hps⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    refine ⟨min ε ((α * p.1 + β - p.2) / 2), lt_min hε (by linarith), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · have := min_le_right ε ((α * q.1 + β - q.2) / 2)
      linarith
    · have := hps q hq
      have := min_le_left ε ((α * p.1 + β - p.2) / 2)
      linarith

/-- The line through the points `(x₀, A)` and `(x₁, B)`, with its height at any abscissa. -/
theorem exists_line_through_height {x₀ x₁ : ℝ} (h : x₀ < x₁) (A B : ℝ) :
    ∃ α β : ℝ, α * x₀ + β = A ∧ α * x₁ + β = B ∧
      ∀ ξ, (α * ξ + β) * (x₁ - x₀) = A * (x₁ - ξ) + B * (ξ - x₀) := by
  have hne : x₁ - x₀ ≠ 0 := (sub_pos.2 h).ne'
  refine ⟨(B - A) / (x₁ - x₀), A - (B - A) / (x₁ - x₀) * x₀, by ring, ?_, fun ξ => ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- A convex combination of two strict inequalities is a strict inequality. -/
theorem lerp_lt_lerp {t u v u' v' : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : u < v) (h' : u' < v') :
    (1 - t) * u + t * u' < (1 - t) * v + t * v' := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht
  · simpa using h
  · have h1 : (1 - t) * u ≤ (1 - t) * v := mul_le_mul_of_nonneg_left h.le (by linarith)
    have h2 : t * u' < t * v' := mul_lt_mul_of_pos_left h' ht
    linarith

/-- The label of an edge of a node piece is the label of one of the legs. -/
theorem label_mem_of_mem_nodeEdges {α : Type u} {x₀ x₁ : ℝ} {v : ℝ × ℝ}
    {L R : List ((α × ℤ) × ℝ)} {e : Edge α} (he : e ∈ nodeEdges x₀ x₁ v L R) :
    e.label ∈ L.map Prod.fst ++ R.map Prod.fst := by
  rcases mem_nodeEdges.1 he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · rw [mkEdge_label]
    exact List.mem_append_left _ (List.mem_map_of_mem hc)
  · rw [mkEdge_label]
    exact List.mem_append_right _ (List.mem_map_of_mem hc)

namespace Diagram

variable {S : Signature.{u}}

section Separation

variable {D E : Diagram S} {α β : ℝ}

/-- If the end points of the edges and the boxes of `D` lie strictly above a line and those of
`E` on or below it, a parallel line separates the two diagrams. -/
theorem exists_separated_of_lt_of_le
    (h₁ : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → α * p.1 + β < p.2)
    (h₂ : ∀ b ∈ D.boxes, α * b.1.1 + β < b.1.2)
    (h₃ : ∀ e ∈ E.edges, ∀ p, e.EndsAt p → p.2 ≤ α * p.1 + β)
    (h₄ : ∀ b ∈ E.boxes, b.1.2 ≤ α * b.1.1 + β) : ∃ α' β' : ℝ, Separated D E α' β' := by
  obtain ⟨ε, hε, H⟩ := exists_pos_forall_add_lt
    (D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst) α β (by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
          exact h₁ e he _ (Or.inl rfl)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
          exact h₁ e he _ (Or.inr rfl)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
        exact h₂ b hb)
  refine ⟨α, β + ε, fun e he p hp => ?_, fun b hb => ?_, fun e he p hp => ?_, fun b hb => ?_⟩
  · refine H p (List.mem_append_left _ ?_)
    rcases hp with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map_of_mem he)
    · exact List.mem_append_right _ (List.mem_map_of_mem he)
  · exact H b.1 (List.mem_append_right _ (List.mem_map_of_mem hb))
  · have := h₃ e he p hp
    linarith
  · have := h₄ b hb
    linarith

/-- If the end points of the edges and the boxes of `D` lie on or above a line and those of `E`
strictly below it, a parallel line separates the two diagrams. -/
theorem exists_separated_of_le_of_lt
    (h₁ : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → α * p.1 + β ≤ p.2)
    (h₂ : ∀ b ∈ D.boxes, α * b.1.1 + β ≤ b.1.2)
    (h₃ : ∀ e ∈ E.edges, ∀ p, e.EndsAt p → p.2 < α * p.1 + β)
    (h₄ : ∀ b ∈ E.boxes, b.1.2 < α * b.1.1 + β) : ∃ α' β' : ℝ, Separated D E α' β' := by
  obtain ⟨ε, hε, H⟩ := exists_pos_forall_lt_sub
    (E.edges.map Edge.src ++ E.edges.map Edge.tgt ++ E.boxes.map Prod.fst) α β (by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
          exact h₃ e he _ (Or.inl rfl)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
          exact h₃ e he _ (Or.inr rfl)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
        exact h₄ b hb)
  refine ⟨α, β - ε, fun e he p hp => ?_, fun b hb => ?_, fun e he p hp => ?_, fun b hb => ?_⟩
  · have := h₁ e he p hp
    linarith
  · have := h₂ b hb
    linarith
  · refine H p (List.mem_append_left _ ?_)
    rcases hp with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map_of_mem he)
    · exact List.mem_append_right _ (List.mem_map_of_mem he)
  · exact H b.1 (List.mem_append_right _ (List.mem_map_of_mem hb))

/-- A diagram without edges and boxes lies below the lower side of any diagram. -/
theorem separated_of_lower_empty (he : E.edges = []) (hb : E.boxes = []) :
    Separated D E 0 D.bottom := by
  refine ⟨fun e he p hp => ?_, fun b hb => ?_, ?_, ?_⟩
  · have := (D.edge_mem e he p hp).2.2.1
    linarith
  · have := (D.box_mem b hb).2.2.1
    linarith
  · rw [he]
    exact fun e he => absurd he List.not_mem_nil
  · rw [hb]
    exact fun b hb => absurd hb List.not_mem_nil

/-- A diagram without edges and boxes lies above the upper side of any diagram. -/
theorem separated_of_upper_empty (he : D.edges = []) (hb : D.boxes = []) :
    Separated D E 0 E.top := by
  refine ⟨?_, ?_, fun e he p hp => ?_, fun b hb => ?_⟩
  · rw [he]
    exact fun e he => absurd he List.not_mem_nil
  · rw [hb]
    exact fun b hb => absurd hb List.not_mem_nil
  · have := (E.edge_mem e he p hp).2.2.2
    linarith
  · have := (E.box_mem b hb).2.2.2
    linarith

/-- The sides, edges, boxes, inputs and outputs of one diagram stacked on another. -/
theorem stack_data (h₁ : D.left = E.left) (h₂ : D.right = E.right)
    (h₃ : ∃ α β : ℝ, Separated D E α β) :
    (D.stack E).left = D.left ∧ (D.stack E).right = D.right ∧
      (D.stack E).edges = D.edges ++ E.edges ∧ (D.stack E).boxes = D.boxes ++ E.boxes ∧
      (D.stack E).ins = D.ins ++ E.ins ∧ (D.stack E).outs = D.outs ++ E.outs := by
  rw [stack_eq D E h₁ h₂ h₃]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Separation

section Data

variable {x₀ ξ x₁ : ℝ} {l : List (S.Obj × ℤ)} {k : Kind S} {r : List (S.Obj × ℤ)}
  {a b a' b' : ℕ → ℝ} {η η' : ℝ}

/-- The heights of legs at decreasing heights decrease. -/
theorem legs_map_snd_pairwise {X : List (S.Obj × ℤ)} {h : ℕ → ℝ}
    (H : ∀ i j, i < j → j < X.length → h j < h i) :
    ((legs X h).map Prod.snd).Pairwise fun a b => b < a := by
  rw [legs_eq_map_hts, List.map_map, List.pairwise_map]
  exact hts_pairwise H

/-- The inputs or outputs of a node piece: its legs, as labels at heights. -/
theorem legs_map_swap (X : List (S.Obj × ℤ)) (h : ℕ → ℝ) :
    ((legs X h).map fun c => (c.2, c.1)) = hts X h := by
  rw [legs_eq_map_hts, List.map_map]
  exact List.map_id _

/-- Legs depend only on the heights below the number of labels. -/
theorem legs_congr {X : List (S.Obj × ℤ)} {h h' : ℕ → ℝ} (H : ∀ i, i < X.length → h i = h' i) :
    legs X h = legs X h' := by
  rw [legs_eq_map_hts, legs_eq_map_hts, hts_eq_hts_iff.2 H]

/-- The left side of a slab lies to the left of its right side. -/
theorem TSlabOK.left_lt_right (h : TSlabOK x₀ ξ x₁ l k r a b η) : x₀ < x₁ := h.1.trans h.2.1

/-- The wires above the node of a slab form a strip. -/
theorem TSlabOK.stripOK_upper (h : TSlabOK x₀ ξ x₁ l k r a b η) : StripOK x₀ x₁ l.length a b :=
  ⟨h.left_lt_right, fun i j hij hj => h.2.2.1 i j hij (by omega),
    fun i j hij hj => h.2.2.2.1 i j hij (by omega)⟩

/-- The wires below the node of a slab form a strip. -/
theorem TSlabOK.stripOK_lower (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    StripOK x₀ x₁ r.length (fun i => a (i + (l.length + k.dom.length)))
      fun i => b (i + (l.length + k.cod.length)) :=
  ⟨h.left_lt_right, fun i j hij hj => h.2.2.1 _ _ (by omega) (by omega),
    fun i j hij hj => h.2.2.2.1 _ _ (by omega) (by omega)⟩

/-- The node of a slab, with its legs at the heights given on the two sides, satisfies the
conditions on a node piece. -/
theorem TSlabOK.nodeOK (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    NodeOK S x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
      (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η)) := by
  refine ⟨h.1, h.2.1, legs_map_snd_pairwise fun i j hij hj => h.2.2.1 _ _ (by omega) (by omega),
    legs_map_snd_pairwise fun i j hij hj => h.2.2.2.1 _ _ (by omega) (by omega), ?_⟩
  cases k with
  | gen g =>
    cases g with
    | box f => exact Or.inl ⟨f, rfl, legs_map_fst _ _, legs_map_fst _ _⟩
    | cup x => exact Or.inr (Or.inr (Or.inl ⟨rfl, x, _, _, rfl, rfl⟩))
    | cap x => exact Or.inr (Or.inl ⟨rfl, x, _, _, rfl, rfl⟩)
  | bend w => exact Or.inr (Or.inr (Or.inr ⟨rfl, w, _, _, rfl, rfl⟩))

/-- A box of a node piece of a slab sits at the node. -/
theorem Kind.fst_eq_of_mem_boxes {k : Kind S} {v : ℝ × ℝ} {bx : (ℝ × ℝ) × S.Mor}
    (hb : bx ∈ k.boxes v) : bx.1 = v := by
  cases k with
  | gen g =>
    cases g with
    | box f =>
      rw [Kind.boxes, List.mem_singleton] at hb
      rw [hb]
    | cup x => exact absurd hb List.not_mem_nil
    | cap x => exact absurd hb List.not_mem_nil
  | bend w => exact absurd hb List.not_mem_nil

/-- The end points of the edges of a node piece whose legs are given by labels at heights. -/
theorem node_endsAt {v : ℝ × ℝ} {X Y : List (S.Obj × ℤ)} {f g : ℕ → ℝ}
    {bx : List ((ℝ × ℝ) × S.Mor)} (h : NodeOK S x₀ x₁ v (legs X f) (legs Y g) bx)
    {e : Edge S.Obj} (he : e ∈ (node x₀ x₁ v (legs X f) (legs Y g) bx).edges) {p : ℝ × ℝ}
    (hp : e.EndsAt p) :
    p = v ∨ (∃ i, i < X.length ∧ p = (x₀, f i)) ∨ ∃ i, i < Y.length ∧ p = (x₁, g i) := by
  rw [node_eq h] at he
  rcases endsAt_of_mem_nodeEdges he hp with h1 | ⟨c, hc, rfl, -⟩ | ⟨c, hc, rfl, -⟩
  · exact Or.inl h1
  · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
    exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
    exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- In a slab the node piece and the strip below it are separated by a line. -/
theorem TSlabOK.exists_separated_lower (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    ∃ α β : ℝ, Separated
      (node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η)))
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length))) α β := by
  have hN := h.nodeOK
  have hW := h.stripOK_lower
  have hlt := h.left_lt_right
  by_cases hr : r = []
  · subst hr
    exact ⟨0, _, separated_of_lower_empty (by rw [strip_edges hW]; rfl) strip_boxes⟩
  · have hr' : 0 < r.length := List.length_pos_iff.2 hr
    obtain ⟨α, β, e₀, e₁, eξ⟩ := exists_line_through_height hlt
      (a (0 + (l.length + k.dom.length))) (b (0 + (l.length + k.cod.length)))
    have hη : α * ξ + β < η := by
      refine lt_of_mul_lt_mul_right ?_ (sub_pos.2 hlt).le
      rw [eξ]
      exact h.2.2.2.2.2 0 hr'
    refine exists_separated_of_lt_of_le (α := α) (β := β) (fun e he p hp => ?_) (fun bx hbx => ?_)
      (fun e he p hp => ?_) (fun bx hbx => ?_)
    · rcases node_endsAt hN he hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hη
      · have := h.2.2.1 (i + l.length) (0 + (l.length + k.dom.length)) (by omega) (by omega)
        show α * x₀ + β < a (i + l.length)
        linarith
      · have := h.2.2.2.1 (i + l.length) (0 + (l.length + k.cod.length)) (by omega) (by omega)
        show α * x₁ + β < b (i + l.length)
        linarith
    · rw [node_eq hN] at hbx
      rw [Kind.fst_eq_of_mem_boxes hbx]
      exact hη
    · obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt hW he hp
      · show a (i + (l.length + k.dom.length)) ≤ α * x₀ + β
        rw [e₀]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact le_rfl
        · exact (h.2.2.1 _ _ (by omega) (by omega)).le
      · show b (i + (l.length + k.cod.length)) ≤ α * x₁ + β
        rw [e₁]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact le_rfl
        · exact (h.2.2.2.1 _ _ (by omega) (by omega)).le
    · rw [strip_boxes] at hbx
      exact absurd hbx List.not_mem_nil

/-- The sides, edges, boxes, inputs and outputs of the node piece of a slab stacked on the strip
below it. -/
theorem TSlabOK.lower_data (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).left = x₀ ∧
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).right = x₁ ∧
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).edges =
      nodeEdges x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
          (legs k.cod fun i => b (i + l.length)) ++
        wires x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
          (fun i => b (i + (l.length + k.cod.length))) ∧
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).boxes = k.boxes (ξ, η) ∧
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).ins =
      hts k.dom (fun i => a (i + l.length)) ++
        hts r (fun i => a (i + (l.length + k.dom.length))) ∧
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).outs =
      hts k.cod (fun i => b (i + l.length)) ++
        hts r (fun i => b (i + (l.length + k.cod.length))) := by
  have hN := h.nodeOK
  have hW := h.stripOK_lower
  have hlt := h.left_lt_right
  have hl : (node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
      (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).left =
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)) : Diagram S).left := by
    rw [node_eq hN, strip_left hlt]
    rfl
  have hr : (node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
      (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).right =
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)) : Diagram S).right := by
    rw [node_eq hN, strip_right hlt]
    rfl
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := stack_data hl hr h.exists_separated_lower
  rw [d1, d2, d3, d4, d5, d6, strip_edges hW, strip_boxes, strip_ins hW, strip_outs hW,
    node_eq hN]
  refine ⟨rfl, rfl, rfl, List.append_nil _, ?_, ?_⟩
  · exact congrArg (· ++ _) (legs_map_swap _ _)
  · exact congrArg (· ++ _) (legs_map_swap _ _)

/-- The end points of the edges of the node piece of a slab stacked on the strip below it. -/
theorem TSlabOK.lower_endsAt (h : TSlabOK x₀ ξ x₁ l k r a b η) {e : Edge S.Obj}
    (he : e ∈ ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))).edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    p = (ξ, η) ∨
      (∃ i, l.length ≤ i ∧ i < l.length + k.dom.length + r.length ∧ p = (x₀, a i)) ∨
      ∃ i, l.length ≤ i ∧ i < l.length + k.cod.length + r.length ∧ p = (x₁, b i) := by
  rw [h.lower_data.2.2.1] at he
  rcases List.mem_append.1 he with he | he
  · rcases endsAt_of_mem_nodeEdges he hp with h1 | ⟨c, hc, rfl, -⟩ | ⟨c, hc, rfl, -⟩
    · exact Or.inl h1
    · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
      exact Or.inr (Or.inl ⟨i + l.length, by omega, by omega, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
      exact Or.inr (Or.inr ⟨i + l.length, by omega, by omega, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact Or.inr (Or.inl ⟨i + (l.length + k.dom.length), by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i + (l.length + k.cod.length), by omega, by omega, rfl⟩)

/-- In a slab the strip above the node and the rest of the slab are separated by a line. -/
theorem TSlabOK.exists_separated_upper (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    ∃ α β : ℝ, Separated (strip x₀ x₁ l a b)
      ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length)))) α β := by
  have hU := h.stripOK_upper
  have hlt := h.left_lt_right
  by_cases hl : l = []
  · subst hl
    exact ⟨0, _, separated_of_upper_empty (by rw [strip_edges hU]; rfl) strip_boxes⟩
  · have hl' : 0 < l.length := List.length_pos_iff.2 hl
    obtain ⟨α, β, e₀, e₁, eξ⟩ :=
      exists_line_through_height hlt (a (l.length - 1)) (b (l.length - 1))
    have hη : η < α * ξ + β := by
      refine lt_of_mul_lt_mul_right ?_ (sub_pos.2 hlt).le
      rw [eξ]
      exact h.2.2.2.2.1 (l.length - 1) (by omega)
    refine exists_separated_of_le_of_lt (α := α) (β := β) (fun e he p hp => ?_) (fun bx hbx => ?_)
      (fun e he p hp => ?_) (fun bx hbx => ?_)
    · obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt hU he hp
      · show α * x₀ + β ≤ a i
        rw [e₀]
        rcases (by omega : i = l.length - 1 ∨ i < l.length - 1) with rfl | hi'
        · exact le_rfl
        · exact (h.2.2.1 _ _ hi' (by omega)).le
      · show α * x₁ + β ≤ b i
        rw [e₁]
        rcases (by omega : i = l.length - 1 ∨ i < l.length - 1) with rfl | hi'
        · exact le_rfl
        · exact (h.2.2.2.1 _ _ hi' (by omega)).le
    · rw [strip_boxes] at hbx
      exact absurd hbx List.not_mem_nil
    · rcases h.lower_endsAt he hp with rfl | ⟨i, hi, hi', rfl⟩ | ⟨i, hi, hi', rfl⟩
      · exact hη
      · have := h.2.2.1 (l.length - 1) i (by omega) hi'
        show a i < α * x₀ + β
        linarith
      · have := h.2.2.2.1 (l.length - 1) i (by omega) hi'
        show b i < α * x₁ + β
        linarith
    · rw [h.lower_data.2.2.2.1] at hbx
      rw [Kind.fst_eq_of_mem_boxes hbx]
      exact hη

/-- The sides, edges, boxes, inputs and outputs of a slab, in terms of its three pieces. -/
theorem TSlabOK.data (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).left = x₀ ∧ (tslab x₀ ξ x₁ l k r a b η).right = x₁ ∧
    (tslab x₀ ξ x₁ l k r a b η).edges =
      wires x₀ x₁ l a b ++
        (nodeEdges x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
            (legs k.cod fun i => b (i + l.length)) ++
          wires x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
            fun i => b (i + (l.length + k.cod.length))) ∧
    (tslab x₀ ξ x₁ l k r a b η).boxes = k.boxes (ξ, η) ∧
    (tslab x₀ ξ x₁ l k r a b η).ins =
      hts l a ++ (hts k.dom (fun i => a (i + l.length)) ++
        hts r (fun i => a (i + (l.length + k.dom.length)))) ∧
    (tslab x₀ ξ x₁ l k r a b η).outs =
      hts l b ++ (hts k.cod (fun i => b (i + l.length)) ++
        hts r (fun i => b (i + (l.length + k.cod.length)))) := by
  have hU := h.stripOK_upper
  have hlt := h.left_lt_right
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h.lower_data
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := stack_data ((strip_left hlt).trans c1.symm)
    ((strip_right hlt).trans c2.symm) h.exists_separated_upper
  unfold tslab
  rw [d1, d2, d3, d4, d5, d6, c3, c4, c5, c6, strip_edges hU, strip_boxes, strip_ins hU,
    strip_outs hU, strip_left hlt, strip_right hlt]
  exact ⟨rfl, rfl, rfl, List.nil_append _, rfl, rfl⟩

/-- The left side of a slab. -/
theorem tslab_left (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).left = x₀ := h.data.1

/-- The right side of a slab. -/
theorem tslab_right (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).right = x₁ := h.data.2.1

/-- The edges of a slab: the wires above the node, the edges at the node and the wires below the
node. -/
theorem tslab_edges (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).edges =
      wires x₀ x₁ l a b ++
        (nodeEdges x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
            (legs k.cod fun i => b (i + l.length)) ++
          wires x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
            fun i => b (i + (l.length + k.cod.length))) := h.data.2.2.1

/-- The boxes of a slab are those of its node. -/
theorem tslab_boxes (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).boxes = k.boxes (ξ, η) := h.data.2.2.2.1

/-- The inputs of a slab: its source labels at the heights `a`. -/
theorem tslab_ins (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).ins = hts (l ++ (k.dom ++ r)) a := by
  rw [h.data.2.2.2.2.1, hts_append, hts_append]
  refine congrArg (hts l a ++ ·) (congrArg (hts k.dom (fun i => a (i + l.length)) ++ ·) ?_)
  refine hts_eq_hts_iff.2 fun i _ => ?_
  show a (i + (l.length + k.dom.length)) = a (i + k.dom.length + l.length)
  congr 1
  omega

/-- The outputs of a slab: its target labels at the heights `b`. -/
theorem tslab_outs (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).outs = hts (l ++ (k.cod ++ r)) b := by
  rw [h.data.2.2.2.2.2, hts_append, hts_append]
  refine congrArg (hts l b ++ ·) (congrArg (hts k.cod (fun i => b (i + l.length)) ++ ·) ?_)
  refine hts_eq_hts_iff.2 fun i _ => ?_
  show b (i + (l.length + k.cod.length)) = b (i + k.cod.length + l.length)
  congr 1
  omega

/-- A slab depends only on the heights of its inputs and outputs. -/
theorem tslab_congr (ha : ∀ i, i < l.length + k.dom.length + r.length → a i = a' i)
    (hb : ∀ i, i < l.length + k.cod.length + r.length → b i = b' i) :
    tslab x₀ ξ x₁ l k r a b η = tslab x₀ ξ x₁ l k r a' b' η := by
  have e1 : (strip x₀ x₁ l a b : Diagram S) = strip x₀ x₁ l a' b' :=
    strip_congr fun i hi => ⟨ha i (by omega), hb i (by omega)⟩
  have e2 : legs k.dom (fun i => a (i + l.length)) = legs k.dom fun i => a' (i + l.length) :=
    legs_congr fun i hi => ha _ (by omega)
  have e3 : legs k.cod (fun i => b (i + l.length)) = legs k.cod fun i => b' (i + l.length) :=
    legs_congr fun i hi => hb _ (by omega)
  have e4 : (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
      (fun i => b (i + (l.length + k.cod.length))) : Diagram S) =
      strip x₀ x₁ r (fun i => a' (i + (l.length + k.dom.length)))
        fun i => b' (i + (l.length + k.cod.length)) :=
    strip_congr fun i hi => ⟨ha _ (by omega), hb _ (by omega)⟩
  unfold tslab
  rw [e1, e2, e3, e4]

/-- The end points of the edges of a slab: the node, the inputs and the outputs. -/
theorem tslab_endsAt (h : TSlabOK x₀ ξ x₁ l k r a b η) {e : Edge S.Obj}
    (he : e ∈ (tslab x₀ ξ x₁ l k r a b η).edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    p = (ξ, η) ∨ (∃ i, i < l.length + k.dom.length + r.length ∧ p = (x₀, a i)) ∨
      ∃ i, i < l.length + k.cod.length + r.length ∧ p = (x₁, b i) := by
  rw [tslab_edges h] at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
  · rcases List.mem_append.1 he with he | he
    · rcases endsAt_of_mem_nodeEdges he hp with h1 | ⟨c, hc, rfl, -⟩ | ⟨c, hc, rfl, -⟩
      · exact Or.inl h1
      · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
        exact Or.inr (Or.inl ⟨i + l.length, by omega, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
        exact Or.inr (Or.inr ⟨i + l.length, by omega, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
      rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
      · exact Or.inr (Or.inl ⟨i + (l.length + k.dom.length), by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨i + (l.length + k.cod.length), by omega, rfl⟩)

/-- Every box of a slab sits at its node. -/
theorem tslab_box (h : TSlabOK x₀ ξ x₁ l k r a b η) {bx : (ℝ × ℝ) × S.Mor}
    (hb : bx ∈ (tslab x₀ ξ x₁ l k r a b η).boxes) : bx.1 = (ξ, η) := by
  rw [tslab_boxes h] at hb
  exact Kind.fst_eq_of_mem_boxes hb

/-- The two legs of a cup or of a cap have different winding numbers. -/
theorem mkEdge_num_ne_dual (x : S.Obj × ℤ) (p q p' q' : ℝ × ℝ) :
    (mkEdge x p q).num ≠ (mkEdge (α := S.Obj) (S.wordSig.dual x) p' q').num := by
  have h1 : (mkEdge x p q).num = x.2 := mkEdge_num _ _ _
  have h2 : (mkEdge (α := S.Obj) (S.wordSig.dual x) p' q').num = x.2 + 1 :=
    mkEdge_num (α := S.Obj) (x.1, x.2 + 1) p' q'
  rw [h1, h2]
  omega

/-- An edge of a slab that ends at the node is a leg of the node. -/
theorem tslab_mem_nodeEdges_of_endsAt (h : TSlabOK x₀ ξ x₁ l k r a b η) {e : Edge S.Obj}
    (he : e ∈ (tslab x₀ ξ x₁ l k r a b η).edges) (hp : e.EndsAt (ξ, η)) :
    e ∈ nodeEdges x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
      (legs k.cod fun i => b (i + l.length)) := by
  have h0 : ∀ y : ℝ, (x₀, y) ≠ (ξ, η) := fun y hy => h.1.ne (congrArg Prod.fst hy)
  have h1 : ∀ y : ℝ, (x₁, y) ≠ (ξ, η) := fun y hy => h.2.1.ne' (congrArg Prod.fst hy)
  rw [tslab_edges h] at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with hp | hp
    · exact absurd hp (h0 _)
    · exact absurd hp (h1 _)
  · rcases List.mem_append.1 he with he | he
    · exact he
    · obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
      rcases (mkEdge_endsAt_iff _ _ _).1 hp with hp | hp
      · exact absurd hp (h0 _)
      · exact absurd hp (h1 _)

/-- The turning points of a slab: only the node, and only if it is a cup or a cap. -/
theorem tslab_isTurn (h : TSlabOK x₀ ξ x₁ l k r a b η) (p : ℝ × ℝ) :
    (tslab x₀ ξ x₁ l k r a b η).IsTurn p ↔
      p = (ξ, η) ∧ ∃ x, k = .gen (.cup x) ∨ k = .gen (.cap x) := by
  constructor
  · rintro ⟨hbox, e, he, e', he', het, hes, hnum⟩
    have hmem := (tslab x₀ ξ x₁ l k r a b η).joint_mem e he e' he' (het.trans hes.symm)
    rw [tslab_left h, tslab_right h, het] at hmem
    have hp : p = (ξ, η) := by
      rcases tslab_endsAt h he (Or.inr het) with h1 | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact h1
      · exact absurd hmem.1 (lt_irrefl _)
      · exact absurd hmem.2 (lt_irrefl _)
    subst hp
    refine ⟨rfl, ?_⟩
    rw [tslab_boxes h] at hbox
    have m1 := label_mem_of_mem_nodeEdges (tslab_mem_nodeEdges_of_endsAt h he (Or.inr het))
    have m2 := label_mem_of_mem_nodeEdges (tslab_mem_nodeEdges_of_endsAt h he' (Or.inl hes))
    rw [legs_map_fst, legs_map_fst] at m1 m2
    cases k with
    | gen g =>
      cases g with
      | box f => exact absurd (List.mem_map_of_mem (List.mem_singleton_self _)) hbox
      | cup x => exact ⟨x, Or.inl rfl⟩
      | cap x => exact ⟨x, Or.inr rfl⟩
    | bend w =>
      exfalso
      simp only [Kind.dom, Kind.cod, List.mem_append, List.mem_singleton, or_self] at m1 m2
      exact hnum ((congrArg Prod.snd m1).trans (congrArg Prod.snd m2).symm)
  · rintro ⟨rfl, x, rfl | rfl⟩
    · have hN := h.nodeOK
      have hbx : (ξ, η) ∉ (Kind.boxes (.gen (.cup x) : Kind S) (ξ, η)).map Prod.fst :=
        List.not_mem_nil
      obtain ⟨ein, eout, hmem, hin, hout, hin', -, -, -⟩ := hN.exists_in_out hbx
      have h1 := (hmem ein).2 (Or.inl rfl)
      have h2 := (hmem eout).2 (Or.inr rfl)
      have hne : ein ≠ eout := by
        rintro rfl
        exact hin' hout
      refine ⟨by rw [tslab_boxes h]; exact hbx, ein, ?_, eout, ?_, hin, hout, ?_⟩
      · rw [tslab_edges h]
        exact List.mem_append_right _ (List.mem_append_left _ h1)
      · rw [tslab_edges h]
        exact List.mem_append_right _ (List.mem_append_left _ h2)
      · simp only [nodeEdges, Kind.dom, Kind.cod, WordCat.Gen.dom, WordCat.Gen.cod, legs,
          List.map_nil, List.nil_append, List.map_cons, List.mem_cons, List.not_mem_nil,
          or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact mkEdge_num_ne_dual x _ _ _ _
        · exact (mkEdge_num_ne_dual x _ _ _ _).symm
        · exact absurd rfl hne
    · have hN := h.nodeOK
      have hbx : (ξ, η) ∉ (Kind.boxes (.gen (.cap x) : Kind S) (ξ, η)).map Prod.fst :=
        List.not_mem_nil
      obtain ⟨ein, eout, hmem, hin, hout, hin', -, -, -⟩ := hN.exists_in_out hbx
      have h1 := (hmem ein).2 (Or.inl rfl)
      have h2 := (hmem eout).2 (Or.inr rfl)
      have hne : ein ≠ eout := by
        rintro rfl
        exact hin' hout
      refine ⟨by rw [tslab_boxes h]; exact hbx, ein, ?_, eout, ?_, hin, hout, ?_⟩
      · rw [tslab_edges h]
        exact List.mem_append_right _ (List.mem_append_left _ h1)
      · rw [tslab_edges h]
        exact List.mem_append_right _ (List.mem_append_left _ h2)
      · simp only [nodeEdges, Kind.dom, Kind.cod, WordCat.Gen.dom, WordCat.Gen.cod, legs,
          List.map_nil, List.append_nil, List.map_cons, List.mem_cons, List.not_mem_nil,
          or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact (mkEdge_num_ne_dual x _ _ _ _).symm
        · exact mkEdge_num_ne_dual x _ _ _ _
        · exact absurd rfl hne

/-- For fixed abscissas the conditions on a slab are convex in the heights. -/
theorem TSlabOK.lerp {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : TSlabOK x₀ ξ x₁ l k r a b η)
    (h' : TSlabOK x₀ ξ x₁ l k r a' b' η') :
    TSlabOK x₀ ξ x₁ l k r (fun i => (1 - t) * a i + t * a' i)
      (fun i => (1 - t) * b i + t * b' i) ((1 - t) * η + t * η') := by
  refine ⟨h.1, h.2.1,
    fun i j hij hj => lerp_lt_lerp ht₀ ht₁ (h.2.2.1 i j hij hj) (h'.2.2.1 i j hij hj),
    fun i j hij hj => lerp_lt_lerp ht₀ ht₁ (h.2.2.2.1 i j hij hj) (h'.2.2.2.1 i j hij hj),
    fun i hi => ?_, fun i hi => ?_⟩
  · have key := lerp_lt_lerp ht₀ ht₁ (h.2.2.2.2.1 i hi) (h'.2.2.2.2.1 i hi)
    show ((1 - t) * η + t * η') * (x₁ - x₀) <
      ((1 - t) * a i + t * a' i) * (x₁ - ξ) + ((1 - t) * b i + t * b' i) * (ξ - x₀)
    linarith
  · have key := lerp_lt_lerp ht₀ ht₁ (h.2.2.2.2.2 i hi) (h'.2.2.2.2.2 i hi)
    show ((1 - t) * a (i + (l.length + k.dom.length)) +
          t * a' (i + (l.length + k.dom.length))) * (x₁ - ξ) +
        ((1 - t) * b (i + (l.length + k.cod.length)) +
          t * b' (i + (l.length + k.cod.length))) * (ξ - x₀) <
      ((1 - t) * η + t * η') * (x₁ - x₀)
    linarith

/-- The standard slab satisfies the conditions, wherever its node is placed between the sides. -/
theorem tslabOK_cslab (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y₀ : ℝ) (s : WordCat.Slab S.wordSig) :
    TSlabOK x₀ ξ x₁ s.left (.gen s.gen) s.right (canon y₀) (canon y₀)
      (y₀ - s.left.length - 1 / 2) := by
  have hc : ∀ i j : ℕ, i < j → canon y₀ j < canon y₀ i := by
    intro i j hij
    have : (i : ℝ) < j := by exact_mod_cast hij
    simp only [canon]
    linarith
  refine ⟨h₀, h₁, fun i j hij _ => hc i j hij, fun i j hij _ => hc i j hij, fun i hi => ?_,
    fun i hi => ?_⟩
  · have hi' : (i : ℝ) + 1 ≤ s.left.length := by exact_mod_cast hi
    have := mul_pos (by linarith : (0 : ℝ) < (s.left.length : ℝ) + 1 / 2 - (i + 1))
      (sub_pos.2 (h₀.trans h₁))
    simp only [canon]
    linarith
  · have hd : (0 : ℝ) ≤ ((Kind.gen s.gen : Kind S).dom.length : ℝ) := Nat.cast_nonneg _
    have hc' : (0 : ℝ) ≤ ((Kind.gen s.gen : Kind S).cod.length : ℝ) := Nat.cast_nonneg _
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have p1 := mul_pos (by linarith : (0 : ℝ) <
      (i : ℝ) + ((Kind.gen s.gen : Kind S).dom.length : ℝ) + 1 / 2) (sub_pos.2 h₁)
    have p2 := mul_pos (by linarith : (0 : ℝ) <
      (i : ℝ) + ((Kind.gen s.gen : Kind S).cod.length : ℝ) + 1 / 2) (sub_pos.2 h₀)
    show canon y₀ (i + (s.left.length + (Kind.gen s.gen : Kind S).dom.length)) * (x₁ - ξ) +
        canon y₀ (i + (s.left.length + (Kind.gen s.gen : Kind S).cod.length)) * (ξ - x₀) <
      (y₀ - s.left.length - 1 / 2) * (x₁ - x₀)
    simp only [canon]
    push_cast
    nlinarith [p1, p2]

/-- Given decreasing heights of the inputs and of the outputs, the node of a slab can be placed at
a suitable height. -/
theorem exists_tslabOK (h₀ : x₀ < ξ) (h₁ : ξ < x₁)
    (ha : ∀ i j, i < j → j < l.length + k.dom.length + r.length → a j < a i)
    (hb : ∀ i j, i < j → j < l.length + k.cod.length + r.length → b j < b i) :
    ∃ η, TSlabOK x₀ ξ x₁ l k r a b η := by
  have hne : x₁ - x₀ ≠ 0 := (sub_pos.2 (h₀.trans h₁)).ne'
  have hx : 0 < x₁ - ξ := sub_pos.2 h₁
  have hx' : 0 < ξ - x₀ := sub_pos.2 h₀
  -- the heights of the wires above the node at the abscissa `ξ` decrease
  have hU : ∀ i, i < l.length →
      a (l.length - 1) * (x₁ - ξ) + b (l.length - 1) * (ξ - x₀) ≤
        a i * (x₁ - ξ) + b i * (ξ - x₀) := by
    intro i hi
    rcases (by omega : i = l.length - 1 ∨ i < l.length - 1) with rfl | hi'
    · exact le_rfl
    · have := mul_pos (sub_pos.2 (ha i (l.length - 1) hi' (by omega))) hx
      have := mul_pos (sub_pos.2 (hb i (l.length - 1) hi' (by omega))) hx'
      linarith
  have hL : ∀ j, j < r.length →
      a (j + (l.length + k.dom.length)) * (x₁ - ξ) +
          b (j + (l.length + k.cod.length)) * (ξ - x₀) ≤
        a (0 + (l.length + k.dom.length)) * (x₁ - ξ) +
          b (0 + (l.length + k.cod.length)) * (ξ - x₀) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact le_rfl
    · have := mul_pos (sub_pos.2 (ha (0 + (l.length + k.dom.length))
        (j + (l.length + k.dom.length)) (by omega) (by omega))) hx
      have := mul_pos (sub_pos.2 (hb (0 + (l.length + k.cod.length))
        (j + (l.length + k.cod.length)) (by omega) (by omega))) hx'
      linarith
  have hLU : 0 < l.length → 0 < r.length →
      a (0 + (l.length + k.dom.length)) * (x₁ - ξ) +
          b (0 + (l.length + k.cod.length)) * (ξ - x₀) <
        a (l.length - 1) * (x₁ - ξ) + b (l.length - 1) * (ξ - x₀) := by
    intro hl hr
    have := mul_pos (sub_pos.2 (ha (l.length - 1) (0 + (l.length + k.dom.length)) (by omega)
      (by omega))) hx
    have := mul_pos (sub_pos.2 (hb (l.length - 1) (0 + (l.length + k.cod.length)) (by omega)
      (by omega))) hx'
    linarith
  obtain ⟨T, hT1, hT2⟩ : ∃ T : ℝ,
      (∀ i, i < l.length → T < a i * (x₁ - ξ) + b i * (ξ - x₀)) ∧
      ∀ j, j < r.length → a (j + (l.length + k.dom.length)) * (x₁ - ξ) +
        b (j + (l.length + k.cod.length)) * (ξ - x₀) < T := by
    rcases Nat.eq_zero_or_pos l.length with hl | hl <;>
      rcases Nat.eq_zero_or_pos r.length with hr | hr
    · exact ⟨0, fun i hi => absurd hi (by omega), fun j hj => absurd hj (by omega)⟩
    · refine ⟨a (0 + (l.length + k.dom.length)) * (x₁ - ξ) +
        b (0 + (l.length + k.cod.length)) * (ξ - x₀) + 1, fun i hi => absurd hi (by omega),
        fun j hj => ?_⟩
      have := hL j hj
      linarith
    · refine ⟨a (l.length - 1) * (x₁ - ξ) + b (l.length - 1) * (ξ - x₀) - 1, fun i hi => ?_,
        fun j hj => absurd hj (by omega)⟩
      have := hU i hi
      linarith
    · refine ⟨(a (l.length - 1) * (x₁ - ξ) + b (l.length - 1) * (ξ - x₀) +
        (a (0 + (l.length + k.dom.length)) * (x₁ - ξ) +
          b (0 + (l.length + k.cod.length)) * (ξ - x₀))) / 2, fun i hi => ?_, fun j hj => ?_⟩
      · have := hU i hi
        have := hLU hl hr
        linarith
      · have := hL j hj
        have := hLU hl hr
        linarith
  refine ⟨T / (x₁ - x₀), h₀, h₁, ha, hb, fun i hi => ?_, fun i hi => ?_⟩
  · rw [div_mul_cancel₀ _ hne]
    exact hT1 i hi
  · rw [div_mul_cancel₀ _ hne]
    exact hT2 i hi

end Data

section Family

variable {P : Type*} [TopologicalSpace P]

/-- A slab depends continuously on its sides, on the position of its node and on the heights of
its inputs and outputs. -/
theorem isContFamily_tslab (l : List (S.Obj × ℤ)) (k : Kind S) (r : List (S.Obj × ℤ))
    {x₀ ξ x₁ η : P → ℝ} {a b : P → ℕ → ℝ} (hx₀ : Continuous x₀) (hξ : Continuous ξ)
    (hx₁ : Continuous x₁) (hη : Continuous η) (ha : ∀ i, Continuous fun p => a p i)
    (hb : ∀ i, Continuous fun p => b p i)
    (h : ∀ p, TSlabOK (x₀ p) (ξ p) (x₁ p) l k r (a p) (b p) (η p)) :
    IsContFamily fun p => tslab (x₀ p) (ξ p) (x₁ p) l k r (a p) (b p) (η p) := by
  have hN : IsContFamily fun p => node (x₀ p) (x₁ p) (ξ p, η p)
      (legs k.dom fun i => a p (i + l.length)) (legs k.cod fun i => b p (i + l.length))
      (k.boxes (ξ p, η p)) :=
    isContFamily_node k (a := fun p i => a p (i + l.length)) (b := fun p i => b p (i + l.length))
      hx₀ hx₁ hξ hη (fun i => ha _) (fun i => hb _) fun p => (h p).nodeOK
  have hW : IsContFamily fun p => (strip (x₀ p) (x₁ p) r
      (fun i => a p (i + (l.length + k.dom.length)))
      (fun i => b p (i + (l.length + k.cod.length))) : Diagram S) :=
    isContFamily_strip r (a := fun p i => a p (i + (l.length + k.dom.length)))
      (b := fun p i => b p (i + (l.length + k.cod.length))) hx₀ hx₁ (fun i => ha _)
      (fun i => hb _) fun p => (h p).stripOK_lower
  have hU : IsContFamily fun p => (strip (x₀ p) (x₁ p) l (a p) (b p) : Diagram S) :=
    isContFamily_strip l hx₀ hx₁ ha hb fun p => (h p).stripOK_upper
  have hNW := hN.stack hW
    (fun p => by
      rw [node_eq (h p).nodeOK, strip_left (h p).left_lt_right]
      rfl)
    (fun p => by
      rw [node_eq (h p).nodeOK, strip_right (h p).left_lt_right]
      rfl)
    fun p => (h p).exists_separated_lower
  exact hU.stack hNW
    (fun p => (strip_left (h p).left_lt_right).trans (h p).lower_data.1.symm)
    (fun p => (strip_right (h p).left_lt_right).trans (h p).lower_data.2.1.symm)
    fun p => (h p).exists_separated_upper

end Family

end Diagram

end Autonomous
