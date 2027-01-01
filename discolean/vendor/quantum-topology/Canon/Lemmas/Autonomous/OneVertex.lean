/-
Diagrams with one interior vertex are slabs.
-/
import Canon.Lemmas.Autonomous.SlabLemmas
import Canon.Lemmas.Autonomous.ZeroVertex

/-!
# Diagrams with one interior vertex

A diagram with exactly one interior vertex is a slab: the vertex is a box, or the turning point
of a cup or of a cap, or a bend of one wire, and the other edges are straight wires from the
left side to the right side, above and below the vertex.
-/

namespace Autonomous

universe u

/-! ### Segments that cross -/

/-- A point of a segment lies on the line through its ends. -/
theorem orient_eq_zero_of_mem_segment {c d p : ℝ × ℝ} (hp : p ∈ segment ℝ c d) :
    orient c d p = 0 := by
  obtain ⟨t, -, -, hx, hy⟩ := mem_segment_iff_exists.1 hp
  unfold orient
  rw [hx, hy]
  ring

/-- Two segments of the plane such that the ends of each lie strictly on the two sides of the
line through the other have a common point. -/
theorem exists_mem_segment_of_orient {a b c d : ℝ × ℝ}
    (h₁ : orient a b c * orient a b d < 0) (h₂ : orient c d a * orient c d b < 0) :
    ∃ p, p ∈ segment ℝ a b ∧ p ∈ segment ℝ c d := by
  have hΔ : orient c d a - orient c d b = -(orient a b c - orient a b d) := by
    unfold orient
    ring
  have hu : orient c d a - orient c d b ≠ 0 := by
    intro h0
    have : orient c d a = orient c d b := by linarith
    rw [this] at h₂
    nlinarith [mul_self_nonneg (orient c d b)]
  have hu' : orient a b c - orient a b d ≠ 0 := by
    intro h0
    apply hu
    rw [hΔ, h0, neg_zero]
  have ht : ∀ {x y : ℝ}, x * y < 0 → x - y ≠ 0 → 0 ≤ x / (x - y) ∧ x / (x - y) ≤ 1 := by
    intro x y hxy hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hx : x < 0 := by
        by_contra hx
        rw [not_lt] at hx
        have hy : 0 < y := by linarith
        nlinarith [mul_nonneg hx hy.le]
      have hy : 0 < y := by
        by_contra hy
        rw [not_lt] at hy
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hx.le hy]
      constructor
      · exact div_nonneg_of_nonpos hx.le h.le
      · rw [div_le_one_of_neg h]
        linarith
    · have hx : 0 < x := by
        by_contra hx
        rw [not_lt] at hx
        have hy : y < 0 := by linarith
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hx hy.le]
      constructor
      · exact div_nonneg hx.le h.le
      · rw [div_le_one h]
        by_contra hy
        rw [not_le] at hy
        have : 0 < y := by linarith
        nlinarith [mul_pos hx this]
  refine ⟨(a.1 + orient c d a / (orient c d a - orient c d b) * (b.1 - a.1),
    a.2 + orient c d a / (orient c d a - orient c d b) * (b.2 - a.2)), ?_, ?_⟩
  · exact mem_segment_iff_exists.2 ⟨_, (ht h₂ hu).1, (ht h₂ hu).2, rfl, rfl⟩
  · refine mem_segment_iff_exists.2 ⟨orient a b c / (orient a b c - orient a b d),
      (ht h₁ hu').1, (ht h₁ hu').2, ?_, ?_⟩
    · show a.1 + orient c d a / (orient c d a - orient c d b) * (b.1 - a.1) =
        c.1 + orient a b c / (orient a b c - orient a b d) * (d.1 - c.1)
      rw [hΔ]
      field_simp
      unfold orient
      ring
    · show a.2 + orient c d a / (orient c d a - orient c d b) * (b.2 - a.2) =
        c.2 + orient a b c / (orient a b c - orient a b d) * (d.2 - c.2)
      rw [hΔ]
      field_simp
      unfold orient
      ring

/-! ### Sorted lists -/

/-- A list sorted by decreasing keys splits into the entries with a property that holds above
the entries without it, followed by the entries without it. -/
theorem exists_append_of_pairwise_key {β : Type*} {key : β → ℝ} {P : β → Prop} :
    ∀ {l : List β}, l.Pairwise (fun x y => key y < key x) →
      (∀ x ∈ l, ∀ y ∈ l, P x → ¬P y → key y < key x) →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ x ∈ l₁, P x) ∧ ∀ x ∈ l₂, ¬P x
  | [], _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | x :: t, hl, hP => by
    rw [List.pairwise_cons] at hl
    by_cases hx : P x
    · obtain ⟨l₁, l₂, rfl, h1, h2⟩ := exists_append_of_pairwise_key hl.2
        fun y hy z hz => hP y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)
      refine ⟨x :: l₁, l₂, rfl, ?_, h2⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h1 y hy
    · refine ⟨[], x :: t, rfl, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · intro hPy
        have h1 := hP y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hPy hx
        have h2 := hl.1 y hy
        linarith

/-- Two lists sorted by decreasing keys whose entries correspond to each other under a relation
that respects the order of the keys are related entry by entry. -/
theorem forall₂_of_pairwise_key {β γ : Type*} {R : β → γ → Prop} {kβ : β → ℝ} {kγ : γ → ℝ}
    (hmono : ∀ x x' y y', R x y → R x' y' → kβ x' < kβ x → kγ y' < kγ y)
    (hinj : ∀ x y y', R x y → R x y' → kγ y = kγ y')
    (hinj' : ∀ x x' y, R x y → R x' y → kβ x = kβ x') :
    ∀ {A : List β} {A' : List γ}, A.Pairwise (fun x x' => kβ x' < kβ x) →
      A'.Pairwise (fun y y' => kγ y' < kγ y) → (∀ x ∈ A, ∃ y ∈ A', R x y) →
      (∀ y ∈ A', ∃ x ∈ A, R x y) → List.Forall₂ R A A'
  | [], [], _, _, _, _ => List.Forall₂.nil
  | [], y :: t', _, _, _, h₂ => by
    obtain ⟨x, hx, -⟩ := h₂ y List.mem_cons_self
    exact absurd hx List.not_mem_nil
  | x :: t, [], _, _, h₁, _ => by
    obtain ⟨y, hy, -⟩ := h₁ x List.mem_cons_self
    exact absurd hy List.not_mem_nil
  | x :: t, y' :: t', hA, hA', h₁, h₂ => by
    rw [List.pairwise_cons] at hA hA'
    have hxy : R x y' := by
      obtain ⟨x'', hx'', hR⟩ := h₂ y' List.mem_cons_self
      rcases List.mem_cons.1 hx'' with rfl | hx''
      · exact hR
      · exfalso
        obtain ⟨y, hy, hRy⟩ := h₁ x List.mem_cons_self
        have h1 := hmono x x'' y y' hRy hR (hA.1 x'' hx'')
        rcases List.mem_cons.1 hy with rfl | hy
        · exact lt_irrefl _ h1
        · exact lt_asymm h1 (hA'.1 y hy)
    refine List.Forall₂.cons hxy (forall₂_of_pairwise_key hmono hinj hinj' hA.2 hA'.2 ?_ ?_)
    · intro x₂ hx₂
      obtain ⟨y₂, hy₂, hR⟩ := h₁ x₂ (List.mem_cons_of_mem _ hx₂)
      rcases List.mem_cons.1 hy₂ with rfl | hy₂
      · exact absurd (hinj' x x₂ y₂ hxy hR) (ne_of_gt (hA.1 x₂ hx₂))
      · exact ⟨y₂, hy₂, hR⟩
    · intro y₂ hy₂
      obtain ⟨x₂, hx₂, hR⟩ := h₂ y₂ (List.mem_cons_of_mem _ hy₂)
      rcases List.mem_cons.1 hx₂ with rfl | hx₂
      · exact absurd (hinj x₂ y' y₂ hxy hR) (ne_of_gt (hA'.1 y₂ hy₂))
      · exact ⟨x₂, hx₂, hR⟩

namespace Diagram

variable {S : Signature.{u}}

/-- Two lists of the same labels at heights that are related entry by entry: the `i`-th entries
are related. -/
theorem forall₂_hts {R : ℝ × S.Obj × ℤ → ℝ × S.Obj × ℤ → Prop} :
    ∀ {l : List (S.Obj × ℤ)} {a b : ℕ → ℝ}, List.Forall₂ R (hts l a) (hts l b) →
      ∀ i (hi : i < l.length), R (a i, l[i]) (b i, l[i])
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | w :: X, a, b, h, i, hi => by
    simp only [hts, List.forall₂_cons] at h
    cases i with
    | zero => exact h.1
    | succ i => exact forall₂_hts h.2 i (Nat.lt_of_succ_lt_succ hi)

/-! ### Edges of a diagram -/

/-- Two edges of a diagram do not cross: the ends of one cannot lie strictly on the two sides of
the line through the other and conversely. -/
theorem not_cross_of_orient (D : Diagram S) {w w' : S.Obj × ℤ} {P Q P' Q' : ℝ × ℝ}
    (he : mkEdge w P Q ∈ D.edges) (he' : mkEdge w' P' Q' ∈ D.edges)
    (h₁ : orient P Q P' * orient P Q Q' < 0) (h₂ : orient P' Q' P * orient P' Q' Q < 0) :
    False := by
  obtain ⟨p, hp, hp'⟩ := exists_mem_segment_of_orient h₁ h₂
  have hne : mkEdge w P Q ≠ mkEdge w' P' Q' := by
    intro h
    obtain ⟨-, rfl, rfl⟩ := mkEdge_injective h
    have : orient P Q P = 0 := by unfold orient; ring
    rw [this, zero_mul] at h₁
    exact lt_irrefl _ h₁
  have h := (D.planar _ he _ he' hne p (by rwa [segment_mkEdge]) (by rwa [segment_mkEdge])).1
  have h0 := orient_eq_zero_of_mem_segment hp'
  rcases (mkEdge_endsAt_iff _ _ _).1 h with rfl | rfl
  · rw [h0, zero_mul] at h₂
    exact lt_irrefl _ h₂
  · rw [h0, mul_zero] at h₂
    exact lt_irrefl _ h₂

/-- A point of one of the two sides is not a box. -/
theorem not_mem_boxes_of_fst_eq_left (D : Diagram S) {p : ℝ × ℝ} (h : p.1 = D.left) :
    p ∉ D.boxes.map Prod.fst := by
  intro hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  exact absurd h (ne_of_gt (D.box_mem b hb).1)

/-- A point of one of the two sides is not a box. -/
theorem not_mem_boxes_of_fst_eq_right (D : Diagram S) {p : ℝ × ℝ} (h : p.1 = D.right) :
    p ∉ D.boxes.map Prod.fst := by
  intro hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  exact absurd h (ne_of_lt (D.box_mem b hb).2.1)

/-- At most one edge of a diagram ends at a given point of the left side. -/
theorem eq_of_endsAt_left (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) {p : ℝ × ℝ} (hp : p.1 = D.left) (h : e.EndsAt p) (h' : e'.EndsAt p) :
    e = e' := by
  have hl : e.label = e'.label := by
    have h1 := (D.edge_ins e he p h hp).1
    have h2 := (D.edge_ins e' he' p h' hp).1
    exact (Prod.mk.inj (eq_of_mem_of_pairwise_lt D.ins_sorted h1 h2 rfl)).2
  have hn : e.num = e'.num := congrArg Prod.snd hl
  have hbox := D.not_mem_boxes_of_fst_eq_left hp
  rcases h with h | h <;> rcases h' with h' | h'
  · exact D.src_inj e he e' he' (h.trans h'.symm) (h ▸ hbox)
  · exfalso
    have h1 := (D.mem_ins_of_src_eq_left he (h ▸ hp)).2
    have h2 := (D.mem_ins_of_tgt_eq_left he' (h' ▸ hp)).2
    rw [hn] at h1
    exact Int.not_even_iff_odd.2 h2 h1
  · exfalso
    have h1 := (D.mem_ins_of_tgt_eq_left he (h ▸ hp)).2
    have h2 := (D.mem_ins_of_src_eq_left he' (h' ▸ hp)).2
    rw [hn] at h1
    exact Int.not_even_iff_odd.2 h1 h2
  · exact D.tgt_inj e he e' he' (h.trans h'.symm) (h ▸ hbox)

/-- At most one edge of a diagram ends at a given point of the right side. -/
theorem eq_of_endsAt_right (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) {p : ℝ × ℝ} (hp : p.1 = D.right) (h : e.EndsAt p) (h' : e'.EndsAt p) :
    e = e' := by
  have hl : e.label = e'.label := by
    have h1 := (D.edge_outs e he p h hp).1
    have h2 := (D.edge_outs e' he' p h' hp).1
    exact (Prod.mk.inj (eq_of_mem_of_pairwise_lt D.outs_sorted h1 h2 rfl)).2
  have hn : e.num = e'.num := congrArg Prod.snd hl
  have hbox := D.not_mem_boxes_of_fst_eq_right hp
  rcases h with h | h <;> rcases h' with h' | h'
  · exact D.src_inj e he e' he' (h.trans h'.symm) (h ▸ hbox)
  · exfalso
    have h1 := (D.mem_outs_of_src_eq_right he (h ▸ hp)).2
    have h2 := (D.mem_outs_of_tgt_eq_right he' (h' ▸ hp)).2
    rw [hn] at h1
    exact Int.not_even_iff_odd.2 h1 h2
  · exfalso
    have h1 := (D.mem_outs_of_tgt_eq_right he (h ▸ hp)).2
    have h2 := (D.mem_outs_of_src_eq_right he' (h' ▸ hp)).2
    rw [hn] at h1
    exact Int.not_even_iff_odd.2 h2 h1
  · exact D.tgt_inj e he e' he' (h.trans h'.symm) (h ▸ hbox)

/-- Two edges of a diagram with the same end on the left side have the same label and the same
other end. -/
theorem eq_of_mkEdge_left (D : Diagram S) {w w' : S.Obj × ℤ} {α : ℝ} {Q Q' : ℝ × ℝ}
    (h : mkEdge w (D.left, α) Q ∈ D.edges) (h' : mkEdge w' (D.left, α) Q' ∈ D.edges) :
    w = w' ∧ Q = Q' := by
  have := D.eq_of_endsAt_left h h' (p := (D.left, α)) rfl
    ((mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl)) ((mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl))
  exact ⟨(mkEdge_injective this).1, (mkEdge_injective this).2.2⟩

/-- Two edges of a diagram with the same end on the right side have the same label and the same
other end. -/
theorem eq_of_mkEdge_right (D : Diagram S) {w w' : S.Obj × ℤ} {β : ℝ} {P P' : ℝ × ℝ}
    (h : mkEdge w P (D.right, β) ∈ D.edges) (h' : mkEdge w' P' (D.right, β) ∈ D.edges) :
    w = w' ∧ P = P' := by
  have := D.eq_of_endsAt_right h h' (p := (D.right, β)) rfl
    ((mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl)) ((mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl))
  exact ⟨(mkEdge_injective this).1, (mkEdge_injective this).2.1⟩

/-- An edge that ends on the left side ends at an input. -/
theorem mem_ins_of_mkEdge (D : Diagram S) {w : S.Obj × ℤ} {α : ℝ} {Q : ℝ × ℝ}
    (h : mkEdge w (D.left, α) Q ∈ D.edges) : (α, w) ∈ D.ins := by
  have := (D.edge_ins _ h (D.left, α) ((mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl)) rfl).1
  rwa [mkEdge_label] at this

/-- An edge that ends on the right side ends at an output. -/
theorem mem_outs_of_mkEdge (D : Diagram S) {w : S.Obj × ℤ} {β : ℝ} {P : ℝ × ℝ}
    (h : mkEdge w P (D.right, β) ∈ D.edges) : (β, w) ∈ D.outs := by
  have := (D.edge_outs _ h (D.right, β) ((mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl)) rfl).1
  rwa [mkEdge_label] at this

/-! ### Diagrams with one interior vertex -/

section OneVertex

variable {D : Diagram S} {v : ℝ × ℝ}

/-- The interior vertex lies to the right of the left side. -/
theorem left_lt_of_vertices_eq (hv : D.vertices = {v}) : D.left < v.1 := by
  have : v ∈ D.vertices := by rw [hv]; exact Set.mem_singleton v
  exact this.1

/-- The interior vertex lies to the left of the right side. -/
theorem lt_right_of_vertices_eq (hv : D.vertices = {v}) : v.1 < D.right := by
  have : v ∈ D.vertices := by rw [hv]; exact Set.mem_singleton v
  exact this.2.1

/-- In a diagram with one interior vertex an end point of an edge lies on one of the two sides
or is the vertex. -/
theorem endsAt_cases_of_vertices_eq (hv : D.vertices = {v}) {e : Edge S.Obj}
    (he : e ∈ D.edges) {p : ℝ × ℝ} (hp : e.EndsAt p) : p.1 = D.left ∨ p.1 = D.right ∨ p = v := by
  have h := D.edge_mem e he p hp
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le h.2.1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · have : p ∈ D.vertices := ⟨h1, h2, Or.inl ⟨e, he, hp⟩⟩
      rw [hv] at this
      exact Or.inr (Or.inr this)

/-- In a diagram with one interior vertex every edge is a straight wire from the left side to
the right side, or a leg from the left side to the vertex, or a leg from the vertex to the right
side. -/
theorem edge_cases_of_vertices_eq (hv : D.vertices = {v}) {e : Edge S.Obj} (he : e ∈ D.edges) :
    (∃ α β, e = mkEdge e.label (D.left, α) (D.right, β)) ∨
      (∃ α, e = mkEdge e.label (D.left, α) v) ∨ ∃ β, e = mkEdge e.label v (D.right, β) := by
  have h0 := left_lt_of_vertices_eq hv
  have h1 := lt_right_of_vertices_eq hv
  have hlr := D.left_lt_right
  have hfwd : ∀ p q : ℝ × ℝ, e.src = p → e.tgt = q → p.1 < q.1 → e = mkEdge e.label p q :=
    fun p q hp hq hpq => D.eq_mkEdge_of_joins he (Or.inl ⟨hp, hq⟩) hpq
  have hbwd : ∀ p q : ℝ × ℝ, e.tgt = p → e.src = q → p.1 < q.1 → e = mkEdge e.label p q :=
    fun p q hp hq hpq => D.eq_mkEdge_of_joins he (Or.inr ⟨hq, hp⟩) hpq
  rcases endsAt_cases_of_vertices_eq hv he (Or.inl rfl) with hs | hs | hs <;>
    rcases endsAt_cases_of_vertices_eq hv he (Or.inr rfl) with ht | ht | ht
  · exact absurd (hs.trans ht.symm) (D.edge_ins e he e.src (Or.inl rfl) hs).2
  · exact Or.inl ⟨e.src.2, e.tgt.2, hfwd (D.left, e.src.2) (D.right, e.tgt.2)
      (Prod.ext hs rfl) (Prod.ext ht rfl) hlr⟩
  · exact Or.inr (Or.inl ⟨e.src.2, hfwd (D.left, e.src.2) v (Prod.ext hs rfl) ht h0⟩)
  · exact Or.inl ⟨e.tgt.2, e.src.2, hbwd (D.left, e.tgt.2) (D.right, e.src.2)
      (Prod.ext ht rfl) (Prod.ext hs rfl) hlr⟩
  · exact absurd (hs.trans ht.symm) (D.edge_outs e he e.src (Or.inl rfl) hs).2
  · exact Or.inr (Or.inr ⟨e.src.2, hbwd v (D.right, e.src.2) ht (Prod.ext hs rfl) h1⟩)
  · exact Or.inr (Or.inl ⟨e.tgt.2, hbwd (D.left, e.tgt.2) v (Prod.ext ht rfl) hs h0⟩)
  · exact Or.inr (Or.inr ⟨e.tgt.2, hfwd v (D.right, e.tgt.2) hs (Prod.ext ht rfl) h1⟩)
  · exact absurd (hs.trans ht.symm) (D.edge_ne e he)

/-- In a diagram with one interior vertex a straight wire from the left side to the right side
does not pass through the vertex. -/
theorem through_ne_of_vertices_eq (hv : D.vertices = {v}) {w : S.Obj × ℤ} {α β : ℝ}
    (he : mkEdge w (D.left, α) (D.right, β) ∈ D.edges) :
    v.2 * (D.right - D.left) ≠ α * (D.right - v.1) + β * (v.1 - D.left) := by
  intro heq
  have h0 := left_lt_of_vertices_eq hv
  have h1 := lt_right_of_vertices_eq hv
  have hlr : 0 < D.right - D.left := by linarith
  have hseg : v ∈ segment ℝ (D.left, α) (D.right, β) := by
    refine mem_segment_iff_exists.2 ⟨(v.1 - D.left) / (D.right - D.left),
      div_nonneg (by linarith) hlr.le, (div_le_one hlr).2 (by linarith), ?_, ?_⟩
    · show v.1 = D.left + (v.1 - D.left) / (D.right - D.left) * (D.right - D.left)
      field_simp
      ring
    · show v.2 = α + (v.1 - D.left) / (D.right - D.left) * (β - α)
      field_simp
      linarith
  have hends : ¬(mkEdge w (D.left, α) (D.right, β)).EndsAt v := by
    rw [mkEdge_endsAt_iff]
    rintro (h | h)
    · exact absurd (congrArg Prod.fst h) (ne_of_lt h0)
    · exact absurd (congrArg Prod.fst h) (ne_of_gt h1)
  have hmem : v ∈ D.vertices := by rw [hv]; exact Set.mem_singleton v
  rcases hmem.2.2 with ⟨e', he', hv'⟩ | hbox
  · by_cases hne : mkEdge w (D.left, α) (D.right, β) = e'
    · exact hends (hne ▸ hv')
    · exact hends (D.planar _ he e' he' hne v (by rwa [segment_mkEdge]) hv'.mem_segment).1
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hbox
    exact hends (D.box_planar b hb _ he (by rwa [segment_mkEdge]))

/-! ### Straight wires and legs -/

/-- The input `x` and the output `y` of a diagram are the two ends of a straight wire from the
left side to the right side. -/
def IsThrough (D : Diagram S) (x y : ℝ × S.Obj × ℤ) : Prop :=
  y.2 = x.2 ∧ mkEdge x.2 (D.left, x.1) (D.right, y.1) ∈ D.edges

/-- The input `x` is the left end of a straight wire that passes above the point `v`. -/
def AboveIn (D : Diagram S) (v : ℝ × ℝ) (x : ℝ × S.Obj × ℤ) : Prop :=
  ∃ y, D.IsThrough x y ∧
    v.2 * (D.right - D.left) < x.1 * (D.right - v.1) + y.1 * (v.1 - D.left)

/-- The input `x` is the left end of a straight wire that passes below the point `v`. -/
def BelowIn (D : Diagram S) (v : ℝ × ℝ) (x : ℝ × S.Obj × ℤ) : Prop :=
  ∃ y, D.IsThrough x y ∧
    x.1 * (D.right - v.1) + y.1 * (v.1 - D.left) < v.2 * (D.right - D.left)

/-- The input `x` is the left end of a leg of the point `v`. -/
def LegIn (D : Diagram S) (v : ℝ × ℝ) (x : ℝ × S.Obj × ℤ) : Prop :=
  mkEdge x.2 (D.left, x.1) v ∈ D.edges

/-- The output `y` is the right end of a straight wire that passes above the point `v`. -/
def AboveOut (D : Diagram S) (v : ℝ × ℝ) (y : ℝ × S.Obj × ℤ) : Prop :=
  ∃ x, D.IsThrough x y ∧
    v.2 * (D.right - D.left) < x.1 * (D.right - v.1) + y.1 * (v.1 - D.left)

/-- The output `y` is the right end of a straight wire that passes below the point `v`. -/
def BelowOut (D : Diagram S) (v : ℝ × ℝ) (y : ℝ × S.Obj × ℤ) : Prop :=
  ∃ x, D.IsThrough x y ∧
    x.1 * (D.right - v.1) + y.1 * (v.1 - D.left) < v.2 * (D.right - D.left)

/-- The output `y` is the right end of a leg of the point `v`. -/
def LegOut (D : Diagram S) (v : ℝ × ℝ) (y : ℝ × S.Obj × ℤ) : Prop :=
  mkEdge y.2 v (D.right, y.1) ∈ D.edges

/-- The left end of a straight wire is an input. -/
theorem IsThrough.mem_ins {x y : ℝ × S.Obj × ℤ} (h : D.IsThrough x y) : x ∈ D.ins :=
  D.mem_ins_of_mkEdge h.2

/-- The right end of a straight wire is an output. -/
theorem IsThrough.mem_outs {x y : ℝ × S.Obj × ℤ} (h : D.IsThrough x y) : y ∈ D.outs := by
  have := D.mem_outs_of_mkEdge h.2
  rw [← h.1] at this
  exact this

/-- A straight wire is determined by its left end. -/
theorem IsThrough.right_unique {x y y' : ℝ × S.Obj × ℤ} (h : D.IsThrough x y)
    (h' : D.IsThrough x y') : y = y' := by
  have h1 := (D.eq_of_mkEdge_left h.2 h'.2).2
  exact Prod.ext (Prod.mk.inj h1).2 (h.1.trans h'.1.symm)

/-- A straight wire is determined by its right end. -/
theorem IsThrough.left_unique {x x' y : ℝ × S.Obj × ℤ} (h : D.IsThrough x y)
    (h' : D.IsThrough x' y) : x = x' := by
  have h1 := D.eq_of_mkEdge_right h.2 h'.2
  exact Prod.ext (Prod.mk.inj h1.2).2 h1.1

/-- Two straight wires do not cross: the higher one on the left side is the higher one on the
right side. -/
theorem IsThrough.lt_of_lt {x y x' y' : ℝ × S.Obj × ℤ} (h : D.IsThrough x y)
    (h' : D.IsThrough x' y') (hlt : x'.1 < x.1) : y'.1 < y.1 := by
  have hlr : 0 < D.right - D.left := sub_pos.2 D.left_lt_right
  by_contra hy
  rw [not_lt] at hy
  rcases eq_or_lt_of_le hy with hy | hy
  · have h2 := h'.2
    rw [← hy] at h2
    have h1 := (D.eq_of_mkEdge_right h.2 h2).2
    exact absurd (Prod.mk.inj h1).2 (ne_of_gt hlt)
  · refine D.not_cross_of_orient h.2 h'.2 ?_ ?_
    · have hA : orient (D.left, x.1) (D.right, y.1) (D.left, x'.1) =
          (D.right - D.left) * (x'.1 - x.1) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x.1) (D.right, y.1) (D.right, y'.1) =
          (D.right - D.left) * (y'.1 - y.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hlr (by linarith))
        (mul_pos hlr (by linarith))
    · have hA : orient (D.left, x'.1) (D.right, y'.1) (D.left, x.1) =
          (D.right - D.left) * (x.1 - x'.1) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x'.1) (D.right, y'.1) (D.right, y.1) =
          (D.right - D.left) * (y.1 - y'.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      exact mul_neg_of_pos_of_neg (mul_pos hlr (by linarith))
        (mul_neg_of_pos_of_neg hlr (by linarith))

/-- Two straight wires do not cross: the higher one on the right side is the higher one on the
left side. -/
theorem IsThrough.lt_of_lt' {x y x' y' : ℝ × S.Obj × ℤ} (h : D.IsThrough x y)
    (h' : D.IsThrough x' y') (hlt : y'.1 < y.1) : x'.1 < x.1 := by
  by_contra hx
  rw [not_lt] at hx
  rcases eq_or_lt_of_le hx with hx | hx
  · have h2 := h'.2
    rw [← hx] at h2
    have h1 := (D.eq_of_mkEdge_left h.2 h2).2
    exact absurd (Prod.mk.inj h1).2 (ne_of_gt hlt)
  · exact lt_asymm hlt (h'.lt_of_lt h hx)

/-- In a diagram with one interior vertex every input is the left end of a straight wire above
the vertex, or of a leg of the vertex, or of a straight wire below the vertex. -/
theorem ins_cases_of_vertices_eq (hv : D.vertices = {v}) {x : ℝ × S.Obj × ℤ} (hx : x ∈ D.ins) :
    D.AboveIn v x ∨ D.LegIn v x ∨ D.BelowIn v x := by
  have h0 := left_lt_of_vertices_eq hv
  obtain ⟨e, he, hends, hl⟩ := D.ins_edge x hx
  rcases edge_cases_of_vertices_eq hv he with ⟨α, β, heq⟩ | ⟨α, heq⟩ | ⟨β, heq⟩
  · rw [heq, mkEdge_endsAt_iff] at hends
    rcases hends with h | h
    · have hα : α = x.1 := (Prod.mk.inj h).2
      rw [heq, hl, hα] at he
      have hT : D.IsThrough x (β, x.2) := ⟨rfl, he⟩
      rcases lt_or_gt_of_ne (through_ne_of_vertices_eq hv he) with h1 | h1
      · exact Or.inl ⟨(β, x.2), hT, h1⟩
      · exact Or.inr (Or.inr ⟨(β, x.2), hT, h1⟩)
    · exact absurd (Prod.mk.inj h).1 (ne_of_gt D.left_lt_right)
  · rw [heq, mkEdge_endsAt_iff] at hends
    rcases hends with h | h
    · have hα : α = x.1 := (Prod.mk.inj h).2
      rw [heq, hl, hα] at he
      exact Or.inr (Or.inl he)
    · exact absurd (congrArg Prod.fst h) (ne_of_gt h0)
  · rw [heq, mkEdge_endsAt_iff] at hends
    rcases hends with h | h
    · exact absurd (congrArg Prod.fst h) (ne_of_gt h0)
    · exact absurd (Prod.mk.inj h).1 (ne_of_gt D.left_lt_right)

/-- In a diagram with one interior vertex every output is the right end of a straight wire above
the vertex, or of a leg of the vertex, or of a straight wire below the vertex. -/
theorem outs_cases_of_vertices_eq (hv : D.vertices = {v}) {y : ℝ × S.Obj × ℤ} (hy : y ∈ D.outs) :
    D.AboveOut v y ∨ D.LegOut v y ∨ D.BelowOut v y := by
  have h1 := lt_right_of_vertices_eq hv
  obtain ⟨e, he, hends, hl⟩ := D.outs_edge y hy
  rcases edge_cases_of_vertices_eq hv he with ⟨α, β, heq⟩ | ⟨α, heq⟩ | ⟨β, heq⟩
  · rw [heq, mkEdge_endsAt_iff] at hends
    rcases hends with h | h
    · exact absurd (Prod.mk.inj h).1 (ne_of_lt D.left_lt_right)
    · have hβ : β = y.1 := (Prod.mk.inj h).2
      rw [heq, hl, hβ] at he
      have hT : D.IsThrough (α, y.2) y := ⟨rfl, he⟩
      rcases lt_or_gt_of_ne (through_ne_of_vertices_eq hv he) with h2 | h2
      · exact Or.inl ⟨(α, y.2), hT, h2⟩
      · exact Or.inr (Or.inr ⟨(α, y.2), hT, h2⟩)
  · rw [heq, mkEdge_endsAt_iff] at hends
    rcases hends with h | h
    · exact absurd (Prod.mk.inj h).1 (ne_of_lt D.left_lt_right)
    · exact absurd (congrArg Prod.fst h) (ne_of_lt h1)
  · rw [heq, mkEdge_endsAt_iff] at hends
    rcases hends with h | h
    · exact absurd (congrArg Prod.fst h) (ne_of_lt h1)
    · have hβ : β = y.1 := (Prod.mk.inj h).2
      rw [heq, hl, hβ] at he
      exact Or.inr (Or.inl he)

/-- A straight wire above the vertex starts above every left leg of the vertex. -/
theorem AboveIn.lt_of_legIn (hv : D.vertices = {v}) {x x' : ℝ × S.Obj × ℤ}
    (h : D.AboveIn v x) (h' : D.LegIn v x') : x'.1 < x.1 := by
  have h0 : 0 < v.1 - D.left := sub_pos.2 (left_lt_of_vertices_eq hv)
  have h1 : 0 < D.right - v.1 := sub_pos.2 (lt_right_of_vertices_eq hv)
  have hlr : 0 < D.right - D.left := sub_pos.2 D.left_lt_right
  obtain ⟨y, hT, hup⟩ := h
  by_contra hx
  rw [not_lt] at hx
  rcases eq_or_lt_of_le hx with hx | hx
  · have h2 : mkEdge x'.2 (D.left, x.1) v ∈ D.edges := by rw [hx]; exact h'
    have h3 := (D.eq_of_mkEdge_left hT.2 h2).2
    exact absurd (congrArg Prod.fst h3) (ne_of_gt (lt_right_of_vertices_eq hv))
  · refine D.not_cross_of_orient hT.2 h' ?_ ?_
    · have hA : orient (D.left, x.1) (D.right, y.1) (D.left, x'.1) =
          (D.right - D.left) * (x'.1 - x.1) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x.1) (D.right, y.1) v =
          v.2 * (D.right - D.left) - (x.1 * (D.right - v.1) + y.1 * (v.1 - D.left)) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      exact mul_neg_of_pos_of_neg (mul_pos hlr (by linarith)) (by linarith)
    · have hA : orient (D.left, x'.1) v (D.left, x.1) = (v.1 - D.left) * (x.1 - x'.1) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x'.1) v (D.right, y.1) =
          x.1 * (D.right - v.1) + y.1 * (v.1 - D.left) - v.2 * (D.right - D.left) +
            (x'.1 - x.1) * (D.right - v.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      have := mul_pos (sub_pos.2 hx) h1
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 (by linarith)) (by linarith)

/-- Every left leg of the vertex starts above every straight wire below the vertex. -/
theorem LegIn.lt_of_belowIn (hv : D.vertices = {v}) {x x' : ℝ × S.Obj × ℤ}
    (h : D.LegIn v x) (h' : D.BelowIn v x') : x'.1 < x.1 := by
  have h0 : 0 < v.1 - D.left := sub_pos.2 (left_lt_of_vertices_eq hv)
  have h1 : 0 < D.right - v.1 := sub_pos.2 (lt_right_of_vertices_eq hv)
  have hlr : 0 < D.right - D.left := sub_pos.2 D.left_lt_right
  obtain ⟨y', hT, hdown⟩ := h'
  by_contra hx
  rw [not_lt] at hx
  rcases eq_or_lt_of_le hx with hx | hx
  · have h2 : mkEdge x.2 (D.left, x'.1) v ∈ D.edges := by rw [← hx]; exact h
    have h3 := (D.eq_of_mkEdge_left hT.2 h2).2
    exact absurd (congrArg Prod.fst h3) (ne_of_gt (lt_right_of_vertices_eq hv))
  · refine D.not_cross_of_orient hT.2 h ?_ ?_
    · have hA : orient (D.left, x'.1) (D.right, y'.1) (D.left, x.1) =
          (D.right - D.left) * (x.1 - x'.1) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x'.1) (D.right, y'.1) v =
          v.2 * (D.right - D.left) - (x'.1 * (D.right - v.1) + y'.1 * (v.1 - D.left)) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hlr (by linarith)) (by linarith)
    · have hA : orient (D.left, x.1) v (D.left, x'.1) = (v.1 - D.left) * (x'.1 - x.1) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x.1) v (D.right, y'.1) =
          x'.1 * (D.right - v.1) + y'.1 * (v.1 - D.left) - v.2 * (D.right - D.left) -
            (x'.1 - x.1) * (D.right - v.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      have := mul_pos (sub_pos.2 hx) h1
      exact mul_neg_of_pos_of_neg (mul_pos h0 (by linarith)) (by linarith)

/-- A straight wire above the vertex starts above every straight wire below the vertex. -/
theorem AboveIn.lt_of_belowIn (hv : D.vertices = {v}) {x x' : ℝ × S.Obj × ℤ}
    (h : D.AboveIn v x) (h' : D.BelowIn v x') : x'.1 < x.1 := by
  have h0 : 0 < v.1 - D.left := sub_pos.2 (left_lt_of_vertices_eq hv)
  have h1 : 0 < D.right - v.1 := sub_pos.2 (lt_right_of_vertices_eq hv)
  obtain ⟨y, hT, hup⟩ := h
  obtain ⟨y', hT', hdown⟩ := h'
  by_contra hx
  rw [not_lt] at hx
  rcases eq_or_lt_of_le hx with hx | hx
  · have h2 := hT'.2
    rw [← hx] at h2
    have h3 := (D.eq_of_mkEdge_left hT.2 h2).2
    have h4 : y.1 = y'.1 := (Prod.mk.inj h3).2
    rw [hx, h4] at hup
    exact lt_asymm hup hdown
  · have h2 := hT'.lt_of_lt hT hx
    have := mul_pos (sub_pos.2 hx) h1
    have := mul_pos (sub_pos.2 h2) h0
    linarith

/-- A straight wire above the vertex ends above every right leg of the vertex. -/
theorem AboveOut.lt_of_legOut (hv : D.vertices = {v}) {y y' : ℝ × S.Obj × ℤ}
    (h : D.AboveOut v y) (h' : D.LegOut v y') : y'.1 < y.1 := by
  have h0 : 0 < v.1 - D.left := sub_pos.2 (left_lt_of_vertices_eq hv)
  have h1 : 0 < D.right - v.1 := sub_pos.2 (lt_right_of_vertices_eq hv)
  have hlr : 0 < D.right - D.left := sub_pos.2 D.left_lt_right
  obtain ⟨x, hT, hup⟩ := h
  by_contra hy
  rw [not_lt] at hy
  rcases eq_or_lt_of_le hy with hy | hy
  · have h2 : mkEdge y'.2 v (D.right, y.1) ∈ D.edges := by rw [hy]; exact h'
    have h3 := (D.eq_of_mkEdge_right hT.2 h2).2
    exact absurd (congrArg Prod.fst h3) (ne_of_lt (left_lt_of_vertices_eq hv))
  · refine D.not_cross_of_orient hT.2 h' ?_ ?_
    · have hA : orient (D.left, x.1) (D.right, y.1) v =
          v.2 * (D.right - D.left) - (x.1 * (D.right - v.1) + y.1 * (v.1 - D.left)) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x.1) (D.right, y.1) (D.right, y'.1) =
          (D.right - D.left) * (y'.1 - y.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      exact mul_neg_of_neg_of_pos (by linarith) (mul_pos hlr (by linarith))
    · have hA : orient v (D.right, y'.1) (D.left, x.1) =
          x.1 * (D.right - v.1) + y.1 * (v.1 - D.left) - v.2 * (D.right - D.left) +
            (y'.1 - y.1) * (v.1 - D.left) := by
        unfold orient; dsimp only; ring
      have hB : orient v (D.right, y'.1) (D.right, y.1) = (D.right - v.1) * (y.1 - y'.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      have := mul_pos (sub_pos.2 hy) h0
      exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg h1 (by linarith))

/-- Every right leg of the vertex ends above every straight wire below the vertex. -/
theorem LegOut.lt_of_belowOut (hv : D.vertices = {v}) {y y' : ℝ × S.Obj × ℤ}
    (h : D.LegOut v y) (h' : D.BelowOut v y') : y'.1 < y.1 := by
  have h0 : 0 < v.1 - D.left := sub_pos.2 (left_lt_of_vertices_eq hv)
  have h1 : 0 < D.right - v.1 := sub_pos.2 (lt_right_of_vertices_eq hv)
  have hlr : 0 < D.right - D.left := sub_pos.2 D.left_lt_right
  obtain ⟨x', hT, hdown⟩ := h'
  by_contra hy
  rw [not_lt] at hy
  rcases eq_or_lt_of_le hy with hy | hy
  · have h2 : mkEdge y.2 v (D.right, y'.1) ∈ D.edges := by rw [← hy]; exact h
    have h3 := (D.eq_of_mkEdge_right hT.2 h2).2
    exact absurd (congrArg Prod.fst h3) (ne_of_lt (left_lt_of_vertices_eq hv))
  · refine D.not_cross_of_orient hT.2 h ?_ ?_
    · have hA : orient (D.left, x'.1) (D.right, y'.1) v =
          v.2 * (D.right - D.left) - (x'.1 * (D.right - v.1) + y'.1 * (v.1 - D.left)) := by
        unfold orient; dsimp only; ring
      have hB : orient (D.left, x'.1) (D.right, y'.1) (D.right, y.1) =
          (D.right - D.left) * (y.1 - y'.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hlr (by linarith))
    · have hA : orient v (D.right, y.1) (D.left, x'.1) =
          x'.1 * (D.right - v.1) + y'.1 * (v.1 - D.left) - v.2 * (D.right - D.left) -
            (y'.1 - y.1) * (v.1 - D.left) := by
        unfold orient; dsimp only; ring
      have hB : orient v (D.right, y.1) (D.right, y'.1) = (D.right - v.1) * (y'.1 - y.1) := by
        unfold orient; dsimp only; ring
      rw [hA, hB]
      have := mul_pos (sub_pos.2 hy) h0
      exact mul_neg_of_neg_of_pos (by linarith) (mul_pos h1 (by linarith))

/-- A straight wire above the vertex ends above every straight wire below the vertex. -/
theorem AboveOut.lt_of_belowOut (hv : D.vertices = {v}) {y y' : ℝ × S.Obj × ℤ}
    (h : D.AboveOut v y) (h' : D.BelowOut v y') : y'.1 < y.1 := by
  have h0 : 0 < v.1 - D.left := sub_pos.2 (left_lt_of_vertices_eq hv)
  have h1 : 0 < D.right - v.1 := sub_pos.2 (lt_right_of_vertices_eq hv)
  obtain ⟨x, hT, hup⟩ := h
  obtain ⟨x', hT', hdown⟩ := h'
  by_contra hy
  rw [not_lt] at hy
  rcases eq_or_lt_of_le hy with hy | hy
  · have h2 := hT'.2
    rw [← hy] at h2
    have h3 := (D.eq_of_mkEdge_right hT.2 h2).2
    have h4 : x.1 = x'.1 := (Prod.mk.inj h3).2
    rw [hy, h4] at hup
    exact lt_asymm hup hdown
  · have h2 := hT'.lt_of_lt' hT hy
    have := mul_pos (sub_pos.2 hy) h0
    have := mul_pos (sub_pos.2 h2) h1
    linarith

/-- In a diagram with one interior vertex the inputs are, from top to bottom: the left ends of
the straight wires above the vertex, the left ends of the legs of the vertex, the left ends of
the straight wires below the vertex. -/
theorem exists_ins_eq_of_vertices_eq (hv : D.vertices = {v}) :
    ∃ A L B : List (ℝ × S.Obj × ℤ), D.ins = A ++ (L ++ B) ∧ (∀ x, x ∈ A ↔ D.AboveIn v x) ∧
      (∀ x, x ∈ L ↔ D.LegIn v x) ∧ ∀ x, x ∈ B ↔ D.BelowIn v x := by
  obtain ⟨A, R, hAR, hA, hR⟩ := exists_append_of_pairwise_key (key := Prod.fst)
    (P := D.AboveIn v) D.ins_sorted (fun x _ y hy hPx hPy => by
      rcases ins_cases_of_vertices_eq hv hy with h | h | h
      · exact absurd h hPy
      · exact hPx.lt_of_legIn hv h
      · exact hPx.lt_of_belowIn hv h)
  have hs := D.ins_sorted
  rw [hAR] at hs
  have hmemR : ∀ x ∈ R, x ∈ D.ins := fun x hx => hAR ▸ List.mem_append_right A hx
  obtain ⟨L, B, hLB, hL, hB⟩ := exists_append_of_pairwise_key (key := Prod.fst)
    (P := D.LegIn v) (List.pairwise_append.1 hs).2.1 (fun x _ y hy hPx hPy => by
      rcases ins_cases_of_vertices_eq hv (hmemR y hy) with h | h | h
      · exact absurd h (hR y hy)
      · exact absurd h hPy
      · exact hPx.lt_of_belowIn hv h)
  have hB' : ∀ x ∈ B, D.BelowIn v x := by
    intro x hx
    have hxR : x ∈ R := hLB ▸ List.mem_append_right L hx
    rcases ins_cases_of_vertices_eq hv (hmemR x hxR) with h | h | h
    · exact absurd h (hR x hxR)
    · exact absurd h (hB x hx)
    · exact h
  have hmem : ∀ x ∈ D.ins, x ∈ A ∨ x ∈ L ∨ x ∈ B := by
    intro x hx
    rw [hAR, hLB, List.mem_append, List.mem_append] at hx
    exact hx
  refine ⟨A, L, B, by rw [hAR, hLB], fun x => ⟨hA x, fun h => ?_⟩, fun x => ⟨hL x, fun h => ?_⟩,
    fun x => ⟨hB' x, fun h => ?_⟩⟩
  · obtain ⟨y, hT, -⟩ := id h
    rcases hmem x hT.mem_ins with h1 | h1 | h1
    · exact h1
    · exact absurd (h.lt_of_legIn hv (hL x h1)) (lt_irrefl _)
    · exact absurd (h.lt_of_belowIn hv (hB' x h1)) (lt_irrefl _)
  · rcases hmem x (D.mem_ins_of_mkEdge h) with h1 | h1 | h1
    · exact absurd ((hA x h1).lt_of_legIn hv h) (lt_irrefl _)
    · exact h1
    · exact absurd (h.lt_of_belowIn hv (hB' x h1)) (lt_irrefl _)
  · obtain ⟨y, hT, -⟩ := id h
    rcases hmem x hT.mem_ins with h1 | h1 | h1
    · exact absurd ((hA x h1).lt_of_belowIn hv h) (lt_irrefl _)
    · exact absurd ((hL x h1).lt_of_belowIn hv h) (lt_irrefl _)
    · exact h1

/-- In a diagram with one interior vertex the outputs are, from top to bottom: the right ends of
the straight wires above the vertex, the right ends of the legs of the vertex, the right ends of
the straight wires below the vertex. -/
theorem exists_outs_eq_of_vertices_eq (hv : D.vertices = {v}) :
    ∃ A L B : List (ℝ × S.Obj × ℤ), D.outs = A ++ (L ++ B) ∧ (∀ y, y ∈ A ↔ D.AboveOut v y) ∧
      (∀ y, y ∈ L ↔ D.LegOut v y) ∧ ∀ y, y ∈ B ↔ D.BelowOut v y := by
  obtain ⟨A, R, hAR, hA, hR⟩ := exists_append_of_pairwise_key (key := Prod.fst)
    (P := D.AboveOut v) D.outs_sorted (fun x _ y hy hPx hPy => by
      rcases outs_cases_of_vertices_eq hv hy with h | h | h
      · exact absurd h hPy
      · exact hPx.lt_of_legOut hv h
      · exact hPx.lt_of_belowOut hv h)
  have hs := D.outs_sorted
  rw [hAR] at hs
  have hmemR : ∀ x ∈ R, x ∈ D.outs := fun x hx => hAR ▸ List.mem_append_right A hx
  obtain ⟨L, B, hLB, hL, hB⟩ := exists_append_of_pairwise_key (key := Prod.fst)
    (P := D.LegOut v) (List.pairwise_append.1 hs).2.1 (fun x _ y hy hPx hPy => by
      rcases outs_cases_of_vertices_eq hv (hmemR y hy) with h | h | h
      · exact absurd h (hR y hy)
      · exact absurd h hPy
      · exact hPx.lt_of_belowOut hv h)
  have hB' : ∀ x ∈ B, D.BelowOut v x := by
    intro x hx
    have hxR : x ∈ R := hLB ▸ List.mem_append_right L hx
    rcases outs_cases_of_vertices_eq hv (hmemR x hxR) with h | h | h
    · exact absurd h (hR x hxR)
    · exact absurd h (hB x hx)
    · exact h
  have hmem : ∀ x ∈ D.outs, x ∈ A ∨ x ∈ L ∨ x ∈ B := by
    intro x hx
    rw [hAR, hLB, List.mem_append, List.mem_append] at hx
    exact hx
  refine ⟨A, L, B, by rw [hAR, hLB], fun x => ⟨hA x, fun h => ?_⟩, fun x => ⟨hL x, fun h => ?_⟩,
    fun x => ⟨hB' x, fun h => ?_⟩⟩
  · obtain ⟨y, hT, -⟩ := id h
    rcases hmem x hT.mem_outs with h1 | h1 | h1
    · exact h1
    · exact absurd (h.lt_of_legOut hv (hL x h1)) (lt_irrefl _)
    · exact absurd (h.lt_of_belowOut hv (hB' x h1)) (lt_irrefl _)
  · rcases hmem x (D.mem_outs_of_mkEdge h) with h1 | h1 | h1
    · exact absurd ((hA x h1).lt_of_legOut hv h) (lt_irrefl _)
    · exact h1
    · exact absurd (h.lt_of_belowOut hv (hB' x h1)) (lt_irrefl _)
  · obtain ⟨y, hT, -⟩ := id h
    rcases hmem x hT.mem_outs with h1 | h1 | h1
    · exact absurd ((hA x h1).lt_of_belowOut hv h) (lt_irrefl _)
    · exact absurd ((hL x h1).lt_of_belowOut hv h) (lt_irrefl _)
    · exact h1

/-- Sorted lists of inputs and of outputs whose entries are the two ends of the same straight
wires correspond entry by entry. -/
theorem forall₂_isThrough {A A' : List (ℝ × S.Obj × ℤ)}
    (hA : A.Pairwise fun x y => y.1 < x.1) (hA' : A'.Pairwise fun x y => y.1 < x.1)
    (h₁ : ∀ x ∈ A, ∃ y ∈ A', D.IsThrough x y) (h₂ : ∀ y ∈ A', ∃ x ∈ A, D.IsThrough x y) :
    List.Forall₂ D.IsThrough A A' :=
  forall₂_of_pairwise_key (kβ := Prod.fst) (kγ := Prod.fst)
    (fun _ _ _ _ h h' hlt => h.lt_of_lt h' hlt)
    (fun _ _ _ h h' => congrArg Prod.fst (h.right_unique h'))
    (fun _ _ _ h h' => congrArg Prod.fst (h.left_unique h')) hA hA' h₁ h₂

/-- Two lists of inputs and of outputs that correspond entry by entry under `IsThrough` carry
the same labels. -/
theorem map_snd_eq_of_forall₂ {A A' : List (ℝ × S.Obj × ℤ)}
    (h : List.Forall₂ D.IsThrough A A') : A'.map Prod.snd = A.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.1]

/-! ### The node -/

/-- An entry of the fan of edges on the left of the vertex is a left leg of the vertex. -/
theorem legIn_of_fan (hv : D.vertices = {v}) {x : (ℝ × ℝ) × S.Obj × ℤ}
    (hx : 0 < (-1 : ℝ) * (x.1.1 - v.1))
    (h : ∃ e ∈ D.edges, e.Joins v x.1 ∧ e.label = x.2) :
    x.1.1 = D.left ∧ D.LegIn v (x.1.2, x.2) := by
  have h0 := left_lt_of_vertices_eq hv
  have h1 := lt_right_of_vertices_eq hv
  obtain ⟨e, he, hj, hl⟩ := h
  have hev : e.EndsAt v := hj.endsAt
  have hex : e.EndsAt x.1 := hj.elim (fun h => Or.inr h.2) fun h => Or.inl h.1
  rcases edge_cases_of_vertices_eq hv he with ⟨α, β, heq⟩ | ⟨α, heq⟩ | ⟨β, heq⟩
  · rw [heq, mkEdge_endsAt_iff] at hev
    rcases hev with h | h
    · exact absurd (congrArg Prod.fst h) (ne_of_lt h0)
    · exact absurd (congrArg Prod.fst h) (ne_of_gt h1)
  · rw [heq, mkEdge_endsAt_iff] at hex
    rcases hex with h | h
    · rw [heq, hl] at he
      have hα : α = x.1.2 := congrArg Prod.snd h
      rw [hα] at he
      exact ⟨(congrArg Prod.fst h).symm, he⟩
    · have := congrArg Prod.fst h
      linarith
  · rw [heq, mkEdge_endsAt_iff] at hex
    rcases hex with h | h
    · have := congrArg Prod.fst h
      linarith
    · have := congrArg Prod.fst h
      simp only at this
      linarith

/-- An entry of the fan of edges on the right of the vertex is a right leg of the vertex. -/
theorem legOut_of_fan (hv : D.vertices = {v}) {x : (ℝ × ℝ) × S.Obj × ℤ}
    (hx : 0 < (1 : ℝ) * (x.1.1 - v.1))
    (h : ∃ e ∈ D.edges, e.Joins v x.1 ∧ e.label = x.2) :
    x.1.1 = D.right ∧ D.LegOut v (x.1.2, x.2) := by
  have h0 := left_lt_of_vertices_eq hv
  have h1 := lt_right_of_vertices_eq hv
  obtain ⟨e, he, hj, hl⟩ := h
  have hev : e.EndsAt v := hj.endsAt
  have hex : e.EndsAt x.1 := hj.elim (fun h => Or.inr h.2) fun h => Or.inl h.1
  rcases edge_cases_of_vertices_eq hv he with ⟨α, β, heq⟩ | ⟨α, heq⟩ | ⟨β, heq⟩
  · rw [heq, mkEdge_endsAt_iff] at hev
    rcases hev with h | h
    · exact absurd (congrArg Prod.fst h) (ne_of_lt h0)
    · exact absurd (congrArg Prod.fst h) (ne_of_gt h1)
  · rw [heq, mkEdge_endsAt_iff] at hex
    rcases hex with h | h
    · have := congrArg Prod.fst h
      simp only at this
      linarith
    · have := congrArg Prod.fst h
      linarith
  · rw [heq, mkEdge_endsAt_iff] at hex
    rcases hex with h | h
    · have := congrArg Prod.fst h
      linarith
    · rw [heq, hl] at he
      have hβ : β = x.1.2 := congrArg Prod.snd h
      rw [hβ] at he
      exact ⟨(congrArg Prod.fst h).symm, he⟩

/-- Two lists of labelled heights that are sorted from top to bottom and have the same entries
are equal. -/
theorem eq_of_pairwise_of_mem_iff {β : Type*} {l₁ l₂ : List (ℝ × β)}
    (h₁ : l₁.Pairwise fun x y => y.1 < x.1) (h₂ : l₂.Pairwise fun x y => y.1 < x.1)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  have : Std.Antisymm (fun x y : ℝ × β => y.1 < x.1) :=
    ⟨fun _ _ h h' => absurd h (lt_asymm h')⟩
  have : Std.Irrefl (fun x y : ℝ × β => y.1 < x.1) := ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff h₁ h₂ h

/-- The labels of the left legs of the vertex, from top to bottom, are the labels of the fan of
edges on its left. -/
theorem map_snd_eq_of_isFan_left (hv : D.vertices = {v}) {ws : List (S.Obj × ℤ)}
    (hfan : IsFan D.edges v (-1) ws) {L : List (ℝ × S.Obj × ℤ)}
    (hL : L.Pairwise fun x y => y.1 < x.1) (hLm : ∀ x, x ∈ L ↔ D.LegIn v x) :
    L.map Prod.snd = ws := by
  have h0 := left_lt_of_vertices_eq hv
  obtain ⟨lf, h1, h2, h3, h4⟩ := hfan
  have hent : ∀ x ∈ lf, x.1.1 = D.left ∧ D.LegIn v (x.1.2, x.2) :=
    fun x hx => legIn_of_fan hv (h3 x hx).1 (h3 x hx).2
  have key : L = lf.map fun x => (x.1.2, x.2) := by
    refine eq_of_pairwise_of_mem_iff hL ?_ fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · rw [List.pairwise_map]
      refine h2.imp_of_mem ?_
      intro a b ha hb hab
      have ha1 := (hent a ha).1
      have hb1 := (hent b hb).1
      have hc : cross (a.1 - v) (b.1 - v) = (D.left - v.1) * (b.1.2 - a.1.2) := by
        unfold cross
        simp only [Prod.fst_sub, Prod.snd_sub, ha1, hb1]
        ring
      rw [hc] at hab
      show b.1.2 < a.1.2
      by_contra hba
      rw [not_lt] at hba
      have := mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 hba)
      linarith
    · have hleg := (hLm y).1 hy
      have hj : (mkEdge y.2 (D.left, y.1) v).Joins v (D.left, y.1) := (mkEdge_joins _ _ _).symm
      have := h4 _ hleg (D.left, y.1) hj (by simp only; linarith)
      rw [mkEdge_label] at this
      exact List.mem_map.2 ⟨_, this, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (hLm _).2 (hent x hx).2
  rw [key, List.map_map]
  exact h1

/-- The labels of the right legs of the vertex, from top to bottom, are the labels of the fan
of edges on its right. -/
theorem map_snd_eq_of_isFan_right (hv : D.vertices = {v}) {ws : List (S.Obj × ℤ)}
    (hfan : IsFan D.edges v 1 ws) {R : List (ℝ × S.Obj × ℤ)}
    (hR : R.Pairwise fun x y => y.1 < x.1) (hRm : ∀ y, y ∈ R ↔ D.LegOut v y) :
    R.map Prod.snd = ws := by
  have h0 := lt_right_of_vertices_eq hv
  obtain ⟨lf, h1, h2, h3, h4⟩ := hfan
  have hent : ∀ x ∈ lf, x.1.1 = D.right ∧ D.LegOut v (x.1.2, x.2) :=
    fun x hx => legOut_of_fan hv (h3 x hx).1 (h3 x hx).2
  have key : R = lf.map fun x => (x.1.2, x.2) := by
    refine eq_of_pairwise_of_mem_iff hR ?_ fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · rw [List.pairwise_map]
      refine h2.imp_of_mem ?_
      intro a b ha hb hab
      have ha1 := (hent a ha).1
      have hb1 := (hent b hb).1
      have hc : cross (a.1 - v) (b.1 - v) = (D.right - v.1) * (b.1.2 - a.1.2) := by
        unfold cross
        simp only [Prod.fst_sub, Prod.snd_sub, ha1, hb1]
        ring
      rw [hc] at hab
      show b.1.2 < a.1.2
      by_contra hba
      rw [not_lt] at hba
      have := mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 hba)
      linarith
    · have hleg := (hRm y).1 hy
      have hj : (mkEdge y.2 v (D.right, y.1)).Joins v (D.right, y.1) := mkEdge_joins _ _ _
      have := h4 _ hleg (D.right, y.1) hj (by simp only; linarith)
      rw [mkEdge_label] at this
      exact List.mem_map.2 ⟨_, this, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (hRm _).2 (hent x hx).2
  rw [key, List.map_map]
  exact h1

/-- In a diagram whose one interior vertex is not a box, exactly one edge arrives at the vertex
and exactly one leaves it; they carry the same object variable and their winding numbers differ
as the turn at the vertex requires. -/
theorem exists_in_out_of_vertices_eq (hv : D.vertices = {v}) (hbox : v ∉ D.boxes.map Prod.fst) :
    ∃ e₁ ∈ D.edges, ∃ e₂ ∈ D.edges, e₁.tgt = v ∧ e₂.src = v ∧ e₂.obj = e₁.obj ∧
      Turn (e₁.tgt - e₁.src) e₁.num (e₂.tgt - e₂.src) e₂.num ∧
      ∀ e ∈ D.edges, e.EndsAt v → e = e₁ ∨ e = e₂ := by
  have h0 := left_lt_of_vertices_eq hv
  have h1 := lt_right_of_vertices_eq hv
  have key : ∀ e₁ ∈ D.edges, e₁.tgt = v → ∃ e₁ ∈ D.edges, ∃ e₂ ∈ D.edges, e₁.tgt = v ∧
      e₂.src = v ∧ e₂.obj = e₁.obj ∧ Turn (e₁.tgt - e₁.src) e₁.num (e₂.tgt - e₂.src) e₂.num ∧
      ∀ e ∈ D.edges, e.EndsAt v → e = e₁ ∨ e = e₂ := by
    intro e₁ he₁ ht
    obtain ⟨e₂, he₂, hs, hobj, hturn⟩ :=
      D.joint_tgt e₁ he₁ (ht ▸ h0) (ht ▸ h1) (ht ▸ hbox)
    refine ⟨e₁, he₁, e₂, he₂, ht, hs.trans ht, hobj, hturn, fun e he hev => ?_⟩
    rcases hev with h | h
    · exact Or.inr (D.src_inj e he e₂ he₂ (h.trans (hs.trans ht).symm) (h ▸ hbox))
    · exact Or.inl (D.tgt_inj e he e₁ he₁ (h.trans ht.symm) (h ▸ hbox))
  have hmem : v ∈ D.vertices := by rw [hv]; exact Set.mem_singleton v
  rcases hmem.2.2 with ⟨e, he, h | h⟩ | hb
  · obtain ⟨e', he', ht'⟩ := D.joint_src e he (h ▸ h0) (h ▸ h1) (h ▸ hbox)
    exact key e' he' (ht'.trans h)
  · exact key e he h
  · exact absurd hb hbox

/-- An edge of a diagram whose source lies to the left of its target, in terms of `mkEdge`. -/
theorem eq_mkEdge_of_src_lt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) {p q : ℝ × ℝ}
    (hp : e.src = p) (hq : e.tgt = q) (hpq : p.1 < q.1) :
    e = mkEdge e.label p q ∧ Even e.num := by
  have hev : Even e.num := D.even_num_of_src_lt_tgt he (by rw [hp, hq]; exact hpq)
  have h := mkEdge_of_even e.label p q (show Even e.label.2 from hev)
  rw [h, ← hp, ← hq]
  exact ⟨rfl, hev⟩

/-- An edge of a diagram whose target lies to the left of its source, in terms of `mkEdge`. -/
theorem eq_mkEdge_of_tgt_lt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges) {p q : ℝ × ℝ}
    (hp : e.tgt = p) (hq : e.src = q) (hpq : p.1 < q.1) :
    e = mkEdge e.label p q ∧ Odd e.num := by
  have hodd : Odd e.num := D.odd_num_of_tgt_lt_src he (by rw [hp, hq]; exact hpq)
  have h := mkEdge_of_not_even e.label p q
    (show ¬Even e.label.2 from Int.not_even_iff_odd.2 hodd)
  rw [h, ← hp, ← hq]
  exact ⟨rfl, hodd⟩

/-- The node of a diagram with one interior vertex: the vertex is a box with the labels of the
wires of its domain on its left legs and of its codomain on its right legs, or the turning point
of a cap or of a cup, or a bend of one wire. -/
theorem exists_kind_of_vertices_eq (hv : D.vertices = {v}) {L R : List (ℝ × S.Obj × ℤ)}
    (hL : L.Pairwise fun x y => y.1 < x.1) (hR : R.Pairwise fun x y => y.1 < x.1)
    (hLm : ∀ x, x ∈ L ↔ D.LegIn v x) (hRm : ∀ y, y ∈ R ↔ D.LegOut v y) :
    ∃ k : Kind S, k.dom = L.map Prod.snd ∧ k.cod = R.map Prod.snd ∧
      ∀ b, b ∈ D.boxes ↔ b ∈ k.boxes v := by
  have h0 := left_lt_of_vertices_eq hv
  have h1 := lt_right_of_vertices_eq hv
  by_cases hbox : v ∈ D.boxes.map Prod.fst
  · obtain ⟨b, hb, hbv⟩ := List.mem_map.1 hbox
    have hfanL := D.box_dom b hb
    have hfanR := D.box_cod b hb
    rw [hbv] at hfanL hfanR
    refine ⟨.gen (.box b.2), (map_snd_eq_of_isFan_left hv hfanL hL hLm).symm,
      (map_snd_eq_of_isFan_right hv hfanR hR hRm).symm, fun b' => ?_⟩
    show b' ∈ D.boxes ↔ b' ∈ [(v, b.2)]
    rw [List.mem_singleton]
    constructor
    · intro hb'
      have h2 : b'.1 ∈ D.vertices := D.box_mem_vertices hb'
      rw [hv] at h2
      have h3 : b' = b :=
        List.inj_on_of_nodup_map D.boxes_nodup hb' hb (h2.trans hbv.symm)
      rw [h3, ← hbv]
    · rintro rfl
      rw [← hbv]
      exact hb
  · have hnb : ∀ b, b ∉ D.boxes := by
      intro b hb
      have h2 : b.1 ∈ D.vertices := D.box_mem_vertices hb
      rw [hv] at h2
      exact hbox (h2 ▸ List.mem_map_of_mem hb)
    obtain ⟨e₁, he₁, e₂, he₂, ht₁, hs₂, hobj, hturn, hall⟩ :=
      exists_in_out_of_vertices_eq hv hbox
    have hLeg : ∀ x, D.LegIn v x →
        mkEdge x.2 (D.left, x.1) v = e₁ ∨ mkEdge x.2 (D.left, x.1) v = e₂ :=
      fun x hx => hall _ hx ((mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl))
    have hLegO : ∀ y, D.LegOut v y →
        mkEdge y.2 v (D.right, y.1) = e₁ ∨ mkEdge y.2 v (D.right, y.1) = e₂ :=
      fun y hy => hall _ hy ((mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl))
    -- normal forms of the two edges
    have hll : ∀ {x : ℝ × S.Obj × ℤ} {w : S.Obj × ℤ} {α : ℝ},
        mkEdge x.2 (D.left, x.1) v = mkEdge w (D.left, α) v → x = (α, w) := by
      intro x w α h
      obtain ⟨h2, h3, -⟩ := mkEdge_injective h
      exact Prod.ext (Prod.mk.inj h3).2 h2
    have hlr : ∀ {x : ℝ × S.Obj × ℤ} {w : S.Obj × ℤ} {β : ℝ},
        mkEdge x.2 (D.left, x.1) v = mkEdge w v (D.right, β) → False := by
      intro x w β h
      obtain ⟨-, h3, -⟩ := mkEdge_injective h
      exact absurd (congrArg Prod.fst h3) (ne_of_lt h0)
    have hrr : ∀ {y : ℝ × S.Obj × ℤ} {w : S.Obj × ℤ} {β : ℝ},
        mkEdge y.2 v (D.right, y.1) = mkEdge w v (D.right, β) → y = (β, w) := by
      intro y w β h
      obtain ⟨h2, -, h3⟩ := mkEdge_injective h
      exact Prod.ext (Prod.mk.inj h3).2 h2
    have hrl : ∀ {y : ℝ × S.Obj × ℤ} {w : S.Obj × ℤ} {α : ℝ},
        mkEdge y.2 v (D.right, y.1) = mkEdge w (D.left, α) v → False := by
      intro y w α h
      obtain ⟨-, h3, -⟩ := mkEdge_injective h
      exact absurd (congrArg Prod.fst h3) (ne_of_gt h0)
    have hne₁ : e₁.src ≠ v := fun h => D.edge_ne e₁ he₁ (h.trans ht₁.symm)
    have hne₂ : e₂.tgt ≠ v := fun h => D.edge_ne e₂ he₂ (hs₂.trans h.symm)
    have hobj' : e₂.label.1 = e₁.label.1 := hobj
    rcases endsAt_cases_of_vertices_eq hv he₁ (Or.inl rfl) with hs₁ | hs₁ | hs₁
    · -- the arriving edge comes from the left side
      obtain ⟨hf₁, hev₁⟩ := D.eq_mkEdge_of_src_lt he₁ (p := (D.left, e₁.src.2)) (q := v)
        (Prod.ext hs₁ rfl) ht₁ h0
      rcases endsAt_cases_of_vertices_eq hv he₂ (Or.inr rfl) with ht₂ | ht₂ | ht₂
      · -- a cap: both legs on the left
        obtain ⟨hf₂, hodd₂⟩ := D.eq_mkEdge_of_tgt_lt he₂ (p := (D.left, e₂.tgt.2)) (q := v)
          (Prod.ext ht₂ rfl) hs₂ h0
        have hLmem : ∀ x, x ∈ L ↔ x = (e₁.src.2, e₁.label) ∨ x = (e₂.tgt.2, e₂.label) := by
          intro x
          rw [hLm]
          constructor
          · intro hx
            rcases hLeg x hx with h | h
            · exact Or.inl (hll (h.trans hf₁))
            · exact Or.inr (hll (h.trans hf₂))
          · rintro (rfl | rfl)
            · show mkEdge e₁.label (D.left, e₁.src.2) v ∈ D.edges
              rw [← hf₁]
              exact he₁
            · show mkEdge e₂.label (D.left, e₂.tgt.2) v ∈ D.edges
              rw [← hf₂]
              exact he₂
        have hRnil : R = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
          rcases hLegO y ((hRm y).1 hy) with h | h
          · exact hrl (h.trans hf₁)
          · exact hrl (h.trans hf₂)
        have hc : cross (e₁.tgt - e₁.src) (e₂.tgt - e₂.src) =
            (v.1 - D.left) * (e₂.tgt.2 - e₁.src.2) := by
          unfold cross
          simp only [Prod.fst_sub, Prod.snd_sub, ht₁, hs₂, hs₁, ht₂]
          ring
        unfold Turn at hturn
        rw [hc] at hturn
        rcases hturn with h | ⟨hn, hpos⟩ | ⟨hn, hneg⟩
        · exact absurd (h ▸ hodd₂) (Int.not_odd_iff_even.2 hev₁)
        · have hlt : e₁.src.2 < e₂.tgt.2 := by
            by_contra hle
            rw [not_lt] at hle
            have := mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 hle)
            linarith
          have hLeq : L = [(e₂.tgt.2, e₂.label), (e₁.src.2, e₁.label)] := by
            refine eq_of_pairwise_of_mem_iff hL ?_ fun x => ?_
            · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
                false_imp_iff, implies_true, List.Pairwise.nil, and_true]
              exact hlt
            · rw [hLmem, List.mem_cons, List.mem_singleton, or_comm]
          refine ⟨.gen (.cap e₁.label), ?_, ?_, fun b => ?_⟩
          · rw [hLeq]
            show [(e₁.label.1, e₁.label.2 + 1), e₁.label] = [e₂.label, e₁.label]
            rw [show e₂.label = (e₁.label.1, e₁.label.2 + 1) from Prod.ext hobj' hn]
          · rw [hRnil]
            rfl
          · exact ⟨fun hb => absurd hb (hnb b), fun hb => absurd hb List.not_mem_nil⟩
        · have hlt : e₂.tgt.2 < e₁.src.2 := by
            by_contra hle
            rw [not_lt] at hle
            have := mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 hle)
            linarith
          have hLeq : L = [(e₁.src.2, e₁.label), (e₂.tgt.2, e₂.label)] := by
            refine eq_of_pairwise_of_mem_iff hL ?_ fun x => ?_
            · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
                false_imp_iff, implies_true, List.Pairwise.nil, and_true]
              exact hlt
            · rw [hLmem, List.mem_cons, List.mem_singleton]
          refine ⟨.gen (.cap e₂.label), ?_, ?_, fun b => ?_⟩
          · rw [hLeq]
            show [(e₂.label.1, e₂.label.2 + 1), e₂.label] = [e₁.label, e₂.label]
            rw [show e₁.label = (e₂.label.1, e₂.label.2 + 1) from
              Prod.ext hobj'.symm (by show e₁.num = e₂.num + 1; rw [hn]; ring)]
          · rw [hRnil]
            rfl
          · exact ⟨fun hb => absurd hb (hnb b), fun hb => absurd hb List.not_mem_nil⟩
      · -- a bend: from the left side to the right side
        obtain ⟨hf₂, hev₂⟩ := D.eq_mkEdge_of_src_lt he₂ (p := v) (q := (D.right, e₂.tgt.2))
          hs₂ (Prod.ext ht₂ rfl) h1
        have hnum : e₂.num = e₁.num := by
          rcases hturn with h | ⟨hn, -⟩ | ⟨hn, -⟩
          · exact h
          · exact absurd hev₂ (by rw [hn]; exact Int.not_even_iff_odd.2 hev₁.add_one)
          · exact absurd hev₂ (by rw [hn]; exact Int.not_even_iff_odd.2 (hev₁.sub_odd odd_one))
        have hlab : e₂.label = e₁.label := Prod.ext hobj' hnum
        have hLeq : L = [(e₁.src.2, e₁.label)] := by
          refine eq_of_pairwise_of_mem_iff hL (List.pairwise_singleton _ _) fun x => ?_
          rw [hLm, List.mem_singleton]
          constructor
          · intro hx
            rcases hLeg x hx with h | h
            · exact hll (h.trans hf₁)
            · exact (hlr (h.trans hf₂)).elim
          · rintro rfl
            show mkEdge e₁.label (D.left, e₁.src.2) v ∈ D.edges
            rw [← hf₁]
            exact he₁
        have hReq : R = [(e₂.tgt.2, e₂.label)] := by
          refine eq_of_pairwise_of_mem_iff hR (List.pairwise_singleton _ _) fun y => ?_
          rw [hRm, List.mem_singleton]
          constructor
          · intro hy
            rcases hLegO y hy with h | h
            · exact (hrl (h.trans hf₁)).elim
            · exact hrr (h.trans hf₂)
          · rintro rfl
            show mkEdge e₂.label v (D.right, e₂.tgt.2) ∈ D.edges
            rw [← hf₂]
            exact he₂
        refine ⟨.bend e₁.label, ?_, ?_, fun b => ?_⟩
        · rw [hLeq]
          rfl
        · rw [hReq, hlab]
          rfl
        · exact ⟨fun hb => absurd hb (hnb b), fun hb => absurd hb List.not_mem_nil⟩
      · exact absurd ht₂ hne₂
    · -- the arriving edge comes from the right side
      obtain ⟨hf₁, hodd₁⟩ := D.eq_mkEdge_of_tgt_lt he₁ (p := v) (q := (D.right, e₁.src.2))
        ht₁ (Prod.ext hs₁ rfl) h1
      rcases endsAt_cases_of_vertices_eq hv he₂ (Or.inr rfl) with ht₂ | ht₂ | ht₂
      · -- a bend: from the right side to the left side
        obtain ⟨hf₂, hodd₂⟩ := D.eq_mkEdge_of_tgt_lt he₂ (p := (D.left, e₂.tgt.2)) (q := v)
          (Prod.ext ht₂ rfl) hs₂ h0
        have hnum : e₂.num = e₁.num := by
          rcases hturn with h | ⟨hn, -⟩ | ⟨hn, -⟩
          · exact h
          · exact absurd hodd₂ (by rw [hn]; exact Int.not_odd_iff_even.2 hodd₁.add_one)
          · exact absurd hodd₂ (by rw [hn]; exact Int.not_odd_iff_even.2 (hodd₁.sub_odd odd_one))
        have hlab : e₂.label = e₁.label := Prod.ext hobj' hnum
        have hLeq : L = [(e₂.tgt.2, e₂.label)] := by
          refine eq_of_pairwise_of_mem_iff hL (List.pairwise_singleton _ _) fun x => ?_
          rw [hLm, List.mem_singleton]
          constructor
          · intro hx
            rcases hLeg x hx with h | h
            · exact (hlr (h.trans hf₁)).elim
            · exact hll (h.trans hf₂)
          · rintro rfl
            show mkEdge e₂.label (D.left, e₂.tgt.2) v ∈ D.edges
            rw [← hf₂]
            exact he₂
        have hReq : R = [(e₁.src.2, e₁.label)] := by
          refine eq_of_pairwise_of_mem_iff hR (List.pairwise_singleton _ _) fun y => ?_
          rw [hRm, List.mem_singleton]
          constructor
          · intro hy
            rcases hLegO y hy with h | h
            · exact hrr (h.trans hf₁)
            · exact (hrl (h.trans hf₂)).elim
          · rintro rfl
            show mkEdge e₁.label v (D.right, e₁.src.2) ∈ D.edges
            rw [← hf₁]
            exact he₁
        refine ⟨.bend e₁.label, ?_, ?_, fun b => ?_⟩
        · rw [hLeq, hlab]
          rfl
        · rw [hReq]
          rfl
        · exact ⟨fun hb => absurd hb (hnb b), fun hb => absurd hb List.not_mem_nil⟩
      · -- a cup: both legs on the right
        obtain ⟨hf₂, hev₂⟩ := D.eq_mkEdge_of_src_lt he₂ (p := v) (q := (D.right, e₂.tgt.2))
          hs₂ (Prod.ext ht₂ rfl) h1
        have hRmem : ∀ y, y ∈ R ↔ y = (e₁.src.2, e₁.label) ∨ y = (e₂.tgt.2, e₂.label) := by
          intro y
          rw [hRm]
          constructor
          · intro hy
            rcases hLegO y hy with h | h
            · exact Or.inl (hrr (h.trans hf₁))
            · exact Or.inr (hrr (h.trans hf₂))
          · rintro (rfl | rfl)
            · show mkEdge e₁.label v (D.right, e₁.src.2) ∈ D.edges
              rw [← hf₁]
              exact he₁
            · show mkEdge e₂.label v (D.right, e₂.tgt.2) ∈ D.edges
              rw [← hf₂]
              exact he₂
        have hLnil : L = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
          rcases hLeg x ((hLm x).1 hx) with h | h
          · exact hlr (h.trans hf₁)
          · exact hlr (h.trans hf₂)
        have hc : cross (e₁.tgt - e₁.src) (e₂.tgt - e₂.src) =
            (D.right - v.1) * (e₁.src.2 - e₂.tgt.2) := by
          unfold cross
          simp only [Prod.fst_sub, Prod.snd_sub, ht₁, hs₂, hs₁, ht₂]
          ring
        unfold Turn at hturn
        rw [hc] at hturn
        rcases hturn with h | ⟨hn, hpos⟩ | ⟨hn, hneg⟩
        · exact absurd (h ▸ hev₂) (Int.not_even_iff_odd.2 hodd₁)
        · have hlt : e₂.tgt.2 < e₁.src.2 := by
            by_contra hle
            rw [not_lt] at hle
            have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hle)
            linarith
          have hReq : R = [(e₁.src.2, e₁.label), (e₂.tgt.2, e₂.label)] := by
            refine eq_of_pairwise_of_mem_iff hR ?_ fun y => ?_
            · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
                false_imp_iff, implies_true, List.Pairwise.nil, and_true]
              exact hlt
            · rw [hRmem, List.mem_cons, List.mem_singleton]
          refine ⟨.gen (.cup e₁.label), ?_, ?_, fun b => ?_⟩
          · rw [hLnil]
            rfl
          · rw [hReq]
            show [e₁.label, (e₁.label.1, e₁.label.2 + 1)] = [e₁.label, e₂.label]
            rw [show e₂.label = (e₁.label.1, e₁.label.2 + 1) from Prod.ext hobj' hn]
          · exact ⟨fun hb => absurd hb (hnb b), fun hb => absurd hb List.not_mem_nil⟩
        · have hlt : e₁.src.2 < e₂.tgt.2 := by
            by_contra hle
            rw [not_lt] at hle
            have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hle)
            linarith
          have hReq : R = [(e₂.tgt.2, e₂.label), (e₁.src.2, e₁.label)] := by
            refine eq_of_pairwise_of_mem_iff hR ?_ fun y => ?_
            · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
                false_imp_iff, implies_true, List.Pairwise.nil, and_true]
              exact hlt
            · rw [hRmem, List.mem_cons, List.mem_singleton, or_comm]
          refine ⟨.gen (.cup e₂.label), ?_, ?_, fun b => ?_⟩
          · rw [hLnil]
            rfl
          · rw [hReq]
            show [e₂.label, (e₂.label.1, e₂.label.2 + 1)] = [e₂.label, e₁.label]
            rw [show e₁.label = (e₂.label.1, e₂.label.2 + 1) from
              Prod.ext hobj'.symm (by show e₁.num = e₂.num + 1; rw [hn]; ring)]
          · exact ⟨fun hb => absurd hb (hnb b), fun hb => absurd hb List.not_mem_nil⟩
      · exact absurd ht₂ hne₂
    · exact absurd hs₁ hne₁

/-! ### The slab -/

/-- A diagram with exactly one interior vertex shows the same picture as a slab: its node is the
vertex, the straight wires of the diagram that pass above the vertex lie above the node, those
that pass below the vertex lie below it, and the inputs and outputs keep their heights. -/
theorem exists_tslab_of_vertices_eq_singleton (D : Diagram S) (v : ℝ × ℝ)
    (h : D.vertices = {v}) :
    ∃ (l : List (S.Obj × ℤ)) (k : Kind S) (r : List (S.Obj × ℤ)) (a b : ℕ → ℝ),
      TSlabOK D.left v.1 D.right l k r a b v.2 ∧
        D.SamePicture (tslab D.left v.1 D.right l k r a b v.2) := by
  have h0 := left_lt_of_vertices_eq h
  have h1 := lt_right_of_vertices_eq h
  obtain ⟨a, ha, hadec⟩ := exists_eq_hts D.ins D.ins_sorted
  obtain ⟨b, hb, hbdec⟩ := exists_eq_hts D.outs D.outs_sorted
  obtain ⟨A, L, B, hins, hA, hL, hB⟩ := exists_ins_eq_of_vertices_eq h
  obtain ⟨A', R, B', houts, hA', hR, hB'⟩ := exists_outs_eq_of_vertices_eq h
  have hsI := D.ins_sorted
  have hsO := D.outs_sorted
  rw [hins] at hsI
  rw [houts] at hsO
  obtain ⟨hAs, hLBs, -⟩ := List.pairwise_append.1 hsI
  obtain ⟨hLs, hBs, -⟩ := List.pairwise_append.1 hLBs
  obtain ⟨hA's, hRBs, -⟩ := List.pairwise_append.1 hsO
  obtain ⟨hRs, hB's, -⟩ := List.pairwise_append.1 hRBs
  have hAA' : List.Forall₂ D.IsThrough A A' := forall₂_isThrough hAs hA's
    (fun x hx => by
      obtain ⟨y, hT, hlt⟩ := (hA x).1 hx
      exact ⟨y, (hA' y).2 ⟨x, hT, hlt⟩, hT⟩)
    (fun y hy => by
      obtain ⟨x, hT, hlt⟩ := (hA' y).1 hy
      exact ⟨x, (hA x).2 ⟨y, hT, hlt⟩, hT⟩)
  have hBB' : List.Forall₂ D.IsThrough B B' := forall₂_isThrough hBs hB's
    (fun x hx => by
      obtain ⟨y, hT, hlt⟩ := (hB x).1 hx
      exact ⟨y, (hB' y).2 ⟨x, hT, hlt⟩, hT⟩)
    (fun y hy => by
      obtain ⟨x, hT, hlt⟩ := (hB' y).1 hy
      exact ⟨x, (hB x).2 ⟨y, hT, hlt⟩, hT⟩)
  obtain ⟨k, hkd, hkc, hkb⟩ := exists_kind_of_vertices_eq h hLs hRs hL hR
  obtain ⟨l, hl⟩ : ∃ l, l = A.map Prod.snd := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = B.map Prod.snd := ⟨_, rfl⟩
  have hIl : D.ins.map Prod.snd = l ++ (k.dom ++ r) := by
    rw [hins, List.map_append, List.map_append, hkd, hl, hr]
  have hOl : D.outs.map Prod.snd = l ++ (k.cod ++ r) := by
    rw [houts, List.map_append, List.map_append, hkc, hl, hr, map_snd_eq_of_forall₂ hAA',
      map_snd_eq_of_forall₂ hBB']
  rw [hIl] at ha
  rw [hOl] at hb
  -- the three blocks of the inputs and of the outputs, as labels at heights
  have hsplitI : A ++ (L ++ B) = hts l a ++ (hts k.dom (fun i => a (i + l.length)) ++
      hts r fun i => a (i + (l.length + k.dom.length))) := by
    rw [← hins, ha, hts_append, hts_append]
    refine congrArg (hts l a ++ ·) (congrArg (hts k.dom (fun i => a (i + l.length)) ++ ·) ?_)
    refine hts_eq_hts_iff.2 fun i _ => ?_
    show a (i + k.dom.length + l.length) = a (i + (l.length + k.dom.length))
    congr 1
    omega
  have hsplitO : A' ++ (R ++ B') = hts l b ++ (hts k.cod (fun i => b (i + l.length)) ++
      hts r fun i => b (i + (l.length + k.cod.length))) := by
    rw [← houts, hb, hts_append, hts_append]
    refine congrArg (hts l b ++ ·) (congrArg (hts k.cod (fun i => b (i + l.length)) ++ ·) ?_)
    refine hts_eq_hts_iff.2 fun i _ => ?_
    show b (i + k.cod.length + l.length) = b (i + (l.length + k.cod.length))
    congr 1
    omega
  obtain ⟨hAeq, hLBeq⟩ := List.append_inj hsplitI (by rw [hts_length, hl, List.length_map])
  obtain ⟨hLeq, hBeq⟩ := List.append_inj hLBeq (by rw [hts_length, hkd, List.length_map])
  obtain ⟨hA'eq, hRBeq⟩ := List.append_inj hsplitO
    (by rw [hts_length, hl, List.length_map]; exact hAA'.length_eq.symm)
  obtain ⟨hReq, hB'eq⟩ := List.append_inj hRBeq (by rw [hts_length, hkc, List.length_map])
  rw [hAeq, hA'eq] at hAA'
  rw [hBeq, hB'eq] at hBB'
  have hTA : ∀ i (hi : i < l.length), D.IsThrough (a i, l[i]) (b i, l[i]) := forall₂_hts hAA'
  have hTB : ∀ i (hi : i < r.length), D.IsThrough (a (i + (l.length + k.dom.length)), r[i])
      (b (i + (l.length + k.cod.length)), r[i]) := forall₂_hts hBB'
  have hmemA : ∀ i (hi : i < l.length), (a i, l[i]) ∈ A := fun i hi => by
    rw [hAeq]
    exact mem_hts.2 ⟨i, hi, rfl⟩
  have hmemB : ∀ i (hi : i < r.length), (a (i + (l.length + k.dom.length)), r[i]) ∈ B :=
    fun i hi => by
      rw [hBeq]
      exact mem_hts.2 ⟨i, hi, rfl⟩
  have hmemL : ∀ i (hi : i < k.dom.length), (a (i + l.length), k.dom[i]) ∈ L := fun i hi => by
    rw [hLeq]
    exact mem_hts.2 ⟨i, hi, rfl⟩
  have hmemR : ∀ i (hi : i < k.cod.length), (b (i + l.length), k.cod[i]) ∈ R := fun i hi => by
    rw [hReq]
    exact mem_hts.2 ⟨i, hi, rfl⟩
  have hlenI : D.ins.length = l.length + k.dom.length + r.length := by
    rw [ha, hts_length, List.length_append, List.length_append, Nat.add_assoc]
  have hlenO : D.outs.length = l.length + k.cod.length + r.length := by
    rw [hb, hts_length, List.length_append, List.length_append, Nat.add_assoc]
  have hOK : TSlabOK D.left v.1 D.right l k r a b v.2 := by
    refine ⟨h0, h1, fun i j hij hj => hadec i j hij (by rw [hlenI]; exact hj),
      fun i j hij hj => hbdec i j hij (by rw [hlenO]; exact hj), fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨y, hT, hlt⟩ := (hA (a i, l[i])).1 (hmemA i hi)
      have hy := (hTA i hi).right_unique hT
      subst hy
      exact hlt
    · obtain ⟨y, hT, hlt⟩ := (hB (a (i + (l.length + k.dom.length)), r[i])).1 (hmemB i hi)
      have hy := (hTB i hi).right_unique hT
      subst hy
      exact hlt
  refine ⟨l, k, r, a, b, hOK, SamePicture.of_mem_iff (tslab_left hOK).symm (tslab_right hOK).symm
    (ha.trans (tslab_ins hOK).symm) (hb.trans (tslab_outs hOK).symm) (fun bx => ?_) fun e => ?_⟩
  · rw [tslab_boxes hOK]
    exact hkb bx
  · rw [tslab_edges hOK, List.mem_append, List.mem_append, mem_wires, mem_nodeEdges, mem_wires]
    constructor
    · intro he
      rcases edge_cases_of_vertices_eq h he with ⟨α, β, hαβ⟩ | ⟨α, hα⟩ | ⟨β, hβ⟩
      · have hT : D.IsThrough (α, e.label) (β, e.label) := ⟨rfl, by rw [← hαβ]; exact he⟩
        rcases lt_or_gt_of_ne (through_ne_of_vertices_eq h hT.2) with hlt | hlt
        · have hxA : (α, e.label) ∈ A := (hA (α, e.label)).2 ⟨(β, e.label), hT, hlt⟩
          rw [hAeq] at hxA
          obtain ⟨i, hi, hx⟩ := mem_hts.1 hxA
          obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
          have hT' : D.IsThrough (a i, l[i]) (β, e.label) := by rw [← hx]; exact hT
          have hy := (hTA i hi).right_unique hT'
          refine Or.inl ⟨i, hi, ?_⟩
          rw [hαβ, hx1, hx2, ← (Prod.mk.inj hy).1]
        · have hxB : (α, e.label) ∈ B := (hB (α, e.label)).2 ⟨(β, e.label), hT, hlt⟩
          rw [hBeq] at hxB
          obtain ⟨i, hi, hx⟩ := mem_hts.1 hxB
          obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
          have hT' : D.IsThrough (a (i + (l.length + k.dom.length)), r[i]) (β, e.label) := by
            rw [← hx]
            exact hT
          have hy := (hTB i hi).right_unique hT'
          refine Or.inr (Or.inr ⟨i, hi, ?_⟩)
          rw [hαβ, hx1, hx2, ← (Prod.mk.inj hy).1]
      · have hxL : (α, e.label) ∈ L := (hL (α, e.label)).2 (by
          show mkEdge e.label (D.left, α) v ∈ D.edges
          rw [← hα]
          exact he)
        rw [hLeq] at hxL
        obtain ⟨i, hi, hx⟩ := mem_hts.1 hxL
        obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
        refine Or.inr (Or.inl (Or.inl ⟨(k.dom[i], a (i + l.length)), mem_legs.2 ⟨i, hi, rfl⟩, ?_⟩))
        rw [hα, hx1, hx2]
      · have hxR : (β, e.label) ∈ R := (hR (β, e.label)).2 (by
          show mkEdge e.label v (D.right, β) ∈ D.edges
          rw [← hβ]
          exact he)
        rw [hReq] at hxR
        obtain ⟨i, hi, hx⟩ := mem_hts.1 hxR
        obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
        refine Or.inr (Or.inl (Or.inr ⟨(k.cod[i], b (i + l.length)), mem_legs.2 ⟨i, hi, rfl⟩, ?_⟩))
        rw [hβ, hx1, hx2]
    · rintro (⟨i, hi, rfl⟩ | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact (hTA i hi).2
      · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
        exact (hL (a (i + l.length), k.dom[i])).1 (hmemL i hi)
      · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hc
        exact (hR (b (i + l.length), k.cod[i])).1 (hmemR i hi)
      · exact (hTB i hi).2

end OneVertex

end Diagram

end Autonomous
