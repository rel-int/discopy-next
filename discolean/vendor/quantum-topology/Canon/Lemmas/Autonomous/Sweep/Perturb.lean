/-
Small motions of a configuration at a generic tilt keep it valid and keep its sweep.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.Autonomous.Sweep.Tilt
import Canon.Lemmas.Autonomous.Sweep.Retilt
import Canon.Lemmas.Autonomous.Segment
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Moving the points of a configuration a little

Let `C` be a configuration that is valid for the sweep lines of tilt `δ`, and suppose that the
tilt is generic: no two inner vertices lie on one sweep line.  Then every map `φ` of the plane
that is close enough to the identity moves `C` to a configuration `C.map φ` that is again valid,
for which the tilt is again generic, and whose sweep is the same word
(`Cfg.Valid.eventually_map`), provided that the winding numbers of the moved edges are those of
the edges.  When the edges carry their own winding numbers and the configuration is framed for
the vertical sweep lines as well, the moved configurations are moreover valid for all tilts
between `0` and `δ` (`Cfg.Valid.eventually_map_robust`).

The proof has two parts.

* The map `φ` keeps the position of the vertices (`Keeps`): it is injective on the vertices, it
  keeps the strict inequalities between their levels and the signs of the cross products of
  their differences, and the moved edges and boxes are still in planar position.  Each of these
  finitely many conditions holds for all maps close to the identity: the inequalities are
  strict inequalities between continuous functions of the positions; two disjoint segments have
  disjoint neighbourhoods, so they stay disjoint; and two segments that meet only in a common
  end do not fold back onto each other there, which is an open condition on their ends.
* A map that keeps the position of the vertices moves a valid configuration to a valid one, law
  by law, and does not change the sweep: the generators only depend on the incidences and the
  winding numbers, the events are inner vertices, whose order is the order of their levels, and
  an edge passes above an event on the same side before and after the motion, since the event
  does not lie on the edge.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-! ### Segments whose ends are moved a little -/

/-- A segment of the plane is compact. -/
private theorem perturb_isCompact_segment (a b : ℝ × ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- When every point is moved by less than `ε`, each point of the segment between two moved
points is closer than `ε` to a point of the segment between the original points. -/
private theorem perturb_exists_dist_lt {φ : ℝ × ℝ → ℝ × ℝ} {ε : ℝ} (hφ : ∀ p, dist (φ p) p < ε)
    {a b x : ℝ × ℝ} (hx : x ∈ segment ℝ (φ a) (φ b)) : ∃ y ∈ segment ℝ a b, dist x y < ε := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
  have ha := hφ a
  have hb := hφ b
  rw [dist_eq_norm] at ha hb ⊢
  have h1 : s • φ a + t • φ b - (s • a + t • b) = s • (φ a - a) + t • (φ b - b) := by
    simp only [smul_sub]
    abel
  have h2 : s * ‖φ a - a‖ + t * ‖φ b - b‖ < s * ε + t * ε := by
    rcases hs.eq_or_lt with rfl | hs'
    · have ht1 : t = 1 := by linarith
      subst ht1
      simpa using hb
    · have h3 := mul_lt_mul_of_pos_left ha hs'
      have h4 := mul_le_mul_of_nonneg_left hb.le ht
      linarith
  calc ‖s • φ a + t • φ b - (s • a + t • b)‖
      = ‖s • (φ a - a) + t • (φ b - b)‖ := by rw [h1]
    _ ≤ ‖s • (φ a - a)‖ + ‖t • (φ b - b)‖ := norm_add_le _ _
    _ = s * ‖φ a - a‖ + t * ‖φ b - b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ < s * ε + t * ε := h2
    _ = ε := by rw [← add_mul, hst, one_mul]

/-- Two disjoint segments of the plane stay disjoint when their ends are moved a little. -/
private theorem perturb_eventually_disjoint {a b c d : ℝ × ℝ}
    (h : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ∀ᶠ φ in nearId, Disjoint (segment ℝ (φ a) (φ b)) (segment ℝ (φ c) (φ d)) := by
  obtain ⟨ε, hε, hd⟩ := h.exists_thickenings (perturb_isCompact_segment a b)
    (perturb_isCompact_segment c d).isClosed
  refine eventually_nearId_iff.2 ⟨ε, hε, fun φ hφ => ?_⟩
  rw [Set.disjoint_left]
  intro x hx hx'
  exact Set.disjoint_left.1 hd (Metric.mem_thickening_iff.2 (perturb_exists_dist_lt hφ hx))
    (Metric.mem_thickening_iff.2 (perturb_exists_dist_lt hφ hx'))

/-- A point off a segment of the plane stays off it when the point and the ends of the segment
are moved a little. -/
private theorem perturb_eventually_notMem {a b q : ℝ × ℝ} (h : q ∉ segment ℝ a b) :
    ∀ᶠ φ in nearId, φ q ∉ segment ℝ (φ a) (φ b) := by
  have h1 : Disjoint (segment ℝ a b) (segment ℝ q q) := by
    rw [segment_same]
    exact Set.disjoint_singleton_right.2 h
  filter_upwards [perturb_eventually_disjoint h1] with φ hφ hq
  exact Set.disjoint_left.1 hφ hq (left_mem_segment ℝ _ _)

/-- Two segments of the plane with a common end that meet only there do not fold back onto
each other. -/
private theorem perturb_bend {x m y : ℝ × ℝ} (hx : x ≠ m) (hy : y ≠ m)
    (h : ∀ p ∈ segment ℝ x m, p ∈ segment ℝ m y → p = m) :
    orient x m y ≠ 0 ∨ 0 < dotp x m y := by
  by_contra hc
  rw [not_or, not_not, not_lt] at hc
  obtain ⟨h1, h2⟩ := hc
  unfold orient at h1
  unfold dotp at h2
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = x.1 - m.1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = x.2 - m.2 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1, w1 = y.1 - m.1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2, w2 = y.2 - m.2 := ⟨_, rfl⟩
  have hcr : u1 * w2 = u2 * w1 := by rw [hu1, hu2, hw1, hw2]; linarith
  have hD : 0 ≤ w1 * u1 + w2 * u2 := by rw [hu1, hu2, hw1, hw2]; linarith
  have hN : 0 < u1 ^ 2 + u2 ^ 2 := by
    by_contra hN
    have e1 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
    have e2 : u2 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
    exact hx (Prod.ext (by linarith) (by linarith))
  have k1 : (u1 ^ 2 + u2 ^ 2) * w1 = (w1 * u1 + w2 * u2) * u1 := by
    linear_combination (-u2) * hcr
  have k2 : (u1 ^ 2 + u2 ^ 2) * w2 = (w1 * u1 + w2 * u2) * u2 := by
    linear_combination u1 * hcr
  have hD' : 0 < w1 * u1 + w2 * u2 := by
    rcases hD.eq_or_lt with hD0 | hD0
    · rw [← hD0, zero_mul] at k1 k2
      have e1 : w1 = 0 := (mul_eq_zero.1 k1).resolve_left hN.ne'
      have e2 : w2 = 0 := (mul_eq_zero.1 k2).resolve_left hN.ne'
      exact absurd (Prod.ext (by linarith) (by linarith)) hy
    · exact hD0
  obtain ⟨N, hNdef⟩ : ∃ N, N = u1 ^ 2 + u2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = w1 * u1 + w2 * u2 := ⟨_, rfl⟩
  rw [← hNdef] at hN k1 k2
  rw [← hDdef] at hD' k1 k2
  have hs0 : 0 < min 1 (D / N) := lt_min one_pos (div_pos hD' hN)
  have hs1 : min 1 (D / N) ≤ 1 := min_le_left _ _
  have hsN : min 1 (D / N) * N ≤ D := (le_div_iff₀ hN).1 (min_le_right _ _)
  obtain ⟨s, hs⟩ : ∃ s, s = min 1 (D / N) := ⟨_, rfl⟩
  rw [← hs] at hs0 hs1 hsN
  have hp1 : ((m.1 + s * u1, m.2 + s * u2) : ℝ × ℝ) ∈ segment ℝ x m := by
    refine mem_segment_iff_exists.2 ⟨1 - s, by linarith, by linarith, ?_, ?_⟩
    · rw [hu1]; ring
    · rw [hu2]; ring
  have hp2 : ((m.1 + s * u1, m.2 + s * u2) : ℝ × ℝ) ∈ segment ℝ m y := by
    refine mem_segment_iff_exists.2 ⟨s * N / D, by positivity, (div_le_one hD').2 hsN, ?_, ?_⟩
    · have e : s * N / D * w1 = s * ((N * w1) / D) := by ring
      rw [← hw1, e, k1, mul_div_cancel_left₀ _ hD'.ne']
    · have e : s * N / D * w2 = s * ((N * w2) / D) := by ring
      rw [← hw2, e, k2, mul_div_cancel_left₀ _ hD'.ne']
  have hpm := h _ hp1 hp2
  have e1 : s * u1 = 0 := by have := congrArg Prod.fst hpm; simpa using this
  have e2 : s * u2 = 0 := by have := congrArg Prod.snd hpm; simpa using this
  have e1' : u1 = 0 := (mul_eq_zero.1 e1).resolve_left hs0.ne'
  have e2' : u2 = 0 := (mul_eq_zero.1 e2).resolve_left hs0.ne'
  rw [hNdef, e1', e2'] at hN
  norm_num at hN

/-- The condition that two segments with a common end do not fold back onto each other is kept
when their ends are moved a little. -/
private theorem perturb_eventually_bend {x m y : ℝ × ℝ}
    (h : orient x m y ≠ 0 ∨ 0 < dotp x m y) :
    ∀ᶠ φ in nearId, orient (φ x) (φ m) (φ y) ≠ 0 ∨ 0 < dotp (φ x) (φ m) (φ y) := by
  have hc : Tendsto (fun φ : ℝ × ℝ → ℝ × ℝ => (φ x, φ m, φ y)) nearId (𝓝 (x, m, y)) :=
    (tendsto_nearId_apply x).prodMk_nhds
      ((tendsto_nearId_apply m).prodMk_nhds (tendsto_nearId_apply y))
  have ho : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => orient q.1 q.2.1 q.2.2 := by
    unfold orient
    fun_prop
  have hd : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => dotp q.1 q.2.1 q.2.2 := by
    unfold dotp
    fun_prop
  rcases h with h | h
  · exact (((ho.tendsto _).comp hc).eventually_ne h).mono fun φ hφ => Or.inl hφ
  · exact (((hd.tendsto _).comp hc).eventually_const_lt h).mono fun φ hφ => Or.inr hφ

/-- Two segments of the plane with a common end that meet only in common ends still meet only
at the common end when their ends are moved a little. -/
private theorem perturb_eventually_meet_aux {x m y : ℝ × ℝ} (hx : x ≠ m) (hy : y ≠ m)
    (h : ∀ p ∈ segment ℝ x m, p ∈ segment ℝ m y → (x = p ∨ m = p) ∧ (m = p ∨ y = p)) :
    ∀ᶠ φ in nearId, ∀ p ∈ segment ℝ (φ x) (φ m), p ∈ segment ℝ (φ m) (φ y) → p = φ m := by
  have hxy : x ≠ y := by
    rintro rfl
    have hq : ((x.1 + 1 / 2 * (m.1 - x.1), x.2 + 1 / 2 * (m.2 - x.2)) : ℝ × ℝ) ∈
        segment ℝ x m :=
      mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, rfl, rfl⟩
    have hq' : ((x.1 + 1 / 2 * (m.1 - x.1), x.2 + 1 / 2 * (m.2 - x.2)) : ℝ × ℝ) ∈
        segment ℝ m x :=
      mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, by simp only; ring,
        by simp only; ring⟩
    rcases (h _ hq hq').1 with h1 | h1
    · have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.snd h1
      simp only at e1 e2
      exact hx (Prod.ext (by linarith) (by linarith))
    · have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.snd h1
      simp only at e1 e2
      exact hx (Prod.ext (by linarith) (by linarith))
  have h' : ∀ p ∈ segment ℝ x m, p ∈ segment ℝ m y → p = m := by
    intro p hp hp'
    obtain ⟨h1, h2⟩ := h p hp hp'
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · exact absurd (h1.trans h2.symm) hxy
    · exact h1.symm
  filter_upwards [perturb_eventually_bend (perturb_bend hx hy h')] with φ hφ p hp hp'
  exact eq_of_mem_segment_of_bend hφ hp hp'

/-- Two segments of the plane that meet only in common ends still do so when their ends are
moved a little. -/
private theorem perturb_eventually_meet {a b c d : ℝ × ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ∀ p ∈ segment ℝ a b, p ∈ segment ℝ c d → (a = p ∨ b = p) ∧ (c = p ∨ d = p)) :
    ∀ᶠ φ in nearId, ∀ p ∈ segment ℝ (φ a) (φ b), p ∈ segment ℝ (φ c) (φ d) →
      (φ a = p ∨ φ b = p) ∧ (φ c = p ∨ φ d = p) := by
  by_cases hdis : Disjoint (segment ℝ a b) (segment ℝ c d)
  · filter_upwards [perturb_eventually_disjoint hdis] with φ hφ p hp hp'
    exact (Set.disjoint_left.1 hφ hp hp').elim
  · obtain ⟨q, hq, hq'⟩ := Set.not_disjoint_iff.1 hdis
    obtain ⟨h1, h2⟩ := h q hq hq'
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · -- `a = c`
      subst h2
      have key := perturb_eventually_meet_aux (x := b) (m := c) (y := d) hab.symm hcd.symm
        (fun p hp hp' => by
          have := h p (by rwa [segment_symm]) hp'
          exact ⟨this.1.symm, this.2⟩)
      filter_upwards [key] with φ hφ p hp hp'
      have := hφ p (by rwa [segment_symm]) hp'
      exact ⟨Or.inl this.symm, Or.inl this.symm⟩
    · -- `a = d`
      subst h2
      have key := perturb_eventually_meet_aux (x := b) (m := d) (y := c) hab.symm hcd
        (fun p hp hp' => by
          have := h p (by rwa [segment_symm]) (by rwa [segment_symm])
          exact ⟨this.1.symm, this.2.symm⟩)
      filter_upwards [key] with φ hφ p hp hp'
      have := hφ p (by rwa [segment_symm]) (by rwa [segment_symm])
      exact ⟨Or.inl this.symm, Or.inr this.symm⟩
    · -- `b = c`
      subst h2
      have key := perturb_eventually_meet_aux (x := a) (m := c) (y := d) hab hcd.symm
        (fun p hp hp' => h p hp hp')
      filter_upwards [key] with φ hφ p hp hp'
      have := hφ p hp hp'
      exact ⟨Or.inr this.symm, Or.inl this.symm⟩
    · -- `b = d`
      subst h2
      have key := perturb_eventually_meet_aux (x := a) (m := d) (y := c) hab hcd
        (fun p hp hp' => by
          have := h p hp (by rwa [segment_symm])
          exact ⟨this.1, this.2.symm⟩)
      filter_upwards [key] with φ hφ p hp hp'
      have := hφ p hp (by rwa [segment_symm])
      exact ⟨Or.inr this.symm, Or.inr this.symm⟩

/-- Two distinct points stay distinct when they are moved a little. -/
private theorem perturb_eventually_ne {p q : ℝ × ℝ} (h : p ≠ q) :
    ∀ᶠ φ in nearId, φ p ≠ φ q := by
  have h1 := ((tendsto_nearId_apply p).sub (tendsto_nearId_apply q)).eventually_ne
    (sub_ne_zero.2 h)
  exact h1.mono fun φ hφ => sub_ne_zero.1 hφ

/-- A strict inequality between the levels of two points is kept when they are moved a
little. -/
private theorem perturb_eventually_lev {δ : ℝ} {p q : ℝ × ℝ} (h : lev δ p < lev δ q) :
    ∀ᶠ φ in nearId, lev δ (φ p) < lev δ (φ q) := by
  have hl : Continuous (lev δ) := by
    unfold lev
    fun_prop
  exact ((hl.tendsto p).comp (tendsto_nearId_apply p)).eventually_lt
    ((hl.tendsto q).comp (tendsto_nearId_apply q)) h

/-- A positive cross product of two differences of points stays positive when the points are
moved a little. -/
private theorem perturb_eventually_cross {p q r s : ℝ × ℝ} (h : 0 < cross (q - p) (s - r)) :
    ∀ᶠ φ in nearId, 0 < cross (φ q - φ p) (φ s - φ r) := by
  have hc : Tendsto (fun φ : ℝ × ℝ → ℝ × ℝ => (φ q - φ p, φ s - φ r)) nearId
      (𝓝 (q - p, s - r)) :=
    ((tendsto_nearId_apply q).sub (tendsto_nearId_apply p)).prodMk_nhds
      ((tendsto_nearId_apply s).sub (tendsto_nearId_apply r))
  have ho : Continuous fun v : (ℝ × ℝ) × (ℝ × ℝ) => cross v.1 v.2 := by
    unfold cross
    fun_prop
  exact ((ho.tendsto _).comp hc).eventually_const_lt h


/-! ### Maps that keep the position of the vertices -/

/-- The map `φ` keeps the position of the vertices of the configuration `C` relative to each
other and to the sweep lines of tilt `δ`: it is injective on the vertices, it keeps the strict
inequalities between their levels, the positive cross products of their differences and the
winding numbers of the edges, and the moved edges and boxes are still in planar position. -/
private structure Keeps (C : Cfg S) (δ : ℝ) (ν : Edge S.Obj → ℤ) (φ : ℝ × ℝ → ℝ × ℝ) :
    Prop where
  inj : ∀ p q, C.IsVertex p → C.IsVertex q → φ p = φ q → p = q
  lev_lt : ∀ p q, C.IsVertex p → C.IsVertex q → lev δ p < lev δ q → lev δ (φ p) < lev δ (φ q)
  cross_pos : ∀ p q r s, C.IsVertex p → C.IsVertex q → C.IsVertex r → C.IsVertex s →
    0 < cross (q - p) (s - r) → 0 < cross (φ q - φ p) (φ s - φ r)
  num : ∀ e ∈ C.edges, ν (e.map φ) = ν e
  planar : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, e ≠ e' → ∀ p ∈ segment ℝ (φ e.src) (φ e.tgt),
    p ∈ segment ℝ (φ e'.src) (φ e'.tgt) →
      (φ e.src = p ∨ φ e.tgt = p) ∧ (φ e'.src = p ∨ φ e'.tgt = p)
  box_planar : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, φ b.1 ∈ segment ℝ (φ e.src) (φ e.tgt) →
    φ e.src = φ b.1 ∨ φ e.tgt = φ b.1

variable {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ} {φ : ℝ × ℝ → ℝ × ℝ}

/-- The vertices of a configuration form a finite set. -/
private theorem perturb_finite_isVertex (C : Cfg S) : {p | C.IsVertex p}.Finite := by
  have h : {p | C.IsVertex p} ⊆
      {p | p ∈ C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst} := by
    rintro p (⟨e, he, hp | hp⟩ | hp)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, hp⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, hp⟩))
    · exact List.mem_append_right _ hp
  exact (List.finite_toSet _).subset h

/-- The source of an edge of a configuration is a vertex. -/
private theorem perturb_isVertex_src {e : Edge S.Obj} (he : e ∈ C.edges) : C.IsVertex e.src :=
  Or.inl ⟨e, he, Or.inl rfl⟩

/-- The target of an edge of a configuration is a vertex. -/
private theorem perturb_isVertex_tgt {e : Edge S.Obj} (he : e ∈ C.edges) : C.IsVertex e.tgt :=
  Or.inl ⟨e, he, Or.inr rfl⟩

/-- The input points of a valid configuration are vertices. -/
private theorem perturb_isVertex_of_isIn (h : C.Valid δ ν) {p : ℝ × ℝ} (hp : C.IsIn p) :
    C.IsVertex p := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨e, he, hep, -⟩ := h.ins_edge x hx
  exact Or.inl ⟨e, he, hep⟩

/-- The output points of a valid configuration are vertices. -/
private theorem perturb_isVertex_of_isOut (h : C.Valid δ ν) {p : ℝ × ℝ} (hp : C.IsOut p) :
    C.IsVertex p := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨e, he, hep, -⟩ := h.outs_edge x hx
  exact Or.inl ⟨e, he, hep⟩

/-- In a valid configuration at a generic tilt an inner vertex and another vertex do not lie
on one sweep line. -/
private theorem perturb_lev_ne_of_isInner (h : C.Valid δ ν) (hg : C.Generic δ) {p q : ℝ × ℝ}
    (hp : C.IsInner p) (hq : C.IsVertex q) (hpq : p ≠ q) : lev δ p ≠ lev δ q := by
  by_cases hi : C.IsIn q
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact (h.ins_before x hx p hp.1 hp.2.1).ne'
  · by_cases ho : C.IsOut q
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      exact (h.outs_after x hx p hp.1 hp.2.2).ne
    · exact fun hl => hpq (hg p q hp ⟨hq, hi, ho⟩ hl)

/-- The cross product of a vector with itself vanishes. -/
private theorem perturb_cross_self (v : ℝ × ℝ) : cross v v = 0 := by
  unfold cross
  ring

/-- The cross product is antisymmetric. -/
private theorem perturb_cross_comm (u v : ℝ × ℝ) : cross u v = -cross v u := by
  unfold cross
  ring

/-- Of two distinct members of a list whose members are pairwise related, one is related to
the other. -/
private theorem perturb_pairwise_or {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : R x y ∨ R y x := by
  have : Std.Symm fun a b => R a b ∨ R b a := ⟨fun a b hh => hh.symm⟩
  have h' : l.Pairwise fun a b => R a b ∨ R b a := h.imp fun hh => Or.inl hh
  exact h'.forall hx hy hxy

/-- In a valid configuration at a generic tilt the two ends of an edge do not lie on one sweep
line. -/
private theorem perturb_lev_src_ne_lev_tgt (h : C.Valid δ ν) (hg : C.Generic δ)
    {e : Edge S.Obj} (he : e ∈ C.edges) : lev δ e.src ≠ lev δ e.tgt := by
  have hva := perturb_isVertex_src he
  have hvb := perturb_isVertex_tgt he
  have hab : e.src ≠ e.tgt := by
    intro hab
    have hr := h.runs e he
    rw [hab, sub_self] at hr
    have h0 : ¬ Fwd δ (0 : ℝ × ℝ) := by
      rintro (h0 | ⟨-, h0⟩)
      · simp [lev] at h0
      · simp at h0
    rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
    · exact h0 hr
    · rw [neg_zero] at hr
      exact h0 hr
  by_cases hia : C.IsIn e.src <;> by_cases hib : C.IsIn e.tgt
  · -- two input points joined by an edge
    exfalso
    obtain ⟨x, hx, hxa⟩ := List.mem_map.1 hia
    obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hib
    have hxy : x ≠ y := fun hxy => hab (by rw [← hxa, ← hyb, hxy])
    have hxy' := perturb_pairwise_or h.ins_order hx hy hxy
    rcases hxy' with hh | hh
    · have := (hh y.1 x.1 ⟨e, he, Or.inl ⟨hxa.symm, hyb.symm⟩⟩
        ⟨e, he, Or.inr ⟨hxa.symm, hyb.symm⟩⟩).1
      rw [perturb_cross_self] at this
      exact lt_irrefl _ this
    · have := (hh x.1 y.1 ⟨e, he, Or.inr ⟨hxa.symm, hyb.symm⟩⟩
        ⟨e, he, Or.inl ⟨hxa.symm, hyb.symm⟩⟩).1
      rw [perturb_cross_self] at this
      exact lt_irrefl _ this
  · obtain ⟨x, hx, hxa⟩ := List.mem_map.1 hia
    exact hxa ▸ (h.ins_before x hx e.tgt hvb hib).ne
  · obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hib
    exact hyb ▸ (h.ins_before y hy e.src hva hia).ne'
  · by_cases hoa : C.IsOut e.src
    · by_cases hob : C.IsOut e.tgt
      · -- two output points joined by an edge
        exfalso
        obtain ⟨x, hx, hxa⟩ := List.mem_map.1 hoa
        obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hob
        have hxy : x ≠ y := fun hxy => hab (by rw [← hxa, ← hyb, hxy])
        have hxy' := perturb_pairwise_or h.outs_order hx hy hxy
        rcases hxy' with hh | hh
        · have := (hh y.1 x.1 ⟨e, he, Or.inl ⟨hxa.symm, hyb.symm⟩⟩
            ⟨e, he, Or.inr ⟨hxa.symm, hyb.symm⟩⟩).1
          rw [sub_self] at this
          simp [cross] at this
        · have := (hh x.1 y.1 ⟨e, he, Or.inr ⟨hxa.symm, hyb.symm⟩⟩
            ⟨e, he, Or.inl ⟨hxa.symm, hyb.symm⟩⟩).1
          rw [sub_self] at this
          simp [cross] at this
      · exact (perturb_lev_ne_of_isInner h hg ⟨hvb, hib, hob⟩ hva hab.symm).symm
    · exact perturb_lev_ne_of_isInner h hg ⟨hva, hia, hoa⟩ hvb hab

/-- The strict inequalities between the levels of the vertices of a configuration, for sweep
lines of any tilt, are kept by every map of the plane close enough to the identity. -/
private theorem perturb_eventually_lev_lt (C : Cfg S) (δ : ℝ) :
    ∀ᶠ φ in nearId, ∀ p q, C.IsVertex p → C.IsVertex q → lev δ p < lev δ q →
      lev δ (φ p) < lev δ (φ q) := by
  have hfin := perturb_finite_isVertex C
  have h2 : ∀ᶠ φ in nearId, ∀ p ∈ {p | C.IsVertex p}, ∀ q ∈ {p | C.IsVertex p},
      lev δ p < lev δ q → lev δ (φ p) < lev δ (φ q) := by
    refine (eventually_all_finite hfin).2 fun p _ => (eventually_all_finite hfin).2 fun q _ => ?_
    by_cases hpq : lev δ p < lev δ q
    · exact (perturb_eventually_lev hpq).mono fun φ hφ _ => hφ
    · exact Eventually.of_forall fun φ hh => absurd hh hpq
  exact h2.mono fun φ hφ p q hp hq => hφ p hp q hq

/-- Every map of the plane close enough to the identity that keeps the winding numbers keeps
the position of the vertices of a valid configuration at a generic tilt: the conditions are open
and concern finitely many points. -/
private theorem perturb_eventually_keeps (h : C.Valid δ ν) (hg : C.Generic δ)
    (hν : ∀ᶠ φ in nearId, ∀ e ∈ C.edges, ν (e.map φ) = ν e) :
    ∀ᶠ φ in nearId, Keeps C δ ν φ := by
  have hfin := perturb_finite_isVertex C
  have hfe : {e | e ∈ C.edges}.Finite := C.edges.finite_toSet
  have hfb : {b | b ∈ C.boxes}.Finite := C.boxes.finite_toSet
  have h1 : ∀ᶠ φ in nearId, ∀ p ∈ {p | C.IsVertex p}, ∀ q ∈ {p | C.IsVertex p},
      φ p = φ q → p = q := by
    refine (eventually_all_finite hfin).2 fun p _ => (eventually_all_finite hfin).2 fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun φ _ => hpq
    · exact (perturb_eventually_ne hpq).mono fun φ hφ hh => absurd hh hφ
  have h2 := perturb_eventually_lev_lt C δ
  have h3 : ∀ᶠ φ in nearId, ∀ p ∈ {p | C.IsVertex p}, ∀ q ∈ {p | C.IsVertex p},
      ∀ r ∈ {p | C.IsVertex p}, ∀ s ∈ {p | C.IsVertex p},
        0 < cross (q - p) (s - r) → 0 < cross (φ q - φ p) (φ s - φ r) := by
    refine (eventually_all_finite hfin).2 fun p _ => (eventually_all_finite hfin).2 fun q _ =>
      (eventually_all_finite hfin).2 fun r _ => (eventually_all_finite hfin).2 fun s _ => ?_
    by_cases hc : 0 < cross (q - p) (s - r)
    · exact (perturb_eventually_cross hc).mono fun φ hφ _ => hφ
    · exact Eventually.of_forall fun φ hh => absurd hh hc
  have h5 : ∀ᶠ φ in nearId, ∀ e ∈ {e | e ∈ C.edges}, ∀ e' ∈ {e | e ∈ C.edges}, e ≠ e' →
      ∀ p ∈ segment ℝ (φ e.src) (φ e.tgt), p ∈ segment ℝ (φ e'.src) (φ e'.tgt) →
        (φ e.src = p ∨ φ e.tgt = p) ∧ (φ e'.src = p ∨ φ e'.tgt = p) := by
    refine (eventually_all_finite hfe).2 fun e he => (eventually_all_finite hfe).2 fun e' he' => ?_
    by_cases hee : e = e'
    · exact Eventually.of_forall fun φ hh => absurd hee hh
    · have hab : e.src ≠ e.tgt := fun hh => perturb_lev_src_ne_lev_tgt h hg he (by rw [hh])
      have hcd : e'.src ≠ e'.tgt := fun hh => perturb_lev_src_ne_lev_tgt h hg he' (by rw [hh])
      exact (perturb_eventually_meet hab hcd (h.planar e he e' he' hee)).mono fun φ hφ _ => hφ
  have h6 : ∀ᶠ φ in nearId, ∀ b ∈ {b | b ∈ C.boxes}, ∀ e ∈ {e | e ∈ C.edges},
      φ b.1 ∈ segment ℝ (φ e.src) (φ e.tgt) → φ e.src = φ b.1 ∨ φ e.tgt = φ b.1 := by
    refine (eventually_all_finite hfb).2 fun b hb => (eventually_all_finite hfe).2 fun e he => ?_
    by_cases hm : b.1 ∈ segment ℝ e.src e.tgt
    · have hends := h.box_planar b hb e he hm
      exact Eventually.of_forall fun φ _ => hends.imp (congrArg φ) (congrArg φ)
    · exact (perturb_eventually_notMem hm).mono fun φ hφ hh => absurd hh hφ
  filter_upwards [h1, h2, h3, hν, h5, h6] with φ a1 a2 a3 a4 a5 a6
  exact ⟨fun p q hp hq => a1 p hp q hq, a2,
    fun p q r s hp hq hr hs => a3 p hp q hq r hr s hs, a4, a5, a6⟩


/-! ### The moved configuration -/

/-- The points of a list of labelled points moved by `φ`. -/
private theorem perturb_map_fst {β : Type*} (φ : ℝ × ℝ → ℝ × ℝ) (l : List ((ℝ × ℝ) × β)) :
    (l.map (Prod.map φ id)).map Prod.fst = (l.map Prod.fst).map φ := by
  rw [List.map_map, List.map_map]
  rfl

/-- Moving the points of a list of labelled points keeps the labels. -/
private theorem perturb_map_snd {β : Type*} (φ : ℝ × ℝ → ℝ × ℝ) (l : List ((ℝ × ℝ) × β)) :
    (l.map (Prod.map φ id)).map Prod.snd = l.map Prod.snd := by
  rw [List.map_map]
  rfl

/-- The boxes of the moved configuration are the images of the boxes. -/
private theorem perturb_isBox_map {p' : ℝ × ℝ} :
    (C.map φ).IsBox p' ↔ ∃ p, C.IsBox p ∧ φ p = p' := by
  show p' ∈ (C.boxes.map (Prod.map φ id)).map Prod.fst ↔ _
  rw [perturb_map_fst, List.mem_map]
  rfl

/-- The input points of the moved configuration are the images of the input points. -/
private theorem perturb_isIn_map {p' : ℝ × ℝ} :
    (C.map φ).IsIn p' ↔ ∃ p, C.IsIn p ∧ φ p = p' := by
  show p' ∈ (C.ins.map (Prod.map φ id)).map Prod.fst ↔ _
  rw [perturb_map_fst, List.mem_map]
  rfl

/-- The output points of the moved configuration are the images of the output points. -/
private theorem perturb_isOut_map {p' : ℝ × ℝ} :
    (C.map φ).IsOut p' ↔ ∃ p, C.IsOut p ∧ φ p = p' := by
  show p' ∈ (C.outs.map (Prod.map φ id)).map Prod.fst ↔ _
  rw [perturb_map_fst, List.mem_map]
  rfl

/-- The vertices of the moved configuration are the images of the vertices. -/
private theorem perturb_isVertex_map {p' : ℝ × ℝ} :
    (C.map φ).IsVertex p' ↔ ∃ p, C.IsVertex p ∧ φ p = p' := by
  constructor
  · rintro (⟨e', he', hp⟩ | hb)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      rcases hp with hp | hp
      · exact ⟨e.src, perturb_isVertex_src he, hp⟩
      · exact ⟨e.tgt, perturb_isVertex_tgt he, hp⟩
    · obtain ⟨p, hp, rfl⟩ := perturb_isBox_map.1 hb
      exact ⟨p, Or.inr hp, rfl⟩
  · rintro ⟨p, (⟨e, he, hp⟩ | hb), rfl⟩
    · exact Or.inl ⟨e.map φ, List.mem_map_of_mem he, hp.imp (congrArg φ) (congrArg φ)⟩
    · exact Or.inr (perturb_isBox_map.2 ⟨p, hb, rfl⟩)

/-- A vertex whose image is an input point of the moved configuration is an input point. -/
private theorem perturb_isIn_of_map (h : C.Valid δ ν) (hK : Keeps C δ ν φ) {p : ℝ × ℝ}
    (hp : C.IsVertex p) (hb : (C.map φ).IsIn (φ p)) : C.IsIn p := by
  obtain ⟨q, hq, hqp⟩ := perturb_isIn_map.1 hb
  exact hK.inj q p (perturb_isVertex_of_isIn h hq) hp hqp ▸ hq

/-- A vertex whose image is an output point of the moved configuration is an output point. -/
private theorem perturb_isOut_of_map (h : C.Valid δ ν) (hK : Keeps C δ ν φ) {p : ℝ × ℝ}
    (hp : C.IsVertex p) (hb : (C.map φ).IsOut (φ p)) : C.IsOut p := by
  obtain ⟨q, hq, hqp⟩ := perturb_isOut_map.1 hb
  exact hK.inj q p (perturb_isVertex_of_isOut h hq) hp hqp ▸ hq

/-- The order of the levels of two vertices that are not on one sweep line is kept. -/
private theorem perturb_lev_lt_iff (hK : Keeps C δ ν φ) {p q : ℝ × ℝ} (hp : C.IsVertex p)
    (hq : C.IsVertex q) (hne : lev δ p ≠ lev δ q) :
    lev δ (φ p) < lev δ (φ q) ↔ lev δ p < lev δ q := by
  constructor
  · intro hl
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact h1
    · exact absurd (hK.lev_lt q p hq hp h1) (not_lt.2 hl.le)
  · exact hK.lev_lt p q hp hq

/-- Two vertices that are not on one sweep line are moved to points that are not on one sweep
line. -/
private theorem perturb_lev_ne (hK : Keeps C δ ν φ) {p q : ℝ × ℝ} (hp : C.IsVertex p)
    (hq : C.IsVertex q) (hne : lev δ p ≠ lev δ q) : lev δ (φ p) ≠ lev δ (φ q) := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact (hK.lev_lt p q hp hq h1).ne
  · exact (hK.lev_lt q p hq hp h1).ne'

/-- A negative cross product of differences of vertices stays negative. -/
private theorem perturb_cross_neg (hK : Keeps C δ ν φ) {p q r s : ℝ × ℝ} (hp : C.IsVertex p)
    (hq : C.IsVertex q) (hr : C.IsVertex r) (hs : C.IsVertex s)
    (hc : cross (q - p) (s - r) < 0) : cross (φ q - φ p) (φ s - φ r) < 0 := by
  rw [perturb_cross_comm] at hc ⊢
  have := hK.cross_pos r s p q hr hs hp hq (by linarith)
  linarith

/-- For two points that are not on one sweep line the sweep order is the order of the
levels. -/
private theorem perturb_before_iff {a b : ℝ × ℝ} (hne : lev δ a ≠ lev δ b) :
    Before δ a b ↔ lev δ a < lev δ b :=
  ⟨fun h => h.resolve_right fun h' => hne h'.1, Or.inl⟩

/-- The sweep order of an inner vertex and a vertex is kept. -/
private theorem perturb_before_map (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ)
    {p a : ℝ × ℝ} (hp : C.IsInner p) (ha : C.IsVertex a) :
    (Before δ (φ a) (φ p) ↔ Before δ a p) ∧ (Before δ (φ p) (φ a) ↔ Before δ p a) := by
  by_cases hpa : p = a
  · subst hpa
    exact ⟨iff_of_false (Before.irrefl δ _) (Before.irrefl δ _),
      iff_of_false (Before.irrefl δ _) (Before.irrefl δ _)⟩
  · have hne := perturb_lev_ne_of_isInner h hg hp ha hpa
    have hne' := perturb_lev_ne hK hp.1 ha hne
    constructor
    · rw [perturb_before_iff hne'.symm, perturb_before_iff hne.symm,
        perturb_lev_lt_iff hK ha hp.1 hne.symm]
    · rw [perturb_before_iff hne', perturb_before_iff hne, perturb_lev_lt_iff hK hp.1 ha hne]

/-- A difference of two vertices that are not on one sweep line keeps running forward. -/
private theorem perturb_fwd (hK : Keeps C δ ν φ) {a b : ℝ × ℝ} (ha : C.IsVertex a)
    (hb : C.IsVertex b) (hne : lev δ a ≠ lev δ b) (hf : Fwd δ (b - a)) :
    Fwd δ (φ b - φ a) := by
  rw [fwd_sub_iff_before] at hf ⊢
  rw [perturb_before_iff hne] at hf
  exact Or.inl (hK.lev_lt a b ha hb hf)

/-- Two edges of the configuration that are moved to the same edge are equal. -/
private theorem perturb_edge_map_inj (hK : Keeps C δ ν φ) {e e' : Edge S.Obj}
    (he : e ∈ C.edges) (he' : e' ∈ C.edges) (hee : e.map φ = e'.map φ) : e = e' := by
  have h1 : e.src = e'.src :=
    hK.inj _ _ (perturb_isVertex_src he) (perturb_isVertex_src he') (congrArg Edge.src hee)
  have h2 : e.tgt = e'.tgt :=
    hK.inj _ _ (perturb_isVertex_tgt he) (perturb_isVertex_tgt he') (congrArg Edge.tgt hee)
  have h3 : (e.map φ).obj = (e'.map φ).obj := congrArg Edge.obj hee
  have h4 : (e.map φ).num = (e'.map φ).num := congrArg Edge.num hee
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- A moved edge that joins the image of a vertex to a point comes from an edge that joins the
vertex to a vertex. -/
private theorem perturb_joins_of_map (hK : Keeps C δ ν φ) {e : Edge S.Obj} (he : e ∈ C.edges)
    {p : ℝ × ℝ} (hp : C.IsVertex p) {q' : ℝ × ℝ} (hj : (e.map φ).Joins (φ p) q') :
    ∃ q, C.IsVertex q ∧ φ q = q' ∧ e.Joins p q := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e.tgt, perturb_isVertex_tgt he, h2,
      Or.inl ⟨hK.inj _ _ (perturb_isVertex_src he) hp h1, rfl⟩⟩
  · exact ⟨e.src, perturb_isVertex_src he, h1,
      Or.inr ⟨rfl, hK.inj _ _ (perturb_isVertex_tgt he) hp h2⟩⟩

/-- The moved edge joins the images of the points joined by the edge. -/
private theorem perturb_joins_map {e : Edge S.Obj} {p q : ℝ × ℝ} (hj : e.Joins p q) :
    (e.map φ).Joins (φ p) (φ q) :=
  hj.imp (fun h => ⟨congrArg φ h.1, congrArg φ h.2⟩) fun h => ⟨congrArg φ h.1, congrArg φ h.2⟩

/-- A point joined to another one by an edge of the configuration is a vertex. -/
private theorem perturb_isVertex_of_joins {e : Edge S.Obj} (he : e ∈ C.edges) {p q : ℝ × ℝ}
    (hj : e.Joins p q) : C.IsVertex q :=
  Or.inl ⟨e, he, hj.elim (fun h => Or.inr h.2) fun h => Or.inl h.1⟩

/-- The fan of edges on one side of a vertex is moved to the fan on the same side of its
image. -/
private theorem perturb_isFanAt (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ)
    {p : ℝ × ℝ} (hp : C.IsVertex p) {s : ℝ} (hs : s = 1 ∨ s = -1) {ws : List (S.Obj × ℤ)}
    (hf : IsFanAt δ ν C.edges p s ws) : IsFanAt δ ν (C.map φ).edges (φ p) s ws := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hf
  have hv : ∀ x ∈ l, C.IsVertex x.1 := fun x hx => by
    obtain ⟨-, e, he, hj, -⟩ := h3 x hx
    exact perturb_isVertex_of_joins he hj
  refine ⟨l.map (Prod.map φ id), ?_, ?_, ?_, ?_⟩
  · rw [perturb_map_snd, h1]
  · rw [List.pairwise_map]
    refine h2.imp_of_mem fun {a b} ha hb hab => ?_
    show s * cross (φ a.1 - φ p) (φ b.1 - φ p) < 0
    rcases hs with rfl | rfl
    · rw [one_mul] at hab ⊢
      exact perturb_cross_neg hK hp (hv a ha) hp (hv b hb) hab
    · rw [neg_one_mul, neg_lt_zero] at hab ⊢
      exact hK.cross_pos p a.1 p b.1 hp (hv a ha) hp (hv b hb) hab
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨hpos, e, he, hj, hlab⟩ := h3 x hx
    refine ⟨?_, e.map φ, List.mem_map_of_mem he, perturb_joins_map hj, ?_⟩
    · show 0 < s * lev δ (φ x.1 - φ p)
      rw [lev_sub] at hpos ⊢
      rcases hs with rfl | rfl
      · rw [one_mul, sub_pos] at hpos ⊢
        exact hK.lev_lt _ _ hp (hv x hx) hpos
      · rw [neg_one_mul, neg_pos, sub_neg] at hpos ⊢
        exact hK.lev_lt _ _ (hv x hx) hp hpos
    · show ((e.map φ).obj, ν (e.map φ)) = x.2
      rw [hK.num e he]
      exact hlab
  · intro e' he' q' hj hpos
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨q, hq, rfl, hj'⟩ := perturb_joins_of_map hK he hp hj
    have hne : lev δ p ≠ lev δ q := by
      have hst := perturb_lev_src_ne_lev_tgt h hg he
      rcases hj' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2]
        exact hst
      · rw [← e1, ← e2]
        exact hst.symm
    have hpos' : 0 < s * lev δ (q - p) := by
      rw [lev_sub] at hpos ⊢
      rcases hs with rfl | rfl
      · rw [one_mul, sub_pos] at hpos ⊢
        exact (perturb_lev_lt_iff hK hp hq hne).1 hpos
      · rw [neg_one_mul, neg_pos, sub_neg] at hpos ⊢
        exact (perturb_lev_lt_iff hK hq hp hne.symm).1 hpos
    have hmem := h4 e he q hj' hpos'
    rw [hK.num e he]
    exact List.mem_map.2 ⟨_, hmem, rfl⟩

/-- A map that keeps the position of the vertices of a valid configuration at a generic tilt
moves it to a valid configuration. -/
private theorem perturb_valid (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ) :
    (C.map φ).Valid δ ν where
  edges_nodup := h.edges_nodup.map_on fun e he e' he' hee => perturb_edge_map_inj hK he he' hee
  boxes_nodup := by
    show ((C.boxes.map (Prod.map φ id)).map Prod.fst).Nodup
    rw [perturb_map_fst]
    exact h.boxes_nodup.map_on fun p hp q hq hpq => hK.inj p q (Or.inr hp) (Or.inr hq) hpq
  runs := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    rw [hK.num e he]
    have hne := perturb_lev_src_ne_lev_tgt h hg he
    rcases h.runs e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, perturb_fwd hK (perturb_isVertex_src he) (perturb_isVertex_tgt he) hne h2⟩
    · refine Or.inr ⟨h1, ?_⟩
      rw [neg_sub] at h2
      show Fwd δ (-(φ e.tgt - φ e.src))
      rw [neg_sub]
      exact perturb_fwd hK (perturb_isVertex_tgt he) (perturb_isVertex_src he) hne.symm h2
  planar := by
    intro e1' he1' e2' he2' hne p hp hp'
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he1'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he2'
    exact hK.planar e1 he1 e2 he2 (fun hh => hne (by rw [hh])) p hp hp'
  box_planar := by
    intro b' hb' e' he' hmem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact hK.box_planar b hb e he hmem
  joint_tgt := by
    intro e' he' hb hi ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨e2, he2, h1, h2, h3⟩ := h.joint_tgt e he
      (fun hh => hb (perturb_isBox_map.2 ⟨_, hh, rfl⟩))
      (fun hh => hi (perturb_isIn_map.2 ⟨_, hh, rfl⟩))
      (fun hh => ho (perturb_isOut_map.2 ⟨_, hh, rfl⟩))
    refine ⟨e2.map φ, List.mem_map_of_mem he2, congrArg φ h1, h2, ?_⟩
    rw [hK.num e he, hK.num e2 he2]
    show Turn (φ e.tgt - φ e.src) (ν e) (φ e2.tgt - φ e2.src) (ν e2)
    have v1 := perturb_isVertex_src he
    have v2 := perturb_isVertex_tgt he
    have v3 := perturb_isVertex_src he2
    have v4 := perturb_isVertex_tgt he2
    rcases h3 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨h3, hK.cross_pos _ _ _ _ v1 v2 v3 v4 h4⟩)
    · exact Or.inr (Or.inr ⟨h3, perturb_cross_neg hK v1 v2 v3 v4 h4⟩)
  joint_src := by
    intro e' he' hb hi ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨e2, he2, h1⟩ := h.joint_src e he
      (fun hh => hb (perturb_isBox_map.2 ⟨_, hh, rfl⟩))
      (fun hh => hi (perturb_isIn_map.2 ⟨_, hh, rfl⟩))
      (fun hh => ho (perturb_isOut_map.2 ⟨_, hh, rfl⟩))
    exact ⟨e2.map φ, List.mem_map_of_mem he2, congrArg φ h1⟩
  tgt_inj := by
    intro e1' he1' e2' he2' htt hb
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he1'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he2'
    have h1 : e1.tgt = e2.tgt :=
      hK.inj _ _ (perturb_isVertex_tgt he1) (perturb_isVertex_tgt he2) htt
    rw [h.tgt_inj e1 he1 e2 he2 h1 fun hh => hb (perturb_isBox_map.2 ⟨_, hh, rfl⟩)]
  src_inj := by
    intro e1' he1' e2' he2' hss hb
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he1'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he2'
    have h1 : e1.src = e2.src :=
      hK.inj _ _ (perturb_isVertex_src he1) (perturb_isVertex_src he2) hss
    rw [h.src_inj e1 he1 e2 he2 h1 fun hh => hb (perturb_isBox_map.2 ⟨_, hh, rfl⟩)]
  joint_inner := by
    intro e1' he1' e2' he2' hts
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he1'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he2'
    have hv := perturb_isVertex_tgt he1
    have h1 : e1.tgt = e2.src := hK.inj _ _ hv (perturb_isVertex_src he2) hts
    obtain ⟨h2, h3⟩ := h.joint_inner e1 he1 e2 he2 h1
    exact ⟨fun hh => h2 (perturb_isIn_of_map h hK hv hh),
      fun hh => h3 (perturb_isOut_of_map h hK hv hh)⟩
  box_inner := by
    intro b' hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have hv : C.IsVertex b.1 := Or.inr (List.mem_map_of_mem hb)
    obtain ⟨h2, h3⟩ := h.box_inner b hb
    exact ⟨fun hh => h2 (perturb_isIn_of_map h hK hv hh),
      fun hh => h3 (perturb_isOut_of_map h hK hv hh)⟩
  ins_edge := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨e, he, h1, h2⟩ := h.ins_edge x hx
    refine ⟨e.map φ, List.mem_map_of_mem he, h1.imp (congrArg φ) (congrArg φ), ?_⟩
    rw [hK.num e he]
    exact h2
  outs_edge := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨e, he, h1, h2⟩ := h.outs_edge x hx
    refine ⟨e.map φ, List.mem_map_of_mem he, h1.imp (congrArg φ) (congrArg φ), ?_⟩
    rw [hK.num e he]
    exact h2
  edge_ins := by
    intro e' he' p' hends hin
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨p, hp, rfl⟩ := perturb_isIn_map.1 hin
    have hv := perturb_isVertex_of_isIn h hp
    have hends' : e.EndsAt p :=
      hends.imp (fun hh => hK.inj _ _ (perturb_isVertex_src he) hv hh)
        fun hh => hK.inj _ _ (perturb_isVertex_tgt he) hv hh
    rw [hK.num e he]
    exact List.mem_map.2 ⟨_, h.edge_ins e he p hends' hp, rfl⟩
  edge_outs := by
    intro e' he' p' hends hout
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨p, hp, rfl⟩ := perturb_isOut_map.1 hout
    have hv := perturb_isVertex_of_isOut h hp
    have hends' : e.EndsAt p :=
      hends.imp (fun hh => hK.inj _ _ (perturb_isVertex_src he) hv hh)
        fun hh => hK.inj _ _ (perturb_isVertex_tgt he) hv hh
    rw [hK.num e he]
    exact List.mem_map.2 ⟨_, h.edge_outs e he p hends' hp, rfl⟩
  ins_before := by
    intro x' hx' q' hq' hnq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨q, hq, rfl⟩ := perturb_isVertex_map.1 hq'
    have hxv : C.IsVertex x.1 := perturb_isVertex_of_isIn h (List.mem_map_of_mem hx)
    exact hK.lev_lt _ _ hxv hq
      (h.ins_before x hx q hq fun hh => hnq (perturb_isIn_map.2 ⟨_, hh, rfl⟩))
  outs_after := by
    intro x' hx' q' hq' hnq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨q, hq, rfl⟩ := perturb_isVertex_map.1 hq'
    have hxv : C.IsVertex x.1 := perturb_isVertex_of_isOut h (List.mem_map_of_mem hx)
    exact hK.lev_lt _ _ hq hxv
      (h.outs_after x hx q hq fun hh => hnq (perturb_isOut_map.2 ⟨_, hh, rfl⟩))
  ins_order := by
    show (C.ins.map (Prod.map φ id)).Pairwise _
    rw [List.pairwise_map]
    refine h.ins_order.imp_of_mem fun {a b} ha hb hab => ?_
    rintro a' b' ⟨e1', he1', hj1⟩ ⟨e2', he2', hj2⟩
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he1'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he2'
    have hva : C.IsVertex a.1 := perturb_isVertex_of_isIn h (List.mem_map_of_mem ha)
    have hvb : C.IsVertex b.1 := perturb_isVertex_of_isIn h (List.mem_map_of_mem hb)
    obtain ⟨a0, ha0, rfl, hja⟩ := perturb_joins_of_map hK he1 hva hj1
    obtain ⟨b0, hb0, rfl, hjb⟩ := perturb_joins_of_map hK he2 hvb hj2
    obtain ⟨c1, c2⟩ := hab a0 b0 ⟨e1, he1, hja⟩ ⟨e2, he2, hjb⟩
    exact ⟨perturb_cross_neg hK hva ha0 hva hvb c1, hK.cross_pos _ _ _ _ hvb hb0 hvb hva c2⟩
  outs_order := by
    show (C.outs.map (Prod.map φ id)).Pairwise _
    rw [List.pairwise_map]
    refine h.outs_order.imp_of_mem fun {a b} ha hb hab => ?_
    rintro a' b' ⟨e1', he1', hj1⟩ ⟨e2', he2', hj2⟩
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.1 he1'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 he2'
    have hva : C.IsVertex a.1 := perturb_isVertex_of_isOut h (List.mem_map_of_mem ha)
    have hvb : C.IsVertex b.1 := perturb_isVertex_of_isOut h (List.mem_map_of_mem hb)
    obtain ⟨a0, ha0, rfl, hja⟩ := perturb_joins_of_map hK he1 hva hj1
    obtain ⟨b0, hb0, rfl, hjb⟩ := perturb_joins_of_map hK he2 hvb hj2
    obtain ⟨c1, c2⟩ := hab a0 b0 ⟨e1, he1, hja⟩ ⟨e2, he2, hjb⟩
    exact ⟨perturb_cross_neg hK ha0 hva ha0 hvb c1, hK.cross_pos _ _ _ _ hb0 hvb hb0 hva c2⟩
  box_side := by
    intro b' _ e' he' _
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    show lev δ (φ e.tgt - φ e.src) ≠ 0
    rw [lev_sub, sub_ne_zero]
    exact (perturb_lev_ne hK (perturb_isVertex_src he) (perturb_isVertex_tgt he)
      (perturb_lev_src_ne_lev_tgt h hg he)).symm
  box_dom := by
    intro b' hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact perturb_isFanAt h hg hK (Or.inr (List.mem_map_of_mem hb)) (Or.inr rfl)
      (h.box_dom b hb)
  box_cod := by
    intro b' hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact perturb_isFanAt h hg hK (Or.inr (List.mem_map_of_mem hb)) (Or.inl rfl)
      (h.box_cod b hb)


/-- A map that keeps the position of the vertices of a valid configuration at a generic tilt
moves it to a configuration for which the tilt is generic. -/
private theorem perturb_generic (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ) :
    (C.map φ).Generic δ := by
  intro p' q' hp' hq' hl
  obtain ⟨p, hp, rfl⟩ := perturb_isVertex_map.1 hp'.1
  obtain ⟨q, hq, rfl⟩ := perturb_isVertex_map.1 hq'.1
  have hpi : C.IsInner p :=
    ⟨hp, fun hh => hp'.2.1 (perturb_isIn_map.2 ⟨_, hh, rfl⟩),
      fun hh => hp'.2.2 (perturb_isOut_map.2 ⟨_, hh, rfl⟩)⟩
  by_contra hne
  have hpq : p ≠ q := fun hh => hne (by rw [hh])
  exact perturb_lev_ne hK hp hq (perturb_lev_ne_of_isInner h hg hpi hq hpq) hl

/-! ### The sweep of the moved configuration -/

/-- The generator at the image of a point is the generator at the point, when the map does not
identify the point with another box or end of an edge and keeps the winding numbers. -/
private theorem perturb_genAt_map {es : List (Edge S.Obj)} {bs : List ((ℝ × ℝ) × S.Mor)}
    {p : ℝ × ℝ} (hb : ∀ b ∈ bs, φ b.1 = φ p → b.1 = p)
    (ht : ∀ e ∈ es, φ e.tgt = φ p → e.tgt = p) (hs : ∀ e ∈ es, φ e.src = φ p → e.src = p)
    (hν : ∀ e ∈ es, ν (e.map φ) = ν e) :
    genAt ν (es.map (Edge.map φ)) (bs.map (Prod.map φ id)) (φ p) = genAt ν es bs p := by
  classical
  have e1 : bs.find? ((fun b : (ℝ × ℝ) × S.Mor => decide (b.1 = φ p)) ∘ Prod.map φ id) =
      bs.find? fun b => decide (b.1 = p) :=
    List.find?_congr fun b hbm =>
      decide_eq_decide.2 ⟨fun hh => hb b hbm hh, fun hh => congrArg φ hh⟩
  have e2 : es.find? ((fun e : Edge S.Obj => decide (e.tgt = φ p)) ∘ Edge.map φ) =
      es.find? fun e => decide (e.tgt = p) :=
    List.find?_congr fun e hem =>
      decide_eq_decide.2 ⟨fun hh => ht e hem hh, fun hh => congrArg φ hh⟩
  have e3 : es.find? ((fun e : Edge S.Obj => decide (e.src = φ p)) ∘ Edge.map φ) =
      es.find? fun e => decide (e.src = p) :=
    List.find?_congr fun e hem =>
      decide_eq_decide.2 ⟨fun hh => hs e hem hh, fun hh => congrArg φ hh⟩
  unfold genAt
  rw [List.find?_map, List.find?_map, List.find?_map, e1, e2, e3]
  cases hfb : bs.find? fun b => decide (b.1 = p) with
  | some _ => rfl
  | none =>
    cases hft : es.find? fun e => decide (e.tgt = p) with
    | none => rfl
    | some e =>
      cases hfs : es.find? fun e => decide (e.src = p) with
      | none => rfl
      | some e' =>
        simp only [Option.map_some]
        rw [hν e (List.mem_of_find?_eq_some hft), hν e' (List.mem_of_find?_eq_some hfs)]
        rfl

/-- The generator of the moved configuration at the image of a vertex is the generator at the
vertex. -/
private theorem perturb_genAt (hK : Keeps C δ ν φ) {p : ℝ × ℝ} (hp : C.IsVertex p) :
    genAt ν (C.map φ).edges (C.map φ).boxes (φ p) = genAt ν C.edges C.boxes p :=
  perturb_genAt_map
    (fun _ hb hh => hK.inj _ _ (Or.inr (List.mem_map_of_mem hb)) hp hh)
    (fun _ he hh => hK.inj _ _ (perturb_isVertex_tgt he) hp hh)
    (fun _ he hh => hK.inj _ _ (perturb_isVertex_src he) hp hh) hK.num

/-- A point of a valid configuration that carries a generator is an inner vertex. -/
private theorem perturb_isInner_of_genAt (h : C.Valid δ ν) {p : ℝ × ℝ}
    (hp : (genAt ν C.edges C.boxes p).isSome) : C.IsInner p := by
  unfold genAt at hp
  split at hp
  · rename_i b hb
    have h1 := List.mem_of_find?_eq_some hb
    have h2 : b.1 = p := by simpa using List.find?_some hb
    rw [← h2]
    exact ⟨Or.inr (List.mem_map_of_mem h1), h.box_inner b h1⟩
  · split at hp
    · rename_i e e' he he'
      have h1 := List.mem_of_find?_eq_some he
      have h2 : e.tgt = p := by simpa using List.find?_some he
      have h3 := List.mem_of_find?_eq_some he'
      have h4 : e'.src = p := by simpa using List.find?_some he'
      rw [← h2]
      exact ⟨perturb_isVertex_tgt h1, h.joint_inner e h1 e' h3 (h2.trans h4.symm)⟩
    · simp at hp

/-- In a valid configuration a vertex that lies on an edge is an end of the edge. -/
private theorem perturb_endsAt_of_mem_segment (h : C.Valid δ ν) {p : ℝ × ℝ} (hp : C.IsVertex p)
    {e : Edge S.Obj} (he : e ∈ C.edges) (hmem : p ∈ segment ℝ e.src e.tgt) : e.EndsAt p := by
  rcases hp with ⟨e1, he1, hp⟩ | hp
  · by_cases hee : e = e1
    · rw [hee]
      exact hp
    · have hmem' : p ∈ segment ℝ e1.src e1.tgt := by
        rcases hp with hp | hp
        · rw [← hp]
          exact left_mem_segment ℝ _ _
        · rw [← hp]
          exact right_mem_segment ℝ _ _
      exact (h.planar e he e1 he1 hee p hmem hmem').1
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    exact h.box_planar b hb e he hmem

/-- A point of the line through two points whose level lies strictly between their levels is
on the segment between them. -/
theorem perturb_mem_segment_of_cross_eq_zero {a b p : ℝ × ℝ} (h1 : lev δ a < lev δ p)
    (h2 : lev δ p < lev δ b) (hc : cross (b - a) (p - a) = 0) : p ∈ segment ℝ a b := by
  have hL : 0 < lev δ b - lev δ a := by linarith
  have hc' : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0 := by
    simpa [cross] using hc
  have k1 : (lev δ p - lev δ a) * (b.1 - a.1) = (p.1 - a.1) * (lev δ b - lev δ a) := by
    unfold lev
    linear_combination δ * hc'
  have k2 : (lev δ p - lev δ a) * (b.2 - a.2) = (p.2 - a.2) * (lev δ b - lev δ a) := by
    unfold lev
    linear_combination (-1 : ℝ) * hc'
  refine mem_segment_iff_exists.2 ⟨(lev δ p - lev δ a) / (lev δ b - lev δ a),
    div_nonneg (by linarith) hL.le, (div_le_one hL).2 (by linarith), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, k1, mul_div_cancel_right₀ _ hL.ne']
    ring
  · rw [div_mul_eq_mul_div, k2, mul_div_cancel_right₀ _ hL.ne']
    ring

/-- An inner vertex whose level lies between the levels of the ends of an edge lies on the same
side of the edge before and after the motion. -/
private theorem perturb_cross_iff (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ)
    {p : ℝ × ℝ} (hp : C.IsInner p) {e : Edge S.Obj} (he : e ∈ C.edges) {a b : ℝ × ℝ}
    (hab : (a = e.src ∧ b = e.tgt) ∨ (a = e.tgt ∧ b = e.src)) (h1 : Before δ a p)
    (h2 : Before δ p b) :
    cross (φ b - φ a) (φ p - φ a) < 0 ↔ cross (b - a) (p - a) < 0 := by
  have hva : C.IsVertex a := by
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact perturb_isVertex_src he
    · exact perturb_isVertex_tgt he
  have hvb : C.IsVertex b := by
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact perturb_isVertex_tgt he
    · exact perturb_isVertex_src he
  have hpa : p ≠ a := fun hh => Before.irrefl δ p (hh ▸ h1)
  have hpb : p ≠ b := fun hh => Before.irrefl δ p (hh ▸ h2)
  have l1 : lev δ a < lev δ p :=
    (perturb_before_iff (perturb_lev_ne_of_isInner h hg hp hva hpa).symm).1 h1
  have l2 : lev δ p < lev δ b :=
    (perturb_before_iff (perturb_lev_ne_of_isInner h hg hp hvb hpb)).1 h2
  have hne : cross (b - a) (p - a) ≠ 0 := by
    intro hc
    have hmem := perturb_mem_segment_of_cross_eq_zero l1 l2 hc
    have hends : e.EndsAt p := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact perturb_endsAt_of_mem_segment h hp.1 he hmem
      · exact perturb_endsAt_of_mem_segment h hp.1 he (by rwa [segment_symm])
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hends with hh | hh
      · exact hpa hh.symm
      · exact hpb hh.symm
    · rcases hends with hh | hh
      · exact hpb hh.symm
      · exact hpa hh.symm
  constructor
  · intro hc
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact h3
    · exact absurd (hK.cross_pos a b a p hva hvb hva hp.1 h3) (not_lt.2 hc.le)
  · exact perturb_cross_neg hK hva hvb hva hp.1

/-- A moved edge passes above the image of an inner vertex exactly when the edge passes above
the vertex. -/
private theorem perturb_passesAbove (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ)
    {p : ℝ × ℝ} (hp : C.IsInner p) {e : Edge S.Obj} (he : e ∈ C.edges) :
    (e.map φ).PassesAbove δ (φ p) ↔ e.PassesAbove δ p := by
  have hs := perturb_before_map h hg hK hp (perturb_isVertex_src he)
  have ht := perturb_before_map h hg hK hp (perturb_isVertex_tgt he)
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have h1' := hs.1.1 h1
      have h2' := ht.2.1 h2
      exact Or.inl ⟨h1', h2', (perturb_cross_iff h hg hK hp he (Or.inl ⟨rfl, rfl⟩) h1' h2').1 h3⟩
    · have h1' := ht.1.1 h1
      have h2' := hs.2.1 h2
      exact Or.inr ⟨h1', h2', (perturb_cross_iff h hg hK hp he (Or.inr ⟨rfl, rfl⟩) h1' h2').1 h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨hs.1.2 h1, ht.2.2 h2,
        (perturb_cross_iff h hg hK hp he (Or.inl ⟨rfl, rfl⟩) h1 h2).2 h3⟩
    · exact Or.inr ⟨ht.1.2 h1, hs.2.2 h2,
        (perturb_cross_iff h hg hK hp he (Or.inr ⟨rfl, rfl⟩) h1 h2).2 h3⟩

/-- As many moved edges pass above the image of an inner vertex as edges pass above the
vertex. -/
private theorem perturb_above (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ)
    {p : ℝ × ℝ} (hp : C.IsInner p) :
    above δ (C.map φ).edges (φ p) = above δ C.edges p := by
  classical
  unfold above
  show List.countP _ (C.edges.map (Edge.map φ)) = _
  rw [List.countP_map]
  refine List.countP_congr fun e he => ?_
  simp only [Function.comp_apply, decide_eq_true_iff]
  exact perturb_passesAbove h hg hK hp he

/-- A map that keeps the position of the vertices of a valid configuration at a generic tilt
does not change its sweep. -/
private theorem perturb_sweepAt (h : C.Valid δ ν) (hg : C.Generic δ) (hK : Keeps C δ ν φ)
    (X : List (S.Obj × ℤ)) :
    sweepAt δ ν (C.map φ).edges (C.map φ).boxes X = sweepAt δ ν C.edges C.boxes X := by
  have hev : events δ ν (C.map φ).edges (C.map φ).boxes =
      (events δ ν C.edges C.boxes).map φ := by
    refine events_eq_of ?_ fun p' => ?_
    · rw [List.pairwise_map]
      refine pairwise_events.imp_of_mem fun {a b} ha hb hab => ?_
      have hai := perturb_isInner_of_genAt h (mem_events.1 ha)
      have hbi := perturb_isInner_of_genAt h (mem_events.1 hb)
      exact (perturb_before_map h hg hK hbi hai.1).1.2 hab
    · rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hpi := perturb_isInner_of_genAt h (mem_events.1 hp)
        rw [perturb_genAt hK hpi.1]
        exact mem_events.1 hp
      · intro hs
        have hmem := mem_of_genAt_isSome hs
        have hv : (C.map φ).IsVertex p' := by
          rcases List.mem_append.1 hmem with hm | hm
          · exact Or.inr hm
          · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
            exact Or.inl ⟨e, he, Or.inr rfl⟩
        obtain ⟨p, hp, rfl⟩ := perturb_isVertex_map.1 hv
        rw [perturb_genAt hK hp] at hs
        exact ⟨p, mem_events.2 hs, rfl⟩
  unfold sweepAt skel
  rw [hev, List.filterMap_map]
  congr 1
  refine List.filterMap_congr fun p hp => ?_
  have hpi := perturb_isInner_of_genAt h (mem_events.1 hp)
  simp only [Function.comp_apply]
  rw [perturb_genAt hK hpi.1, perturb_above h hg hK hpi]

/-! ### The theorem -/

/-- A valid configuration at a generic tilt stays valid, the tilt stays generic and the sweep
stays the same word when all points are moved by a map close enough to the identity, provided
that the winding numbers of the edges do not change. -/
theorem Cfg.Valid.eventually_map {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    (hg : C.Generic δ) (hν : ∀ᶠ φ in nearId, ∀ e ∈ C.edges, ν (e.map φ) = ν e) :
    ∀ᶠ φ in nearId, (C.map φ).Valid δ ν ∧ (C.map φ).Generic δ ∧
      sweepAt δ ν (C.map φ).edges (C.map φ).boxes C.dom = sweepAt δ ν C.edges C.boxes C.dom := by
  filter_upwards [perturb_eventually_keeps h hg hν] with φ hK
  exact ⟨perturb_valid h hg hK, perturb_generic h hg hK, perturb_sweepAt h hg hK C.dom⟩

/-- A configuration with its own winding numbers that is valid at a generic tilt `δ₀` and
framed for the vertical sweep lines (the inputs are passed first, the outputs last, and no edge
at a box has changed the sign of its level) stays so when all points are moved by a map close
enough to the identity: the moved configuration is valid for every tilt between `0` and `δ₀`,
the tilt `δ₀` stays generic and the sweep at the tilt `δ₀` stays the same word. -/
theorem Cfg.Valid.eventually_map_robust {C : Cfg S} {δ₀ : ℝ} (h : C.Valid δ₀ Edge.num)
    (hg : C.Generic δ₀)
    (hin : ∀ x ∈ C.ins, ∀ q, C.IsVertex q → ¬ C.IsIn q → lev 0 x.1 < lev 0 q)
    (hout : ∀ x ∈ C.outs, ∀ q, C.IsVertex q → ¬ C.IsOut q → lev 0 q < lev 0 x.1)
    (hbox : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, e.EndsAt b.1 →
      0 < lev 0 (e.tgt - e.src) * lev δ₀ (e.tgt - e.src)) :
    ∀ᶠ φ in nearId, (C.map φ).Robust δ₀ ∧ (C.map φ).Generic δ₀ ∧
      sweepAt δ₀ Edge.num (C.map φ).edges (C.map φ).boxes C.dom =
        sweepAt δ₀ Edge.num C.edges C.boxes C.dom := by
  have hν : ∀ᶠ φ in nearId, ∀ e ∈ C.edges, Edge.num (e.map φ) = Edge.num e :=
    Eventually.of_forall fun _ _ _ => rfl
  filter_upwards [perturb_eventually_keeps h hg hν, perturb_eventually_lev_lt C 0] with φ hK hl
  refine ⟨(perturb_valid h hg hK).robust ?_ ?_ ?_, perturb_generic h hg hK,
    perturb_sweepAt h hg hK C.dom⟩
  · intro x' hx' q' hq' hnq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨q, hq, rfl⟩ := perturb_isVertex_map.1 hq'
    have hxv : C.IsVertex x.1 := perturb_isVertex_of_isIn h (List.mem_map_of_mem hx)
    exact hl _ _ hxv hq (hin x hx q hq fun hh => hnq (perturb_isIn_map.2 ⟨_, hh, rfl⟩))
  · intro x' hx' q' hq' hnq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨q, hq, rfl⟩ := perturb_isVertex_map.1 hq'
    have hxv : C.IsVertex x.1 := perturb_isVertex_of_isOut h (List.mem_map_of_mem hx)
    exact hl _ _ hq hxv (hout x hx q hq fun hh => hnq (perturb_isOut_map.2 ⟨_, hh, rfl⟩))
  · intro b' hb' e' he' hends
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have hvb : C.IsVertex b.1 := Or.inr (List.mem_map_of_mem hb)
    have vs := perturb_isVertex_src he
    have vt := perturb_isVertex_tgt he
    have hends' : e.EndsAt b.1 :=
      hends.imp (fun hh => hK.inj _ _ vs hvb hh) fun hh => hK.inj _ _ vt hvb hh
    have hpos := hbox b hb e he hends'
    show 0 < lev 0 (φ e.tgt - φ e.src) * lev δ₀ (φ e.tgt - φ e.src)
    rw [lev_sub, lev_sub] at hpos ⊢
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact mul_pos (sub_pos.2 (hl _ _ vs vt (sub_pos.1 a1)))
        (sub_pos.2 (hK.lev_lt _ _ vs vt (sub_pos.1 a2)))
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hl _ _ vt vs (sub_neg.1 a1)))
        (sub_neg.2 (hK.lev_lt _ _ vt vs (sub_neg.1 a2)))

end Autonomous
