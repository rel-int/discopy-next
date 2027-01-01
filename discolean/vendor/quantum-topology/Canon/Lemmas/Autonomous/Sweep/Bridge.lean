/-
A diagram is a valid configuration, also for slightly tilted sweep lines.
-/
import Canon.Lemmas.Autonomous.Sweep.Static
import Canon.Lemmas.Autonomous.Sweep.Tilt

/-!
# From diagrams to configurations

The configuration of a diagram (`Diagram.cfg`) satisfies the laws of a configuration for
vertical sweep lines, the winding numbers being those of the edges (`Diagram.cfg_valid`).  For
every slightly tilted family of sweep lines the laws still hold, no two vertices lie on one
sweep line, every edge keeps its direction, and the sweep is the sweep of the diagram
(`Diagram.eventually_tilt`, `Diagram.exists_tilt`): the laws only depend on the order in which
the sweep line passes the finitely many vertices, and this order is the same for all small
positive tilts.  As the sweep of a valid configuration at a generic tilt is a path of the word
category, so is the sweep of a diagram (`Diagram.isPath_sweep`).
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-! ### Vertical sweep lines -/

/-- For vertical sweep lines, running forward has its meaning for diagrams. -/
private theorem bridge_fwd_zero (v : ℝ × ℝ) : Fwd 0 v ↔ Forward v := by
  simp [Fwd, lev, Forward]

/-- For vertical sweep lines, the agreement of a direction with a winding number has its meaning
for diagrams. -/
private theorem bridge_runsAt_zero (v : ℝ × ℝ) (n : ℤ) : RunsAt 0 v n ↔ Runs v n := by
  simp only [RunsAt, Runs, bridge_fwd_zero]

/-- For vertical sweep lines and the winding numbers of the edges, the fans of a configuration
are the fans of a diagram. -/
private theorem bridge_isFanAt_zero {α : Type u} (edges : List (Edge α)) (p : ℝ × ℝ) (s : ℝ)
    (ws : List (α × ℤ)) : IsFanAt 0 Edge.num edges p s ws ↔ IsFan edges p s ws := by
  simp only [IsFanAt, IsFan, lev_zero, Prod.fst_sub, Edge.label]

namespace Diagram

variable (D : Diagram S)

/-- An input point of the configuration of a diagram lies on the left side. -/
private theorem bridge_fst_of_isIn {p : ℝ × ℝ} (h : D.cfg.IsIn p) : p.1 = D.left := by
  simp only [Cfg.IsIn, cfg, List.map_map, List.mem_map, Function.comp_apply] at h
  obtain ⟨x, -, rfl⟩ := h
  rfl

/-- An output point of the configuration of a diagram lies on the right side. -/
private theorem bridge_fst_of_isOut {p : ℝ × ℝ} (h : D.cfg.IsOut p) : p.1 = D.right := by
  simp only [Cfg.IsOut, cfg, List.map_map, List.mem_map, Function.comp_apply] at h
  obtain ⟨x, -, rfl⟩ := h
  rfl

/-- An end point of an edge on the left side is an input of the configuration of the diagram,
with the label of the edge. -/
private theorem bridge_mem_ins {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ} (hp : e.EndsAt p)
    (h : p.1 = D.left) : (p, (e.obj, e.num)) ∈ D.cfg.ins := by
  have h1 := (D.edge_ins e he p hp h).1
  have h2 : p = (D.left, p.2) := Prod.ext h rfl
  simp only [cfg, List.mem_map]
  exact ⟨(p.2, e.label), h1, by rw [h2]; rfl⟩

/-- An end point of an edge on the right side is an output of the configuration of the diagram,
with the label of the edge. -/
private theorem bridge_mem_outs {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ}
    (hp : e.EndsAt p) (h : p.1 = D.right) : (p, (e.obj, e.num)) ∈ D.cfg.outs := by
  have h1 := (D.edge_outs e he p hp h).1
  have h2 : p = (D.right, p.2) := Prod.ext h rfl
  simp only [cfg, List.mem_map]
  exact ⟨(p.2, e.label), h1, by rw [h2]; rfl⟩

/-- An end point of an edge that is not an input lies on the right of the left side. -/
private theorem bridge_left_lt {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ} (hp : e.EndsAt p)
    (h : ¬ D.cfg.IsIn p) : D.left < p.1 := by
  refine lt_of_le_of_ne (D.edge_mem e he p hp).1 fun h' => h ?_
  exact List.mem_map.2 ⟨_, D.bridge_mem_ins he hp h'.symm, rfl⟩

/-- An end point of an edge that is not an output lies on the left of the right side. -/
private theorem bridge_lt_right {e : Edge S.Obj} (he : e ∈ D.edges) {p : ℝ × ℝ}
    (hp : e.EndsAt p) (h : ¬ D.cfg.IsOut p) : p.1 < D.right := by
  refine lt_of_le_of_ne (D.edge_mem e he p hp).2.1 fun h' => h ?_
  exact List.mem_map.2 ⟨_, D.bridge_mem_outs he hp h', rfl⟩

/-- A vertex that is not an input lies on the right of the left side. -/
private theorem bridge_left_lt_of_isVertex {q : ℝ × ℝ} (hq : D.cfg.IsVertex q)
    (h : ¬ D.cfg.IsIn q) : D.left < q.1 := by
  rcases hq with ⟨e, he, hq⟩ | hq
  · exact D.bridge_left_lt he hq h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    exact (D.box_mem b hb).1

/-- A vertex that is not an output lies on the left of the right side. -/
private theorem bridge_lt_right_of_isVertex {q : ℝ × ℝ} (hq : D.cfg.IsVertex q)
    (h : ¬ D.cfg.IsOut q) : q.1 < D.right := by
  rcases hq with ⟨e, he, hq⟩ | hq
  · exact D.bridge_lt_right he hq h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    exact (D.box_mem b hb).2.1

/-- The far end of an edge at an input of a diagram lies on the right of the left side. -/
private theorem bridge_left_lt_of_joins {e : Edge S.Obj} (he : e ∈ D.edges) {y : ℝ}
    {q : ℝ × ℝ} (h : e.Joins (D.left, y) q) : D.left < q.1 := by
  have h1 : e.EndsAt (D.left, y) := by
    rcases h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have h2 : e.EndsAt q := by
    rcases h with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have h3 := (D.edge_ins e he _ h1 rfl).2
  refine lt_of_le_of_ne (D.edge_mem e he q h2).1 fun h' => h3 ?_
  rcases h with h | h
  · rw [h.1, h.2, ← h']
  · rw [h.1, h.2, ← h']

/-- The far end of an edge at an output of a diagram lies on the left of the right side. -/
private theorem bridge_lt_right_of_joins {e : Edge S.Obj} (he : e ∈ D.edges) {y : ℝ}
    {q : ℝ × ℝ} (h : e.Joins (D.right, y) q) : q.1 < D.right := by
  have h1 : e.EndsAt (D.right, y) := by
    rcases h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have h2 : e.EndsAt q := by
    rcases h with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1
  have h3 := (D.edge_outs e he _ h1 rfl).2
  refine lt_of_le_of_ne (D.edge_mem e he q h2).2.1 fun h' => h3 ?_
  rcases h with h | h
  · rw [h.1, h.2, h']
  · rw [h.1, h.2, h']

/-- The configuration of a diagram satisfies the laws of a configuration for vertical sweep
lines, with the winding numbers of its edges. -/
theorem cfg_valid : D.cfg.Valid 0 Edge.num where
  edges_nodup := D.edges_nodup
  boxes_nodup := D.boxes_nodup
  runs e he := (bridge_runsAt_zero _ _).2 (D.edge_runs e he)
  planar := D.planar
  box_planar := D.box_planar
  joint_tgt e he hb hi ho :=
    D.joint_tgt e he (D.bridge_left_lt he (Or.inr rfl) hi) (D.bridge_lt_right he (Or.inr rfl) ho)
      hb
  joint_src e he hb hi ho :=
    D.joint_src e he (D.bridge_left_lt he (Or.inl rfl) hi) (D.bridge_lt_right he (Or.inl rfl) ho)
      hb
  tgt_inj := D.tgt_inj
  src_inj := D.src_inj
  joint_inner e he e' he' h := by
    have h1 := D.joint_mem e he e' he' h
    exact ⟨fun hi => h1.1.ne' (D.bridge_fst_of_isIn hi),
      fun ho => h1.2.ne (D.bridge_fst_of_isOut ho)⟩
  box_inner b hb := by
    have h1 := D.box_mem b hb
    exact ⟨fun hi => h1.1.ne' (D.bridge_fst_of_isIn hi),
      fun ho => h1.2.1.ne (D.bridge_fst_of_isOut ho)⟩
  ins_edge x hx := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he, h1, h2⟩ := D.ins_edge y hy
    exact ⟨e, he, h1, h2⟩
  outs_edge x hx := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he, h1, h2⟩ := D.outs_edge y hy
    exact ⟨e, he, h1, h2⟩
  edge_ins e he p hp hi := D.bridge_mem_ins he hp (D.bridge_fst_of_isIn hi)
  edge_outs e he p hp ho := D.bridge_mem_outs he hp (D.bridge_fst_of_isOut ho)
  ins_before x hx q hq hi := by
    rw [lev_zero, lev_zero, D.bridge_fst_of_isIn (List.mem_map_of_mem hx)]
    exact D.bridge_left_lt_of_isVertex hq hi
  outs_after x hx q hq ho := by
    rw [lev_zero, lev_zero, D.bridge_fst_of_isOut (List.mem_map_of_mem hx)]
    exact D.bridge_lt_right_of_isVertex hq ho
  ins_order := by
    refine List.pairwise_map.2 (D.ins_sorted.imp fun {a b} hab a' b' ha hb => ?_)
    obtain ⟨e, he, hj⟩ := ha
    obtain ⟨e', he', hj'⟩ := hb
    have h1 := D.bridge_left_lt_of_joins he hj
    have h2 := D.bridge_left_lt_of_joins he' hj'
    simp only [cross, Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, sub_zero]
    exact ⟨mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 hab),
      mul_pos (sub_pos.2 h2) (sub_pos.2 hab)⟩
  outs_order := by
    refine List.pairwise_map.2 (D.outs_sorted.imp fun {a b} hab a' b' ha hb => ?_)
    obtain ⟨e, he, hj⟩ := ha
    obtain ⟨e', he', hj'⟩ := hb
    have h1 := D.bridge_lt_right_of_joins he hj
    have h2 := D.bridge_lt_right_of_joins he' hj'
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    constructor
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hab)]
    · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hab)]
  box_side b hb e he h := by
    rw [lev_zero, Prod.fst_sub, sub_ne_zero]
    exact (D.box_side b hb e he h).symm
  box_dom b hb := (bridge_isFanAt_zero _ _ _ _).2 (D.box_dom b hb)
  box_cod b hb := (bridge_isFanAt_zero _ _ _ _).2 (D.box_cod b hb)

/-! ### Slightly tilted sweep lines -/

/-- A product with a fixed first factor keeps its sign when the second factor is replaced by a
number of the same sign. -/
private theorem bridge_mul_pos_iff {s a b : ℝ} (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    0 < s * a ↔ 0 < s * b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [mul_pos_iff_of_pos_right ha, mul_pos_iff_of_pos_right hb]
  · rw [← neg_mul_neg s a, ← neg_mul_neg s b, mul_pos_iff_of_pos_right (neg_pos.2 ha),
      mul_pos_iff_of_pos_right (neg_pos.2 hb)]

/-- The configuration of a diagram has finitely many vertices. -/
private theorem bridge_finite_isVertex : {p | D.cfg.IsVertex p}.Finite := by
  refine (List.finite_toSet (D.edges.map Edge.src ++ D.edges.map Edge.tgt ++
    D.boxes.map Prod.fst)).subset ?_
  rintro p (⟨e, he, rfl | rfl⟩ | hp)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  · exact List.mem_append_right _ hp

/-- If the sweep lines of tilt `δ` pass the vertices of a diagram in the same order as the
vertical lines, and no two vertices lie on one of them, then the configuration of the diagram
satisfies the laws for the tilt `δ`, the tilt is generic, the sweep is the sweep of the
diagram, and every edge keeps its direction. -/
private theorem bridge_of_order {δ : ℝ}
    (hA : ∀ u, D.cfg.IsVertex u → ∀ w, D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w))
    (hB : ∀ u, D.cfg.IsVertex u → ∀ w, D.cfg.IsVertex w → u ≠ w → lev δ u ≠ lev δ w) :
    D.cfg.Valid δ Edge.num ∧ D.cfg.Generic δ ∧
      sweepAt δ Edge.num D.edges D.boxes D.dom = D.sweep ∧
      ∀ e ∈ D.edges, (Fwd δ (e.tgt - e.src) ↔ Fwd 0 (e.tgt - e.src)) := by
  have hv := D.cfg_valid
  -- a strict inequality between the abscissas of two vertices persists
  have hC : ∀ u, D.cfg.IsVertex u → ∀ w, D.cfg.IsVertex w → lev 0 u < lev 0 w →
      lev δ u < lev δ w := by
    intro u hu w hw h
    rcases (hA u hu w hw).2 (Or.inl h) with h1 | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (hB u hu w hw fun e => by rw [e] at h; exact lt_irrefl _ h)
  have hsrc : ∀ e ∈ D.edges, D.cfg.IsVertex e.src := fun e he => Or.inl ⟨e, he, Or.inl rfl⟩
  have htgt : ∀ e ∈ D.edges, D.cfg.IsVertex e.tgt := fun e he => Or.inl ⟨e, he, Or.inr rfl⟩
  have hgen : ∀ u, (Autonomous.genAt Edge.num D.edges D.boxes u).isSome → D.cfg.IsVertex u := by
    intro u hu
    rcases List.mem_append.1 (mem_of_genAt_isSome hu) with h | h
    · exact Or.inr h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact htgt e he
  have hF : ∀ e ∈ D.edges, (Fwd δ (e.tgt - e.src) ↔ Fwd 0 (e.tgt - e.src)) := fun e he => by
    rw [fwd_sub_iff_before, fwd_sub_iff_before]
    exact hA _ (hsrc e he) _ (htgt e he)
  have hF' : ∀ e ∈ D.edges, (Fwd δ (-(e.tgt - e.src)) ↔ Fwd 0 (-(e.tgt - e.src))) :=
    fun e he => by
      rw [neg_sub, fwd_sub_iff_before, fwd_sub_iff_before]
      exact hA _ (htgt e he) _ (hsrc e he)
  -- the fans at the boxes: the far ends of the edges at a box stay on their sides
  have hfan : ∀ b ∈ D.boxes, ∀ s ws, IsFanAt 0 Edge.num D.edges b.1 s ws →
      IsFanAt δ Edge.num D.edges b.1 s ws := by
    rintro b hb s ws ⟨l, h1, h2, h3, h4⟩
    have hbv : D.cfg.IsVertex b.1 := Or.inr (List.mem_map_of_mem hb)
    have key : ∀ e ∈ D.edges, ∀ q, e.Joins b.1 q →
        (0 < s * lev 0 (q - b.1) ↔ 0 < s * lev δ (q - b.1)) := by
      intro e he q hj
      have hq : D.cfg.IsVertex q := by
        rcases hj with h | h
        · exact Or.inl ⟨e, he, Or.inr h.2⟩
        · exact Or.inl ⟨e, he, Or.inl h.1⟩
      have hne : lev 0 q ≠ lev 0 b.1 := by
        rcases hj with h | h
        · have h5 := hv.box_side b hb e he (Or.inl h.1)
          rw [lev_sub, h.1, h.2] at h5
          exact sub_ne_zero.1 h5
        · have h5 := hv.box_side b hb e he (Or.inr h.2)
          rw [lev_sub, h.1, h.2] at h5
          exact (sub_ne_zero.1 h5).symm
      rw [lev_sub, lev_sub]
      rcases lt_or_gt_of_ne hne with h | h
      · exact bridge_mul_pos_iff (Or.inr ⟨sub_neg.2 h, sub_neg.2 (hC q hq b.1 hbv h)⟩)
      · exact bridge_mul_pos_iff (Or.inl ⟨sub_pos.2 h, sub_pos.2 (hC b.1 hbv q hq h)⟩)
    refine ⟨l, h1, h2, fun x hx => ?_, fun e he q hj hq => ?_⟩
    · obtain ⟨h5, e, he, hj, h6⟩ := h3 x hx
      exact ⟨(key e he x.1 hj).1 h5, e, he, hj, h6⟩
    · exact h4 e he q hj ((key e he q hj).2 hq)
  refine ⟨{
    edges_nodup := hv.edges_nodup
    boxes_nodup := hv.boxes_nodup
    runs := fun e he => (hv.runs e he).imp (fun h => ⟨h.1, (hF e he).2 h.2⟩)
      fun h => ⟨h.1, (hF' e he).2 h.2⟩
    planar := hv.planar
    box_planar := hv.box_planar
    joint_tgt := hv.joint_tgt
    joint_src := hv.joint_src
    tgt_inj := hv.tgt_inj
    src_inj := hv.src_inj
    joint_inner := hv.joint_inner
    box_inner := hv.box_inner
    ins_edge := hv.ins_edge
    outs_edge := hv.outs_edge
    edge_ins := hv.edge_ins
    edge_outs := hv.edge_outs
    ins_before := fun x hx q hq hi => by
      obtain ⟨e, he, hx', -⟩ := hv.ins_edge x hx
      exact hC x.1 (Or.inl ⟨e, he, hx'⟩) q hq (hv.ins_before x hx q hq hi)
    outs_after := fun x hx q hq ho => by
      obtain ⟨e, he, hx', -⟩ := hv.outs_edge x hx
      exact hC q hq x.1 (Or.inl ⟨e, he, hx'⟩) (hv.outs_after x hx q hq ho)
    ins_order := hv.ins_order
    outs_order := hv.outs_order
    box_side := fun b hb e he _ => by
      rw [lev_sub, sub_ne_zero]
      exact hB _ (htgt e he) _ (hsrc e he) (D.edge_ne e he).symm
    box_dom := fun b hb => hfan b hb _ _ (hv.box_dom b hb)
    box_cod := fun b hb => hfan b hb _ _ (hv.box_cod b hb) }, ?_, ?_, hF⟩
  · exact fun p q hp hq h => by_contra fun hne => hB p hp.1 q hq.1 hne h
  · refine sweepAt_congr_tilt (fun u hu w hw => ?_) D.dom
    have hw' : D.cfg.IsVertex w := hw.elim Or.inl (hgen w)
    exact ⟨hA u (hgen u hu) w hw', hA w hw' u (hgen u hu)⟩

/-- For every slightly tilted family of sweep lines, the configuration of a diagram satisfies
the laws of a configuration, no two of its vertices lie on one sweep line, its sweep is the
sweep of the diagram, and every edge keeps its direction. -/
theorem eventually_tilt :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), D.cfg.Valid δ Edge.num ∧ D.cfg.Generic δ ∧
      sweepAt δ Edge.num D.edges D.boxes D.dom = D.sweep ∧
      ∀ e ∈ D.edges, (Fwd δ (e.tgt - e.src) ↔ Fwd 0 (e.tgt - e.src)) := by
  have hfin := D.bridge_finite_isVertex
  have hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ {p | D.cfg.IsVertex p},
      ∀ w ∈ {p | D.cfg.IsVertex p}, (Before δ u w ↔ Before 0 u w) :=
    (eventually_all_finite hfin).2 fun u _ => (eventually_all_finite hfin).2 fun w _ =>
      eventually_gt_before_iff 0 u w
  have hB : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ {p | D.cfg.IsVertex p},
      ∀ w ∈ {p | D.cfg.IsVertex p}, u ≠ w → lev δ u ≠ lev δ w :=
    (eventually_all_finite hfin).2 fun u _ => (eventually_all_finite hfin).2 fun w _ => by
      by_cases h : u = w
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (eventually_gt_lev_ne 0 h).mono fun _ h' _ => h'
  filter_upwards [hA, hB] with δ h1 h2
  exact D.bridge_of_order h1 h2

/-- There is a positive bound such that for all tilts from zero up to the bound the
configuration of a diagram satisfies the laws of a configuration, its sweep is the sweep of the
diagram and every edge keeps its direction, and such that the positive tilts up to the bound are
generic. -/
theorem exists_tilt :
    ∃ δ₀ > 0, (∀ δ ∈ Set.Icc 0 δ₀, D.cfg.Valid δ Edge.num ∧
      sweepAt δ Edge.num D.edges D.boxes D.dom = D.sweep ∧
      ∀ e ∈ D.edges, (Fwd δ (e.tgt - e.src) ↔ Fwd 0 (e.tgt - e.src))) ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, D.cfg.Generic δ := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 D.eventually_tilt
  have hu' : (0 : ℝ) < u := hu
  refine ⟨u / 2, half_pos hu', fun δ hδ => ?_, fun δ hδ => ?_⟩
  · rcases hδ.1.eq_or_lt with h | h
    · subst h
      exact ⟨D.cfg_valid, rfl, fun e _ => Iff.rfl⟩
    · have h1 := hsub ⟨h, hδ.2.trans_lt (half_lt_self hu')⟩
      exact ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
  · exact (hsub ⟨hδ.1, hδ.2.trans_lt (half_lt_self hu')⟩).2.1

/-- The sweep of a diagram is a path of the word category from the domain of the diagram to its
codomain. -/
theorem isPath_sweep : IsPath D.dom D.sweep D.cod := by
  obtain ⟨δ, hv, hg, hs, -⟩ := D.eventually_tilt.exists
  have h := hv.isPath_sweepAt hg
  have hdom : D.cfg.dom = D.dom := by
    simp only [Cfg.dom, cfg, Diagram.dom, List.map_map]
    rfl
  have hcod : D.cfg.cod = D.cod := by
    simp only [Cfg.cod, cfg, Diagram.cod, List.map_map]
    rfl
  rw [hdom, hcod] at h
  rw [← hs]
  exact h

end Diagram

end Autonomous
