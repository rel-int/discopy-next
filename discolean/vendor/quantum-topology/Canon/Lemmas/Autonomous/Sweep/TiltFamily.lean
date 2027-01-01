/-
The sweep of a configuration along a family of tilts.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.Autonomous.Sweep.Static
import Canon.Lemmas.Autonomous.Sweep.Tie
import Canon.Lemmas.Autonomous.Sweep.Tilt

/-!
# The sweep along a family of tilts

A robust configuration is valid for every tilt `δ` between `0` and `δ₀`, with the winding
numbers `Edge.numAt δ₀ δ`.  As a function of the tilt its sweep is a word that does not change
to the right of any tilt: the order of finitely many points and the directions of finitely many
edges are the same for all slightly larger tilts.  To the left of a tilt the word is the same
when no two inner vertices lie on one sweep line, and it changes by the one-tie lemma when
exactly one pair does.  Hence the class of the sweep in the word category is locally constant,
so it is the same at the tilts `0` and `δ₁` (`Cfg.Robust.eqv_sweepAt_of`).

The two inputs of the argument, the static theorem (the sweep of a valid configuration at a
generic tilt is a path) and the one-tie lemma, enter `Cfg.Robust.eqv_sweepAt_of` as hypotheses
on the configuration; `Cfg.Robust.eqv_sweepAt` is the result with the two inputs supplied.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-- A point that carries a generator is a box, or the target of an edge and the source of an
edge. -/
private theorem genAt_isSome_cases {ν : Edge S.Obj → ℤ} {es : List (Edge S.Obj)}
    {bs : List ((ℝ × ℝ) × S.Mor)} {p : ℝ × ℝ} (h : (genAt ν es bs p).isSome) :
    p ∈ bs.map Prod.fst ∨ ∃ e ∈ es, ∃ e' ∈ es, e.tgt = p ∧ e'.src = p := by
  unfold genAt at h
  split at h
  · rename_i b hb
    have h1 := List.mem_of_find?_eq_some hb
    have h2 : b.1 = p := by simpa using List.find?_some hb
    exact Or.inl (List.mem_map.2 ⟨b, h1, h2⟩)
  · split at h
    · rename_i e e' he he'
      have h1 := List.mem_of_find?_eq_some he
      have h2 : e.tgt = p := by simpa using List.find?_some he
      have h3 := List.mem_of_find?_eq_some he'
      have h4 : e'.src = p := by simpa using List.find?_some he'
      exact Or.inr ⟨e, h1, e', h3, h2, h4⟩
    · simp at h

/-- The winding number of an edge is the same for two tilts below `δ₀` for which the edge runs
the same way. -/
private theorem numAt_eq_of_before_iff {α : Type u} {δ₀ δ δ' : ℝ} (hδ : δ < δ₀) (hδ' : δ' < δ₀)
    (e : Edge α) (h : Before δ' e.src e.tgt ↔ Before δ e.src e.tgt) :
    e.numAt δ₀ δ' = e.numAt δ₀ δ := by
  have h' : (Fwd δ₀ (e.tgt - e.src) ↔ Fwd δ' (e.tgt - e.src)) ↔
      (Fwd δ₀ (e.tgt - e.src) ↔ Fwd δ (e.tgt - e.src)) := by
    rw [fwd_sub_iff_before δ', fwd_sub_iff_before δ, h]
  unfold Edge.numAt corr
  rw [if_pos hδ, if_pos hδ']
  by_cases hc : (Fwd δ₀ (e.tgt - e.src) ↔ Fwd δ (e.tgt - e.src))
  · rw [if_pos hc, if_pos (h'.2 hc)]
  · rw [if_neg hc, if_neg fun hc' => hc (h'.1 hc')]

/-- Two distinct points do not lie on one sweep line of any tilt slightly smaller than a given
one. -/
private theorem eventually_lt_lev_ne (δ : ℝ) {u w : ℝ × ℝ} (h : u ≠ w) :
    ∀ᶠ δ' in 𝓝[<] δ, lev δ' u ≠ lev δ' w := by
  by_cases hl : lev δ u = lev δ w
  · have hy : u.2 ≠ w.2 := by
      intro hy
      refine h (Prod.ext ?_ hy)
      simp only [lev, hy] at hl
      linarith
    filter_upwards [self_mem_nhdsWithin] with δ' hδ h'
    have hδ : δ' < δ := hδ
    have key : (δ' - δ) * (w.2 - u.2) = 0 := by
      simp only [lev] at hl h'
      linear_combination hl - h'
    rcases mul_eq_zero.1 key with h1 | h1
    · linarith
    · exact hy (by linarith)
  · have hc : ∀ p : ℝ × ℝ, Continuous fun δ : ℝ => lev δ p := fun p => by
      unfold lev
      fun_prop
    exact nhdsWithin_le_nhds ((isOpen_ne_fun (hc u) (hc w)).mem_nhds hl)

namespace Cfg

variable {C : Cfg S}

/-- A configuration has finitely many vertices. -/
private theorem finite_isVertex (C : Cfg S) : {p | C.IsVertex p}.Finite := by
  have h : {p | C.IsVertex p} ⊆
      {p | p ∈ C.boxes.map Prod.fst ++ (C.edges.map Edge.src ++ C.edges.map Edge.tgt)} := by
    rintro p (⟨e, he, hp | hp⟩ | hp)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, hp⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, hp⟩))
    · exact List.mem_append_left _ hp
  exact (List.finite_toSet _).subset h

/-- The vertices of a configuration are passed in the same order by the sweep lines of tilt `δ`
and by those of every slightly larger tilt. -/
private theorem eventually_gt_before_iff_vertex (C : Cfg S) (δ : ℝ) :
    ∀ᶠ δ' in 𝓝[>] δ, ∀ u, C.IsVertex u → ∀ w, C.IsVertex w →
      (Before δ' u w ↔ Before δ u w) :=
  (Filter.eventually_all_finite C.finite_isVertex).2 fun u _ =>
    (Filter.eventually_all_finite C.finite_isVertex).2 fun w _ => eventually_gt_before_iff δ u w

/-- Two vertices of a configuration that do not lie on one sweep line of tilt `δ` are passed in
the same order by the sweep lines of every slightly smaller tilt. -/
private theorem eventually_lt_before_iff_vertex (C : Cfg S) (δ : ℝ) :
    ∀ᶠ δ' in 𝓝[<] δ, ∀ u, C.IsVertex u → ∀ w, C.IsVertex w → lev δ u ≠ lev δ w →
      (Before δ' u w ↔ Before δ u w) := by
  refine (Filter.eventually_all_finite C.finite_isVertex).2 fun u _ =>
    (Filter.eventually_all_finite C.finite_isVertex).2 fun w _ => ?_
  by_cases h : lev δ u = lev δ w
  · exact Filter.Eventually.of_forall fun δ' h' => absurd h h'
  · exact (eventually_lt_before_iff δ h).mono fun δ' h' _ => h'

/-- A tilt for which no two distinct vertices lie on one sweep line is generic. -/
private theorem generic_of_forall_lev_ne {δ : ℝ}
    (h : ∀ u, C.IsVertex u → ∀ w, C.IsVertex w → u ≠ w → lev δ u ≠ lev δ w) : C.Generic δ :=
  fun p q hp hq hl => by_contra fun hne => h p hp.1 q hq.1 hne hl

/-- Every tilt slightly larger than a given one is generic for a configuration. -/
private theorem eventually_gt_generic (C : Cfg S) (δ : ℝ) : ∀ᶠ δ' in 𝓝[>] δ, C.Generic δ' := by
  have h : ∀ᶠ δ' in 𝓝[>] δ, ∀ u, C.IsVertex u → ∀ w, C.IsVertex w → u ≠ w →
      lev δ' u ≠ lev δ' w := by
    refine (Filter.eventually_all_finite C.finite_isVertex).2 fun u _ =>
      (Filter.eventually_all_finite C.finite_isVertex).2 fun w _ => ?_
    by_cases h : u = w
    · exact Filter.Eventually.of_forall fun δ' h' => absurd h h'
    · exact (eventually_gt_lev_ne δ h).mono fun δ' h' _ => h'
  exact h.mono fun δ' hδ' => generic_of_forall_lev_ne hδ'

/-- Every tilt slightly smaller than a given one is generic for a configuration. -/
private theorem eventually_lt_generic (C : Cfg S) (δ : ℝ) : ∀ᶠ δ' in 𝓝[<] δ, C.Generic δ' := by
  have h : ∀ᶠ δ' in 𝓝[<] δ, ∀ u, C.IsVertex u → ∀ w, C.IsVertex w → u ≠ w →
      lev δ' u ≠ lev δ' w := by
    refine (Filter.eventually_all_finite C.finite_isVertex).2 fun u _ =>
      (Filter.eventually_all_finite C.finite_isVertex).2 fun w _ => ?_
    by_cases h : u = w
    · exact Filter.Eventually.of_forall fun δ' h' => absurd h h'
    · exact (eventually_lt_lev_ne δ h).mono fun δ' h' _ => h'
  exact h.mono fun δ' hδ' => generic_of_forall_lev_ne hδ'

/-- In a valid configuration the points that carry a generator are inner vertices. -/
private theorem Valid.isInner_of_genAt_isSome {δ : ℝ} {ν ν' : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    {p : ℝ × ℝ} (hp : (genAt ν' C.edges C.boxes p).isSome) : C.IsInner p := by
  rcases genAt_isSome_cases hp with hb | ⟨e, he, e', he', h1, h2⟩
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    exact ⟨Or.inr hb, h.box_inner b hb'⟩
  · subst h1
    exact ⟨Or.inl ⟨e, he, Or.inr rfl⟩, h.joint_inner e he e' he' h2.symm⟩

/-- In a valid configuration a vertex on the sweep line of an inner vertex is an inner
vertex. -/
private theorem Valid.isInner_of_lev_eq {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    {u w : ℝ × ℝ} (hu : C.IsInner u) (hw : C.IsVertex w) (hl : lev δ u = lev δ w) :
    C.IsInner w := by
  refine ⟨hw, fun hin => ?_, fun hout => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hin
    exact absurd hl (h.ins_before x hx u hu.1 hu.2.1).ne'
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hout
    exact absurd hl (h.outs_after x hx u hu.1 hu.2.2).ne

/-- In a valid configuration the two ends of an edge are distinct. -/
private theorem Valid.src_ne_tgt {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    {e : Edge S.Obj} (he : e ∈ C.edges) : e.src ≠ e.tgt := by
  intro hst
  have h0 : ¬ Fwd δ (0 : ℝ × ℝ) := by
    simp [Fwd, lev]
  rcases h.runs e he with ⟨-, hf⟩ | ⟨-, hf⟩
  · rw [hst, sub_self] at hf
    exact h0 hf
  · rw [hst, sub_self, neg_zero] at hf
    exact h0 hf

/-- In a valid configuration no edge joins two input points. -/
private theorem Valid.not_isIn_of_joins {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    {e : Edge S.Obj} (he : e ∈ C.edges) {p q : ℝ × ℝ} (hj : e.Joins p q) (hp : C.IsIn p) :
    ¬ C.IsIn q := by
  intro hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
  have hne : x.1 ≠ y.1 := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact h.src_ne_tgt he
    · rw [← h1, ← h2]
      exact (h.src_ne_tgt he).symm
  have hxy : x ≠ y := fun hxy => hne (by rw [hxy])
  have hc : ∀ v : ℝ × ℝ, cross v v = 0 := fun v => by
    simp only [cross]
    ring
  have hsymm : Std.Symm fun a b : (ℝ × ℝ) × S.Obj × ℤ => ¬ ∃ e ∈ C.edges, e.Joins a.1 b.1 :=
    ⟨fun a b hab hex => hab (hex.imp fun e he => ⟨he.1, he.2.symm⟩)⟩
  have key : C.ins.Pairwise fun a b => ¬ ∃ e ∈ C.edges, e.Joins a.1 b.1 :=
    h.ins_order.imp (by
      intro a b hab hex
      have h1 := (hab b.1 a.1 hex (hex.imp fun e he => ⟨he.1, he.2.symm⟩)).1
      rw [hc] at h1
      exact lt_irrefl _ h1)
  exact key.forall hx hy hxy ⟨e, he, hj⟩

/-- In a valid configuration no edge joins two output points. -/
private theorem Valid.not_isOut_of_joins {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    {e : Edge S.Obj} (he : e ∈ C.edges) {p q : ℝ × ℝ} (hj : e.Joins p q) (hp : C.IsOut p) :
    ¬ C.IsOut q := by
  intro hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
  have hne : x.1 ≠ y.1 := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact h.src_ne_tgt he
    · rw [← h1, ← h2]
      exact (h.src_ne_tgt he).symm
  have hxy : x ≠ y := fun hxy => hne (by rw [hxy])
  have hc : ∀ v : ℝ × ℝ, cross v 0 = 0 := fun v => by
    simp [cross]
  have hsymm : Std.Symm fun a b : (ℝ × ℝ) × S.Obj × ℤ => ¬ ∃ e ∈ C.edges, e.Joins a.1 b.1 :=
    ⟨fun a b hab hex => hab (hex.imp fun e he => ⟨he.1, he.2.symm⟩)⟩
  have key : C.outs.Pairwise fun a b => ¬ ∃ e ∈ C.edges, e.Joins a.1 b.1 :=
    h.outs_order.imp (by
      intro a b hab hex
      have h1 := (hab b.1 a.1 hex (hex.imp fun e he => ⟨he.1, he.2.symm⟩)).1
      rw [sub_self, hc] at h1
      exact lt_irrefl _ h1)
  exact key.forall hx hy hxy ⟨e, he, hj⟩

/-- In a valid configuration without ties the two ends of an edge do not lie on one sweep
line. -/
private theorem Valid.lev_src_ne_lev_tgt {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    (hg : C.Generic δ) {e : Edge S.Obj} (he : e ∈ C.edges) : lev δ e.src ≠ lev δ e.tgt := by
  intro hl
  have hva : C.IsVertex e.src := Or.inl ⟨e, he, Or.inl rfl⟩
  have hvb : C.IsVertex e.tgt := Or.inl ⟨e, he, Or.inr rfl⟩
  have hj : e.Joins e.src e.tgt := Or.inl ⟨rfl, rfl⟩
  by_cases ha : C.IsIn e.src
  · obtain ⟨x, hx, hxa⟩ := List.mem_map.1 ha
    have := h.ins_before x hx e.tgt hvb (h.not_isIn_of_joins he hj ha)
    rw [hxa] at this
    exact this.ne hl
  by_cases hb : C.IsIn e.tgt
  · obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
    have := h.ins_before y hy e.src hva ha
    rw [hyb] at this
    exact this.ne' hl
  by_cases ha' : C.IsOut e.src
  · obtain ⟨x, hx, hxa⟩ := List.mem_map.1 ha'
    have := h.outs_after x hx e.tgt hvb (h.not_isOut_of_joins he hj ha')
    rw [hxa] at this
    exact this.ne' hl
  by_cases hb' : C.IsOut e.tgt
  · obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb'
    have := h.outs_after y hy e.src hva ha'
    rw [hyb] at this
    exact this.ne hl
  exact h.src_ne_tgt he (hg e.src e.tgt ⟨hva, ha, ha'⟩ ⟨hvb, hb, hb'⟩ hl)

/-- The sweeps of a valid configuration at two tilts below `δ₀` are the same word when the
sweep lines of the two tilts pass the ends of every edge in the same order, and every inner
vertex and every vertex in the same order. -/
private theorem Valid.sweepAt_numAt_eq {δ₀ δ δ' : ℝ} (h : C.Valid δ (Edge.numAt δ₀ δ))
    (hδ : δ < δ₀) (hδ' : δ' < δ₀)
    (he : ∀ e ∈ C.edges, (Before δ' e.src e.tgt ↔ Before δ e.src e.tgt))
    (ho : ∀ u, C.IsInner u → ∀ w, C.IsVertex w →
      (Before δ' u w ↔ Before δ u w) ∧ (Before δ' w u ↔ Before δ w u)) :
    sweepAt δ' (Edge.numAt δ₀ δ') C.edges C.boxes C.dom =
      sweepAt δ (Edge.numAt δ₀ δ) C.edges C.boxes C.dom := by
  rw [sweepAt_congr_num (ν' := Edge.numAt δ₀ δ) fun e he' =>
    numAt_eq_of_before_iff hδ hδ' e (he e he')]
  refine sweepAt_congr_tilt (fun u hu w hw => ho u (h.isInner_of_genAt_isSome hu) w ?_) _
  rcases hw with hw | hw
  · exact Or.inl hw
  · exact (h.isInner_of_genAt_isSome hw).1

/-- The sweep of a robust configuration is the same word at a tilt and at every slightly
larger tilt. -/
private theorem Robust.eventually_gt_sweepAt_eq {δ₀ δ : ℝ} (h : C.Robust δ₀) (h0 : 0 ≤ δ)
    (h1 : δ < δ₀) :
    ∀ᶠ δ' in 𝓝[>] δ, sweepAt δ' (Edge.numAt δ₀ δ') C.edges C.boxes C.dom =
      sweepAt δ (Edge.numAt δ₀ δ) C.edges C.boxes C.dom := by
  filter_upwards [C.eventually_gt_before_iff_vertex δ, Ioo_mem_nhdsGT h1] with δ' hδ' hI
  exact (h δ (Set.mem_uIcc_of_le h0 h1.le)).sweepAt_numAt_eq h1 hI.2
    (fun e he => hδ' _ (Or.inl ⟨e, he, Or.inl rfl⟩) _ (Or.inl ⟨e, he, Or.inr rfl⟩))
    fun u hu w hw => ⟨hδ' u hu.1 w hw, hδ' w hw u hu.1⟩

/-- The sweep of a robust configuration is a path at every tilt below `δ₀`, when it is one at
the generic tilts. -/
private theorem Robust.isPath_sweepAt {δ₀ δ : ℝ} (h : C.Robust δ₀) (h0 : 0 ≤ δ) (h1 : δ < δ₀)
    (hstat : ∀ {δ : ℝ} {ν : Edge S.Obj → ℤ}, C.Valid δ ν → C.Generic δ →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod) :
    IsPath C.dom (sweepAt δ (Edge.numAt δ₀ δ) C.edges C.boxes C.dom) C.cod := by
  obtain ⟨δ', hδ', hg, hI⟩ := ((h.eventually_gt_sweepAt_eq h0 h1).and
    ((C.eventually_gt_generic δ).and (Ioo_mem_nhdsGT h1))).exists
  rw [← hδ']
  exact hstat (h δ' (Set.mem_uIcc_of_le (h0.trans hI.1.le) hI.2.le)) hg

/-- The class of the sweep of a robust configuration is the same at a tilt with at most one
tie and at every slightly smaller tilt, given the static theorem and the one-tie lemma for the
configuration. -/
private theorem Robust.eventually_lt_eqv {δ₀ δ : ℝ} (h : C.Robust δ₀) (hδ : 0 < δ)
    (h1 : δ < δ₀) (hs : C.SimpleTies δ)
    (hstat : ∀ {δ : ℝ} {ν : Edge S.Obj → ℤ}, C.Valid δ ν → C.Generic δ →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    (htie : ∀ {δ δ' : ℝ} {ν : Edge S.Obj → ℤ}, δ' < δ → C.Valid δ ν →
      C.Valid δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) → C.Generic δ' →
      ∀ {p q : ℝ × ℝ}, C.IsInner p → C.IsInner q → lev δ p = lev δ q → p.2 < q.2 →
      (∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
        (Before δ' u w ↔ Before δ u w)) →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod →
      IsPath C.dom
        (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom) C.cod →
      Eqv C.dom C.cod
        (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom)
        (sweepAt δ ν C.edges C.boxes C.dom)) :
    ∀ᶠ δ' in 𝓝[<] δ, 0 ≤ δ' → Eqv C.dom C.cod
      (sweepAt δ (Edge.numAt δ₀ δ) C.edges C.boxes C.dom)
      (sweepAt δ' (Edge.numAt δ₀ δ') C.edges C.boxes C.dom) := by
  filter_upwards [C.eventually_lt_before_iff_vertex δ, C.eventually_lt_generic δ,
    self_mem_nhdsWithin] with δ' hδ' hg' hlt h0'
  have hlt : δ' < δ := hlt
  have hv := h δ (Set.mem_uIcc_of_le hδ.le h1.le)
  have hv' := h δ' (Set.mem_uIcc_of_le h0' (hlt.trans h1).le)
  have hty := h.isPath_sweepAt hδ.le h1 hstat
  have hty' := h.isPath_sweepAt h0' (hlt.trans h1) hstat
  -- the order of an inner vertex and a vertex that are not tied
  have hord : ∀ u w, C.IsInner u → C.IsVertex w → (u ≠ w → ¬ (C.IsInner w ∧ lev δ u = lev δ w)) →
      (Before δ' u w ↔ Before δ u w) ∧ (Before δ' w u ↔ Before δ w u) := by
    intro u w hu hw hn
    by_cases huw : u = w
    · subst huw
      exact ⟨iff_of_false (Before.irrefl _ _) (Before.irrefl _ _),
        iff_of_false (Before.irrefl _ _) (Before.irrefl _ _)⟩
    · have hl : lev δ u ≠ lev δ w := fun hl => hn huw ⟨hv.isInner_of_lev_eq hu hw hl, hl⟩
      exact ⟨hδ' u hu.1 w hw hl, hδ' w hw u hu.1 hl.symm⟩
  by_cases hg : C.Generic δ
  · -- no tie: the same word
    have heq := hv.sweepAt_numAt_eq h1 (hlt.trans h1)
      (fun e he => hδ' _ (Or.inl ⟨e, he, Or.inl rfl⟩) _ (Or.inl ⟨e, he, Or.inr rfl⟩)
        (hv.lev_src_ne_lev_tgt hg he))
      fun u hu w hw => hord u w hu hw fun huw hw' => huw (hg u w hu hw'.1 hw'.2)
    exact Eqv.of_eq heq.symm hty
  · -- one tie
    obtain ⟨p, q, hp, hq, hl, hne⟩ : ∃ p q, C.IsInner p ∧ C.IsInner q ∧ lev δ p = lev δ q ∧
        p ≠ q := by
      by_contra hcon
      exact hg fun p q hp hq hl => by_contra fun hne => hcon ⟨p, q, hp, hq, hl, hne⟩
    wlog hy : p.2 < q.2 generalizing p q
    · have hy' : q.2 < p.2 := by
        refine lt_of_le_of_ne (not_lt.1 hy) fun hqp => hne (Prod.ext ?_ hqp.symm)
        simp only [lev, hqp] at hl
        linarith
      exact this q p hq hp hl.symm (Ne.symm hne) hy'
    have hfun : Edge.numAt δ₀ δ' =
        fun e : Edge S.Obj => Edge.numAt δ₀ δ e + corr δ δ' (e.tgt - e.src) := by
      funext e
      simp only [Edge.numAt]
      rw [add_assoc, corr_add hlt.le h1.le]
    rw [hfun] at hv' hty' ⊢
    refine (htie hlt hv hv' hg' hp hq hl hy (fun u w hu hw n1 n2 => ?_) hty hty').symm
    refine (hord u w hu hw fun huw hw' => ?_).1
    rcases hs p q u w hp hq hu hw'.1 hne huw hl hw'.2 with h2 | h2
    · exact n1 h2
    · exact n2 h2

/-- **The sweep along a family of tilts.**  Let the configuration `C` be robust for the tilt
`δ₀`, and let `0 ≤ δ₁ < δ₀` be such that for every tilt in `(0, δ₁]` at most one pair of inner
vertices lies on one sweep line.  Then the sweeps of `C` at the tilts `0` and `δ₁` have the same
class in the word category, provided that the sweep of `C` at a generic tilt is a path (the
static theorem, `hstat`) and that the sweeps at a tilt with one tie and at a smaller, generic
tilt with the same order of the other vertices have the same class (the one-tie lemma,
`htie`). -/
theorem Robust.eqv_sweepAt_of {δ₀ δ₁ : ℝ} (h : C.Robust δ₀) (h0 : 0 ≤ δ₁) (h1 : δ₁ < δ₀)
    (hs : ∀ δ ∈ Set.Ioc 0 δ₁, C.SimpleTies δ)
    (hstat : ∀ {δ : ℝ} {ν : Edge S.Obj → ℤ}, C.Valid δ ν → C.Generic δ →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    (htie : ∀ {δ δ' : ℝ} {ν : Edge S.Obj → ℤ}, δ' < δ → C.Valid δ ν →
      C.Valid δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) → C.Generic δ' →
      ∀ {p q : ℝ × ℝ}, C.IsInner p → C.IsInner q → lev δ p = lev δ q → p.2 < q.2 →
      (∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
        (Before δ' u w ↔ Before δ u w)) →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod →
      IsPath C.dom
        (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom) C.cod →
      Eqv C.dom C.cod
        (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom)
        (sweepAt δ ν C.edges C.boxes C.dom)) :
    Eqv C.dom C.cod (sweepAt 0 (Edge.numAt δ₀ 0) C.edges C.boxes C.dom)
      (sweepAt δ₁ (Edge.numAt δ₀ δ₁) C.edges C.boxes C.dom) := by
  refine eqv_of_locally (w := fun δ => sweepAt δ (Edge.numAt δ₀ δ) C.edges C.boxes C.dom) h0
    fun δ hδ => ?_
  have hlt : δ < δ₀ := hδ.2.trans_lt h1
  have hty := h.isPath_sweepAt hδ.1 hlt hstat
  rw [eventually_nhdsWithin_iff, ← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup,
    eventually_sup]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases hδ.1.eq_or_lt with h0' | h0'
    · filter_upwards [self_mem_nhdsWithin] with δ' hδ' hI
      have hδ' : δ' < δ := hδ'
      exact absurd hI.1 (not_le.2 (h0' ▸ hδ'))
    · exact (h.eventually_lt_eqv h0' hlt (hs δ ⟨h0', hδ.2⟩) hstat htie).mono
        fun δ' h' hI => h' hI.1
  · exact (h.eventually_gt_sweepAt_eq hδ.1 hlt).mono fun δ' h' _ => Eqv.of_eq h'.symm hty
  · exact Filter.eventually_pure.2 fun _ => Eqv.refl hty

/-- The sweeps of a robust configuration at the tilts `0` and `δ₁ < δ₀` have the same class in
the word category, when at most one pair of inner vertices lies on one sweep line of each tilt
between them. -/
theorem Robust.eqv_sweepAt {δ₀ δ₁ : ℝ} (h : C.Robust δ₀) (h0 : 0 ≤ δ₁) (h1 : δ₁ < δ₀)
    (hs : ∀ δ ∈ Set.Ioc 0 δ₁, C.SimpleTies δ) :
    Eqv C.dom C.cod (sweepAt 0 (Edge.numAt δ₀ 0) C.edges C.boxes C.dom)
      (sweepAt δ₁ (Edge.numAt δ₀ δ₁) C.edges C.boxes C.dom) :=
  h.eqv_sweepAt_of h0 h1 hs (fun hv hg => hv.isPath_sweepAt hg)
    (fun hlt hv hv' hg' _ _ hp hq hpq hy hord hty hty' =>
      hv.eqv_sweepAt_of_tie hlt hv' hg' hp hq hpq hy hord hty hty')

end Cfg

end Autonomous
