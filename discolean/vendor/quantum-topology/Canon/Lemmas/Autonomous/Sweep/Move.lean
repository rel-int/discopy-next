/-
Moving one vertex of a configuration does not change the class of its sweep.
-/
import Canon.Lemmas.Autonomous.Sweep.Perturb
import Canon.Lemmas.Autonomous.Sweep.TiltFamily
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Moving one vertex

Let `B` be a configuration whose points are at least `2 * ε` apart and such that every
configuration obtained from it by moving its points by less than `ε` is robust and generic for
one tilt `δ₀ > 0`.  Then changing the position of one point does not change the class of the
sweep for vertical lines (`Cfg.eqv_sweepAt_update_of`).

The point is moved along a segment, and the class of the sweep is locally constant along the
move.  At a time `s₀` choose a tilt `δ₁ > 0` such that no two inner vertices of the
configuration of time `s₀` lie on one sweep line of a tilt in `(0, δ₁]`.  At every time of the
move, two inner vertices on one sweep line of such a tilt include the moving vertex, and only
one pair at a time can do so; hence the sweep for vertical lines has the class of the sweep of
tilt `δ₁`, by the invariance of the class of the sweep of a robust configuration along a family
of tilts with simple ties.  For the times near `s₀` the sweeps of tilt `δ₁` are the same word
(`Cfg.Valid.eventually_map`), because `δ₁` is generic at the time `s₀`.

That invariance is a hypothesis of `Cfg.eqv_sweepAt_update_of`, the form of the result proved
here.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-! ### The points of a moved configuration -/

/-- The vertices of a moved configuration are the images of the vertices. -/
private theorem move_isVertex_map (C : Cfg S) (φ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (C.map φ).IsVertex x ↔ ∃ p, C.IsVertex p ∧ φ p = x := by
  constructor
  · rintro (⟨e', he', h⟩ | h)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      rcases h with h | h
      · exact ⟨e.src, Or.inl ⟨e, he, Or.inl rfl⟩, h⟩
      · exact ⟨e.tgt, Or.inl ⟨e, he, Or.inr rfl⟩, h⟩
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      exact ⟨b.1, Or.inr (List.mem_map_of_mem hb), rfl⟩
  · rintro ⟨p, (⟨e, he, h⟩ | h), rfl⟩
    · refine Or.inl ⟨e.map φ, List.mem_map_of_mem he, ?_⟩
      rcases h with h | h
      · exact Or.inl (congrArg φ h)
      · exact Or.inr (congrArg φ h)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact Or.inr (List.mem_map.2 ⟨Prod.map φ id b, List.mem_map_of_mem hb, rfl⟩)

/-- The input points of a moved configuration are the images of the input points. -/
private theorem move_isIn_map (C : Cfg S) (φ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (C.map φ).IsIn x ↔ ∃ p, C.IsIn p ∧ φ p = x := by
  constructor
  · intro h
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ⟨b.1, List.mem_map_of_mem hb, rfl⟩
  · rintro ⟨p, h, rfl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨Prod.map φ id b, List.mem_map_of_mem hb, rfl⟩

/-- The output points of a moved configuration are the images of the output points. -/
private theorem move_isOut_map (C : Cfg S) (φ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (C.map φ).IsOut x ↔ ∃ p, C.IsOut p ∧ φ p = x := by
  constructor
  · intro h
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ⟨b.1, List.mem_map_of_mem hb, rfl⟩
  · rintro ⟨p, h, rfl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨Prod.map φ id b, List.mem_map_of_mem hb, rfl⟩

/-- The inner vertices of a configuration moved by a map that is injective on its points are
the images of the inner vertices. -/
private theorem move_isInner_map {C : Cfg S} {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ p q, (C.IsVertex p ∨ C.IsIn p ∨ C.IsOut p) → (C.IsVertex q ∨ C.IsIn q ∨ C.IsOut q) →
      φ p = φ q → p = q) (x : ℝ × ℝ) :
    (C.map φ).IsInner x ↔ ∃ p, C.IsInner p ∧ φ p = x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, hp, rfl⟩ := (move_isVertex_map C φ _).1 h1
    exact ⟨p, ⟨hp, fun h => h2 ((move_isIn_map C φ _).2 ⟨p, h, rfl⟩),
      fun h => h3 ((move_isOut_map C φ _).2 ⟨p, h, rfl⟩)⟩, rfl⟩
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨(move_isVertex_map C φ _).2 ⟨p, h1, rfl⟩, fun h => ?_, fun h => ?_⟩
    · obtain ⟨q, hq, hqp⟩ := (move_isIn_map C φ _).1 h
      exact h2 (hφ q p (Or.inr (Or.inl hq)) (Or.inl h1) hqp ▸ hq)
    · obtain ⟨q, hq, hqp⟩ := (move_isOut_map C φ _).1 h
      exact h3 (hφ q p (Or.inr (Or.inr hq)) (Or.inl h1) hqp ▸ hq)

/-- A map that moves every point by less than half the distance of two points does not
identify them. -/
private theorem move_eq_of_close {ε : ℝ} {φ φ' : ℝ × ℝ → ℝ × ℝ} {p q : ℝ × ℝ}
    (hφ : dist (φ p) p < ε) (hφ' : dist (φ' q) q < ε) (hpq : p ≠ q → 2 * ε ≤ dist p q)
    (h : φ p = φ' q) : p = q := by
  by_contra hne
  have h1 := hpq hne
  have h2 : dist p q ≤ dist (φ p) p + dist (φ' q) q := by
    calc dist p q ≤ dist p (φ p) + dist (φ p) q := dist_triangle _ _ _
      _ = dist (φ p) p + dist (φ' q) q := by rw [dist_comm p, h]
  linarith

/-- Two distinct members of a list whose members are pairwise related are related in one
order or the other. -/
private theorem move_pairwise_or {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  have : Std.Symm fun a b => R a b ∨ R b a := ⟨fun _ _ => Or.symm⟩
  exact (h.imp (S := fun a b => R a b ∨ R b a) Or.inl).forall ha hb hab

/-- The cross product of a vector with itself vanishes. -/
private theorem move_cross_self (u : ℝ × ℝ) : cross u u = 0 := by
  simp only [cross]
  ring

/-- In a valid configuration at a generic tilt the two ends of an edge lie on different sweep
lines. -/
private theorem move_lev_src_ne_lev_tgt {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}
    (h : C.Valid δ ν) (hg : C.Generic δ) {e : Edge S.Obj} (he : e ∈ C.edges) :
    lev δ e.src ≠ lev δ e.tgt := by
  intro hl
  have hne : e.src ≠ e.tgt := by
    intro h0
    have h1 := h.runs e he
    rw [h0, sub_self] at h1
    rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · simp [Fwd, lev] at h1
    · simp [Fwd, lev] at h1
  have hvs : C.IsVertex e.src := Or.inl ⟨e, he, Or.inl rfl⟩
  have hvt : C.IsVertex e.tgt := Or.inl ⟨e, he, Or.inr rfl⟩
  have hj : e.Joins e.src e.tgt := Or.inl ⟨rfl, rfl⟩
  have hj' : e.Joins e.tgt e.src := Or.inr ⟨rfl, rfl⟩
  by_cases hsi : C.IsIn e.src
  · obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hsi
    by_cases hti : C.IsIn e.tgt
    · obtain ⟨y, hy, hyt⟩ := List.mem_map.1 hti
      have hxy : x ≠ y := fun hxy => hne (by rw [← hxs, ← hyt, hxy])
      rcases move_pairwise_or h.ins_order hx hy hxy with h1 | h1
      · have h2 := (h1 e.tgt e.src ⟨e, he, hxs ▸ hj⟩ ⟨e, he, hyt ▸ hj'⟩).1
        rw [hxs, hyt, move_cross_self] at h2
        exact lt_irrefl _ h2
      · have h2 := (h1 e.src e.tgt ⟨e, he, hyt ▸ hj'⟩ ⟨e, he, hxs ▸ hj⟩).1
        rw [hxs, hyt, move_cross_self] at h2
        exact lt_irrefl _ h2
    · have h1 := h.ins_before x hx e.tgt hvt hti
      rw [hxs] at h1
      exact h1.ne hl
  · by_cases hti : C.IsIn e.tgt
    · obtain ⟨y, hy, hyt⟩ := List.mem_map.1 hti
      have h1 := h.ins_before y hy e.src hvs hsi
      rw [hyt] at h1
      exact h1.ne' hl
    · by_cases hso : C.IsOut e.src
      · obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hso
        by_cases hto : C.IsOut e.tgt
        · obtain ⟨y, hy, hyt⟩ := List.mem_map.1 hto
          have hxy : x ≠ y := fun hxy => hne (by rw [← hxs, ← hyt, hxy])
          rcases move_pairwise_or h.outs_order hx hy hxy with h1 | h1
          · have h2 := (h1 e.tgt e.src ⟨e, he, hxs ▸ hj⟩ ⟨e, he, hyt ▸ hj'⟩).1
            rw [hyt, sub_self] at h2
            simp [cross] at h2
          · have h2 := (h1 e.src e.tgt ⟨e, he, hyt ▸ hj'⟩ ⟨e, he, hxs ▸ hj⟩).1
            rw [hxs, sub_self] at h2
            simp [cross] at h2
        · have h1 := h.outs_after x hx e.tgt hvt hto
          rw [hxs] at h1
          exact h1.ne' hl
      · by_cases hto : C.IsOut e.tgt
        · obtain ⟨y, hy, hyt⟩ := List.mem_map.1 hto
          have h1 := h.outs_after y hy e.src hvs hso
          rw [hyt] at h1
          exact h1.ne hl
        · exact hne (hg _ _ ⟨hvs, hsi, hso⟩ ⟨hvt, hti, hto⟩ hl)

/-! ### Winding numbers of a slightly moved configuration -/

/-- The level of a point depends continuously on the point. -/
private theorem move_continuous_lev (δ : ℝ) : Continuous fun p : ℝ × ℝ => lev δ p := by
  unfold lev
  fun_prop

/-- If two points lie on different sweep lines, the vector between them runs forward or
backward as before after the points are moved a little. -/
private theorem move_eventually_fwd_iff {δ : ℝ} {u w : ℝ × ℝ} (h : lev δ u ≠ lev δ w) :
    ∀ᶠ φ in nearId, (Fwd δ (φ w - φ u) ↔ Fwd δ (w - u)) := by
  have hu : Tendsto (fun φ : ℝ × ℝ → ℝ × ℝ => lev δ (φ u)) nearId (𝓝 (lev δ u)) :=
    (move_continuous_lev δ).continuousAt.tendsto.comp (tendsto_nearId_apply u)
  have hw : Tendsto (fun φ : ℝ × ℝ → ℝ × ℝ => lev δ (φ w)) nearId (𝓝 (lev δ w)) :=
    (move_continuous_lev δ).continuousAt.tendsto.comp (tendsto_nearId_apply w)
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hu.eventually_lt hw h] with φ hφ
    exact iff_of_true (Or.inl (by rw [lev_sub]; linarith)) (Or.inl (by rw [lev_sub]; linarith))
  · filter_upwards [hw.eventually_lt hu h] with φ hφ
    have h1 : lev δ (φ w - φ u) < 0 := by rw [lev_sub]; linarith
    have h2 : lev δ (w - u) < 0 := by rw [lev_sub]; linarith
    refine iff_of_false ?_ ?_
    · rintro (h3 | ⟨h3, -⟩) <;> linarith
    · rintro (h3 | ⟨h3, -⟩) <;> linarith

/-- A property that holds eventually for each member of a list holds eventually for all its
members at once. -/
private theorem move_eventually_all {α ι : Type*} {f : Filter α} {P : ι → α → Prop}
    (l : List ι) (h : ∀ i ∈ l, ∀ᶠ x in f, P i x) : ∀ᶠ x in f, ∀ i ∈ l, P i x := by
  induction l with
  | nil => exact Eventually.of_forall fun x i hi => absurd hi List.not_mem_nil
  | cons a l ih =>
    filter_upwards [h a List.mem_cons_self,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi)] with x hx hx' i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hx
    · exact hx' i hi

/-- If a configuration is valid and generic for the tilts `δ₀` and `δ`, the winding numbers
with respect to the tilt `δ` of its edges do not change when its points are moved a little. -/
private theorem move_eventually_numAt {C : Cfg S} {δ₀ δ : ℝ} {ν₀ ν : Edge S.Obj → ℤ}
    (h₀ : C.Valid δ₀ ν₀) (hg₀ : C.Generic δ₀) (h : C.Valid δ ν) (hg : C.Generic δ) :
    ∀ᶠ φ in nearId, ∀ e ∈ C.edges, Edge.numAt δ₀ δ (e.map φ) = Edge.numAt δ₀ δ e := by
  refine move_eventually_all C.edges fun e he => ?_
  filter_upwards [move_eventually_fwd_iff (move_lev_src_ne_lev_tgt h₀ hg₀ he),
    move_eventually_fwd_iff (move_lev_src_ne_lev_tgt h hg he)] with φ h1 h2
  have h3 : (Fwd δ₀ (φ e.tgt - φ e.src) ↔ Fwd δ (φ e.tgt - φ e.src)) ↔
      (Fwd δ₀ (e.tgt - e.src) ↔ Fwd δ (e.tgt - e.src)) := by rw [h1, h2]
  have h4 : corr δ₀ δ (φ e.tgt - φ e.src) = corr δ₀ δ (e.tgt - e.src) := by
    classical
    unfold corr
    exact if_congr h3 rfl rfl
  exact congrArg (fun n => e.num + n) h4

/-! ### Ties -/

/-- Every tilt slightly larger than a given one is generic for a configuration. -/
private theorem move_eventually_generic (C : Cfg S) (δ₁ : ℝ) :
    ∀ᶠ δ in 𝓝[>] δ₁, C.Generic δ := by
  set L : List (ℝ × ℝ) :=
    C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst with hL
  have hmem : ∀ p, C.IsVertex p → p ∈ L := by
    rintro p (⟨e, he, h | h⟩ | h)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, h⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, h⟩))
    · exact List.mem_append_right _ h
  have key : ∀ᶠ δ in 𝓝[>] δ₁, ∀ p ∈ L, ∀ q ∈ L, p ≠ q → lev δ p ≠ lev δ q := by
    refine move_eventually_all L fun p _ => move_eventually_all L fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun δ h => (h hpq).elim
    · exact (eventually_gt_lev_ne δ₁ hpq).mono fun δ h _ => h
  filter_upwards [key] with δ hδ p q hp hq hl
  by_contra hne
  exact hδ p (hmem p hp.1) q (hmem q hq.1) hne hl

/-- There are arbitrarily small positive tilts below which every positive tilt is generic for
a configuration. -/
private theorem move_exists_generic (C : Cfg S) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ < δ₀ ∧ ∀ δ ∈ Set.Ioc 0 δ₁, C.Generic δ := by
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (move_eventually_generic C 0)
  have hη' : 0 < η := hη
  refine ⟨min (η / 2) (δ₀ / 2), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), fun δ hδ => hsub ⟨hδ.1, ?_⟩⟩
  exact (hδ.2.trans (min_le_left _ _)).trans_lt (by linarith)

/-- If all inner vertices but one of a configuration are inner vertices of a configuration
for which the tilt is generic, at most one pair of its inner vertices lies on one sweep line. -/
private theorem move_simpleTies {C C' : Cfg S} {δ : ℝ} (m : ℝ × ℝ)
    (h : ∀ x, C'.IsInner x → x ≠ m → C.IsInner x) (hg : C.Generic δ) : C'.SimpleTies δ := by
  intro p q p' q' hp hq hp' hq' hpq hpq' hl hl'
  have key : ∀ a b, C'.IsInner a → C'.IsInner b → a ≠ m → b ≠ m → lev δ a = lev δ b → a = b :=
    fun a b ha hb ham hbm hab => hg a b (h a ha ham) (h b hb hbm) hab
  by_cases hpm : p = m
  · have hqm : q ≠ m := fun h => hpq (hpm.trans h.symm)
    by_cases hp'm : p' = m
    · have hq'm : q' ≠ m := fun h => hpq' (hp'm.trans h.symm)
      exact Or.inl ⟨hp'm.trans hpm.symm,
        key q' q hq' hq hq'm hqm (by rw [← hl', hp'm, ← hpm, hl])⟩
    · have hq'm : q' = m := by
        by_contra hq'm
        exact hpq' (key p' q' hp' hq' hp'm hq'm hl')
      exact Or.inr ⟨key p' q hp' hq hp'm hqm (by rw [hl', hq'm, ← hpm, hl]),
        hq'm.trans hpm.symm⟩
  · have hqm : q = m := by
      by_contra hqm
      exact hpq (key p q hp hq hpm hqm hl)
    by_cases hp'm : p' = m
    · have hq'm : q' ≠ m := fun h => hpq' (hp'm.trans h.symm)
      exact Or.inr ⟨hp'm.trans hqm.symm,
        key q' p hq' hp hq'm hpm (by rw [← hl', hp'm, ← hqm, hl])⟩
    · have hq'm : q' = m := by
        by_contra hq'm
        exact hpq' (key p' q' hp' hq' hp'm hq'm hl')
      exact Or.inl ⟨key p' p hp' hp hp'm hpm (by rw [hl', hq'm, ← hqm, hl]),
        hq'm.trans hqm.symm⟩

/-! ### Moving one vertex along a segment -/

open Classical in
/-- The map `ψ` with its value at `v` moved towards `w`: at time `s` the value at `v` is the
point `(1 - s) • ψ v + s • w` of the segment from `ψ v` to `w`. -/
private noncomputable def movePath (ψ : ℝ × ℝ → ℝ × ℝ) (v w : ℝ × ℝ) (s : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Function.update ψ v ((1 - s) • ψ v + s • w)

/-- The move starts at the map `ψ`. -/
private theorem movePath_zero (ψ : ℝ × ℝ → ℝ × ℝ) (v w : ℝ × ℝ) : movePath ψ v w 0 = ψ := by
  simp [movePath]

open Classical in
/-- The move ends at the map `ψ` with the value `w` at `v`. -/
private theorem movePath_one (ψ : ℝ × ℝ → ℝ × ℝ) (v w : ℝ × ℝ) :
    movePath ψ v w 1 = Function.update ψ v w := by
  simp [movePath]

/-- The move does not change the values at the points other than `v`. -/
private theorem movePath_of_ne (ψ : ℝ × ℝ → ℝ × ℝ) (v w : ℝ × ℝ) (s : ℝ) {p : ℝ × ℝ}
    (hp : p ≠ v) : movePath ψ v w s p = ψ p := by
  simp [movePath, hp]

/-- The value at `v` during the move. -/
private theorem movePath_self (ψ : ℝ × ℝ → ℝ × ℝ) (v w : ℝ × ℝ) (s : ℝ) :
    movePath ψ v w s v = (1 - s) • ψ v + s • w := by
  simp [movePath]

/-- During the move every point stays as close to its original position as at the two ends
of the move. -/
private theorem dist_movePath_lt {ε : ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ∀ p, dist (ψ p) p < ε)
    {v w : ℝ × ℝ} (hw : dist w v < ε) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    dist (movePath ψ v w s p) p < ε := by
  by_cases hp : p = v
  · subst hp
    rw [movePath_self]
    exact Metric.mem_ball.1 ((convex_ball p ε) (Metric.mem_ball.2 (hψ p)) (Metric.mem_ball.2 hw)
      (sub_nonneg.2 hs.2) hs.1 (by ring))
  · rw [movePath_of_ne _ _ _ _ hp]
    exact hψ p

/-- The value at `v` depends continuously on the time. -/
private theorem continuous_movePath (ψ : ℝ × ℝ → ℝ × ℝ) (v w : ℝ × ℝ) :
    Continuous fun s : ℝ => movePath ψ v w s v := by
  simp only [movePath_self]
  fun_prop

/-- During the move of one vertex the sweep for vertical lines has the same class as the sweep
for every tilt below which the positive tilts are generic for the configuration at one time
of the move: at these tilts the only ties involve the moving vertex. -/
private theorem move_eqv_tilt {B : Cfg S} {δ₀ ε : ℝ}
    (hfam : ∀ (C : Cfg S) (δ₁ : ℝ), C.Robust δ₀ → 0 ≤ δ₁ → δ₁ < δ₀ →
      (∀ δ ∈ Set.Ioc 0 δ₁, C.SimpleTies δ) →
      Eqv C.dom C.cod (sweepAt 0 (Edge.numAt δ₀ 0) C.edges C.boxes C.dom)
        (sweepAt δ₁ (Edge.numAt δ₀ δ₁) C.edges C.boxes C.dom))
    (hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < ε) →
      (B.map ψ).Robust δ₀ ∧ (B.map ψ).Generic δ₀)
    (hsep : ∀ u w, (B.IsVertex u ∨ B.IsIn u ∨ B.IsOut u) → (B.IsVertex w ∨ B.IsIn w ∨ B.IsOut w) →
      u ≠ w → 2 * ε ≤ dist u w)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ∀ p, dist (ψ p) p < ε) {v w : ℝ × ℝ} (hw : dist w v < ε)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) {δ₁ : ℝ}
    (h0 : 0 ≤ δ₁) (h1 : δ₁ < δ₀)
    (hg : ∀ δ ∈ Set.Ioc 0 δ₁, (B.map (movePath ψ v w s₀)).Generic δ) :
    Eqv B.dom B.cod
      (sweepAt 0 (Edge.numAt δ₀ 0) (B.map (movePath ψ v w s)).edges
        (B.map (movePath ψ v w s)).boxes B.dom)
      (sweepAt δ₁ (Edge.numAt δ₀ δ₁) (B.map (movePath ψ v w s)).edges
        (B.map (movePath ψ v w s)).boxes B.dom) := by
  have hinj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p q, (B.IsVertex p ∨ B.IsIn p ∨ B.IsOut p) →
      (B.IsVertex q ∨ B.IsIn q ∨ B.IsOut q) → movePath ψ v w t p = movePath ψ v w t q → p = q :=
    fun t ht p q hp hq h => move_eq_of_close (dist_movePath_lt hψ hw ht p)
      (dist_movePath_lt hψ hw ht q) (hsep p q hp hq) h
  have hst : ∀ δ ∈ Set.Ioc 0 δ₁, (B.map (movePath ψ v w s)).SimpleTies δ := by
    intro δ hδ
    refine move_simpleTies (movePath ψ v w s v) (fun x hx hxm => ?_) (hg δ hδ)
    obtain ⟨p, hp, rfl⟩ := (move_isInner_map (hinj s hs) x).1 hx
    have hpv : p ≠ v := fun h => hxm (by rw [h])
    exact (move_isInner_map (hinj s₀ hs₀) _).2
      ⟨p, hp, by rw [movePath_of_ne _ _ _ _ hpv, movePath_of_ne _ _ _ _ hpv]⟩
  have h := hfam _ δ₁ (hB _ (dist_movePath_lt hψ hw hs)).1 h0 h1 hst
  rwa [Cfg.map_dom, Cfg.map_cod] at h

/-- During the move of one vertex the sweep for a tilt that is generic at one time of the
move is the same word at all nearby times. -/
private theorem move_eventually_sweepAt_eq {B : Cfg S} {δ₀ ε : ℝ}
    (hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < ε) →
      (B.map ψ).Robust δ₀ ∧ (B.map ψ).Generic δ₀)
    (hsep : ∀ u w, (B.IsVertex u ∨ B.IsIn u ∨ B.IsOut u) → (B.IsVertex w ∨ B.IsIn w ∨ B.IsOut w) →
      u ≠ w → 2 * ε ≤ dist u w)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ∀ p, dist (ψ p) p < ε) {v w : ℝ × ℝ} (hw : dist w v < ε)
    (hv : B.IsVertex v ∨ B.IsIn v ∨ B.IsOut v) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) {δ₁ : ℝ}
    (h0 : 0 < δ₁) (h1 : δ₁ < δ₀) (hg : (B.map (movePath ψ v w s₀)).Generic δ₁) :
    ∀ᶠ s in 𝓝[Set.Icc 0 1] s₀,
      sweepAt δ₁ (Edge.numAt δ₀ δ₁) (B.map (movePath ψ v w s)).edges
        (B.map (movePath ψ v w s)).boxes B.dom =
      sweepAt δ₁ (Edge.numAt δ₀ δ₁) (B.map (movePath ψ v w s₀)).edges
        (B.map (movePath ψ v w s₀)).boxes B.dom := by
  classical
  have hR := hB _ (dist_movePath_lt hψ hw hs₀)
  have hval : (B.map (movePath ψ v w s₀)).Valid δ₁ (Edge.numAt δ₀ δ₁) :=
    hR.1 δ₁ (Set.mem_uIcc_of_le h0.le h1.le)
  have hval₀ : (B.map (movePath ψ v w s₀)).Valid δ₀ (Edge.numAt δ₀ δ₀) :=
    hR.1 δ₀ Set.right_mem_uIcc
  have h8 := hval.eventually_map hg (move_eventually_numAt hval₀ hR.2 hval hg)
  obtain ⟨η, hη, h8⟩ := eventually_nearId_iff.1 h8
  have hclose : ∀ᶠ s in 𝓝[Set.Icc 0 1] s₀,
      dist (movePath ψ v w s v) (movePath ψ v w s₀ v) < η :=
    nhdsWithin_le_nhds
      ((continuous_movePath ψ v w).continuousAt.eventually_mem (Metric.ball_mem_nhds _ hη))
  filter_upwards [hclose] with s hs
  have hmap : (B.map (movePath ψ v w s₀)).map
      (Function.update id (movePath ψ v w s₀ v) (movePath ψ v w s v)) =
        B.map (movePath ψ v w s) := by
    rw [Cfg.map_map]
    refine Cfg.map_congr fun p hp => ?_
    by_cases hpv : p = v
    · subst hpv
      simp
    · have hne : movePath ψ v w s₀ p ≠ movePath ψ v w s₀ v := fun h =>
        hpv (move_eq_of_close (dist_movePath_lt hψ hw hs₀ p) (dist_movePath_lt hψ hw hs₀ v)
          (hsep p v hp hv) h)
      rw [Function.comp_apply, Function.update_of_ne hne, id, movePath_of_ne _ _ _ _ hpv,
        movePath_of_ne _ _ _ _ hpv]
  have h8s := (h8 (Function.update id (movePath ψ v w s₀ v) (movePath ψ v w s v))
    fun p => ?_).2.2
  · rwa [hmap, Cfg.map_dom] at h8s
  · by_cases hp : p = movePath ψ v w s₀ v
    · subst hp
      simpa using hs
    · simpa [Function.update_of_ne hp] using hη

open Classical in
/-- Moving one vertex of a configuration does not change the class of its sweep for vertical
lines, as long as the configuration stays robust and generic for one tilt `δ₀ > 0`: if every
configuration obtained from `B` by moving its points by less than `ε` is robust and generic
for `δ₀`, and the points of `B` are at least `2 * ε` apart, then the sweeps of `B.map ψ` and of
`B.map (Function.update ψ v w)` have the same class, for `ψ` moving every point by less than
`ε` and `w` at distance less than `ε` from `v`.  Here the invariance of the class of the sweep
of a robust configuration along a family of tilts with simple ties is a hypothesis (`hfam`). -/
theorem Cfg.eqv_sweepAt_update_of {B : Cfg S} {δ₀ ε : ℝ}
    (hfam : ∀ (C : Cfg S) (δ₁ : ℝ), C.Robust δ₀ → 0 ≤ δ₁ → δ₁ < δ₀ →
      (∀ δ ∈ Set.Ioc 0 δ₁, C.SimpleTies δ) →
      Eqv C.dom C.cod (sweepAt 0 (Edge.numAt δ₀ 0) C.edges C.boxes C.dom)
        (sweepAt δ₁ (Edge.numAt δ₀ δ₁) C.edges C.boxes C.dom))
    (hδ₀ : 0 < δ₀)
    (hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < ε) →
      (B.map ψ).Robust δ₀ ∧ (B.map ψ).Generic δ₀)
    (hsep : ∀ u w, (B.IsVertex u ∨ B.IsIn u ∨ B.IsOut u) → (B.IsVertex w ∨ B.IsIn w ∨ B.IsOut w) →
      u ≠ w → 2 * ε ≤ dist u w)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ∀ p, dist (ψ p) p < ε) (v w : ℝ × ℝ) (hw : dist w v < ε) :
    Eqv B.dom B.cod
      (sweepAt 0 (Edge.numAt δ₀ 0) (B.map ψ).edges (B.map ψ).boxes B.dom)
      (sweepAt 0 (Edge.numAt δ₀ 0) (B.map (Function.update ψ v w)).edges
        (B.map (Function.update ψ v w)).boxes B.dom) := by
  by_cases hv : B.IsVertex v ∨ B.IsIn v ∨ B.IsOut v
  · have key := eqv_of_locally (X := B.dom) (Y := B.cod)
      (w := fun s => sweepAt 0 (Edge.numAt δ₀ 0) (B.map (movePath ψ v w s)).edges
        (B.map (movePath ψ v w s)).boxes B.dom) zero_le_one (fun s₀ hs₀ => ?_)
    · simpa only [movePath_zero, movePath_one] using key
    · obtain ⟨δ₁, h0, h1, hg⟩ := move_exists_generic (B.map (movePath ψ v w s₀)) hδ₀
      filter_upwards [move_eventually_sweepAt_eq hB hsep hψ hw hv hs₀ h0 h1
        (hg δ₁ ⟨h0, le_rfl⟩), self_mem_nhdsWithin] with s hs hsI
      refine (move_eqv_tilt hfam hB hsep hψ hw hs₀ hs₀ h0.le h1 hg).trans ?_
      rw [← hs]
      exact (move_eqv_tilt hfam hB hsep hψ hw hs₀ hsI h0.le h1 hg).symm
  · have hmap : B.map (Function.update ψ v w) = B.map ψ :=
      Cfg.map_congr fun p hp => Function.update_of_ne (show p ≠ v from fun h => hv (h ▸ hp)) _ _
    rw [hmap]
    have h := (hfam _ 0 (hB ψ hψ).1 le_rfl hδ₀
      (fun δ hδ => absurd hδ.1 (not_lt.2 hδ.2))).isPath_left
    rw [Cfg.map_dom, Cfg.map_cod] at h
    exact Eqv.refl h

open Classical in
/-- Changing the position of one point of a configuration, all of whose small moves are robust
and generic for one tilt, does not change the class of the sweep for vertical lines. -/
theorem Cfg.eqv_sweepAt_update {B : Cfg S} {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (_hε : 0 < ε)
    (hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < ε) →
      (B.map ψ).Robust δ₀ ∧ (B.map ψ).Generic δ₀)
    (hsep : ∀ u w, (B.IsVertex u ∨ B.IsIn u ∨ B.IsOut u) → (B.IsVertex w ∨ B.IsIn w ∨ B.IsOut w) →
      u ≠ w → 2 * ε ≤ dist u w)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ∀ p, dist (ψ p) p < ε) (v w : ℝ × ℝ) (hw : dist w v < ε) :
    Eqv B.dom B.cod
      (sweepAt 0 (Edge.numAt δ₀ 0) (B.map ψ).edges (B.map ψ).boxes B.dom)
      (sweepAt 0 (Edge.numAt δ₀ 0) (B.map (Function.update ψ v w)).edges
        (B.map (Function.update ψ v w)).boxes B.dom) :=
  Cfg.eqv_sweepAt_update_of (fun _ _ h h0 h1 hs => h.eqv_sweepAt h0 h1 hs) hδ₀ hB hsep hψ v w hw

end Autonomous
