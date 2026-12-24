/-
Tilted sweep lines: how the sweep order and the winding numbers depend on the tilt.
-/
import Canon.Lemmas.Autonomous.Sweep.Cfg
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.LinearCombination

/-!
# The tilt of the sweep lines

The sweep lines of tilt `δ` are the lines `x + δ * y = c`.  This file collects the elementary
facts on the dependence on `δ`:

* the filter `nearId` of the maps of the plane uniformly close to the identity has the basis of
  the `ε`-close maps (`eventually_nearId_iff`), and evaluation at a point tends to that point
  (`tendsto_nearId_apply`);
* the sweep order of two points is the same for all tilts slightly larger than a given one
  (`eventually_gt_before_iff`), and for all slightly smaller ones when the two points are not on
  one sweep line (`eventually_lt_before_iff`); two points on one sweep line are passed in the
  opposite order for every smaller tilt (`before_of_lt_of_lev_eq`);
* a direction changes between forward and backward at most once as the tilt decreases, so the
  corrections of the winding numbers add up (`corr_add`);
* moving the points of a configuration (`Cfg.map`) is functorial and keeps the labels.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-! ### Maps close to the identity -/

/-- The maps of the plane that move every point by less than `ε`, for `ε > 0`, form a basis of
the filter `nearId`. -/
private theorem hasBasis_nearId :
    nearId.HasBasis (fun ε : ℝ => 0 < ε) fun ε => {φ : ℝ × ℝ → ℝ × ℝ | ∀ p, dist (φ p) p < ε} := by
  refine Filter.hasBasis_biInf_principal ?_ ⟨1, Set.mem_Ioi.2 one_pos⟩
  intro ε hε ε' hε'
  refine ⟨min ε ε', Set.mem_Ioi.2 (lt_min hε hε'), ?_, ?_⟩
  · exact fun φ hφ p => (hφ p).trans_le (min_le_left _ _)
  · exact fun φ hφ p => (hφ p).trans_le (min_le_right _ _)

/-- A property holds for all maps of the plane close enough to the identity if and only if it
holds for all maps that move every point by less than some `ε > 0`. -/
theorem eventually_nearId_iff {P : (ℝ × ℝ → ℝ × ℝ) → Prop} :
    (∀ᶠ φ in nearId, P φ) ↔ ∃ ε > 0, ∀ φ, (∀ p, dist (φ p) p < ε) → P φ :=
  hasBasis_nearId.eventually_iff

/-- As a map of the plane tends to the identity, its value at a point `p` tends to `p`. -/
theorem tendsto_nearId_apply (p : ℝ × ℝ) :
    Tendsto (fun φ : ℝ × ℝ → ℝ × ℝ => φ p) nearId (𝓝 p) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact eventually_nearId_iff.2 ⟨ε, hε, fun φ hφ => hφ p⟩

/-! ### The sweep order as a function of the tilt -/

/-- A vector `w - u` runs forward exactly when `u` is passed before `w`. -/
theorem fwd_sub_iff_before (δ : ℝ) (u w : ℝ × ℝ) : Fwd δ (w - u) ↔ Before δ u w := by
  simp only [Fwd, Before, lev_sub, Prod.snd_sub, sub_pos, sub_eq_zero]
  exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)

/-- The level of a fixed point is a continuous function of the tilt. -/
private theorem continuous_lev (p : ℝ × ℝ) : Continuous fun δ : ℝ => lev δ p := by
  unfold lev
  fun_prop

/-- The difference of the levels of two points on one sweep line of tilt `δ`, for another
tilt `δ'`. -/
private theorem lev_sub_lev_of_lev_eq {δ : ℝ} (δ' : ℝ) {u w : ℝ × ℝ} (h : lev δ u = lev δ w) :
    lev δ' w - lev δ' u = (δ' - δ) * (w.2 - u.2) := by
  simp only [lev] at h ⊢
  linear_combination -h

/-- If `u` lies on a lower sweep line than `w` for the tilt `δ`, then `u` is passed before `w`
for all tilts close to `δ`. -/
private theorem eventually_before_of_lev_lt {δ : ℝ} {u w : ℝ × ℝ} (h : lev δ u < lev δ w) :
    ∀ᶠ δ' in 𝓝 δ, Before δ' u w ∧ ¬ Before δ' w u := by
  have h' : ∀ᶠ δ' in 𝓝 δ, lev δ' u < lev δ' w :=
    (continuous_lev u).continuousAt.eventually_lt (continuous_lev w).continuousAt h
  filter_upwards [h'] with δ' hδ'
  exact ⟨Or.inl hδ', Before.asymm (Or.inl hδ')⟩

/-- If two points do not lie on one sweep line of tilt `δ`, they are passed in the same order
for all tilts close to `δ`. -/
private theorem eventually_before_iff_of_lev_ne (δ : ℝ) {u w : ℝ × ℝ} (h : lev δ u ≠ lev δ w) :
    ∀ᶠ δ' in 𝓝 δ, (Before δ' u w ↔ Before δ u w) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [eventually_before_of_lev_lt h] with δ' hδ'
    exact iff_of_true hδ'.1 (Or.inl h)
  · filter_upwards [eventually_before_of_lev_lt h] with δ' hδ'
    exact iff_of_false hδ'.2 (Before.asymm (Or.inl h))

/-- Two points are passed in the same order by the sweep lines of tilt `δ` and by those of
every slightly larger tilt. -/
theorem eventually_gt_before_iff (δ : ℝ) (u w : ℝ × ℝ) :
    ∀ᶠ δ' in 𝓝[>] δ, (Before δ' u w ↔ Before δ u w) := by
  by_cases h : lev δ u = lev δ w
  · filter_upwards [self_mem_nhdsWithin] with δ' (hδ : δ < δ')
    have key := lev_sub_lev_of_lev_eq δ' h
    have h1 : Before δ u w ↔ u.2 < w.2 := by
      simp only [Before, h, lt_irrefl, true_and, false_or]
    have h2 : Before δ' u w ↔ u.2 < w.2 := by
      constructor
      · rintro (h3 | ⟨-, h3⟩)
        · have h4 : 0 < (δ' - δ) * (w.2 - u.2) := by rw [← key]; linarith
          have h5 : 0 < w.2 - u.2 := (mul_pos_iff_of_pos_left (sub_pos.2 hδ)).1 h4
          linarith
        · exact h3
      · intro h3
        have h4 : 0 < (δ' - δ) * (w.2 - u.2) := mul_pos (sub_pos.2 hδ) (sub_pos.2 h3)
        exact Or.inl (by linarith)
    rw [h1, h2]
  · exact nhdsWithin_le_nhds (eventually_before_iff_of_lev_ne δ h)

/-- Two points that do not lie on one sweep line of tilt `δ` are passed in the same order by
the sweep lines of every slightly smaller tilt. -/
theorem eventually_lt_before_iff (δ : ℝ) {u w : ℝ × ℝ} (h : lev δ u ≠ lev δ w) :
    ∀ᶠ δ' in 𝓝[<] δ, (Before δ' u w ↔ Before δ u w) :=
  nhdsWithin_le_nhds (eventually_before_iff_of_lev_ne δ h)

/-- Of two points on one sweep line of tilt `δ`, the upper one is passed first by the sweep
lines of every smaller tilt. -/
theorem before_of_lt_of_lev_eq {δ δ' : ℝ} (h : δ' < δ) {u w : ℝ × ℝ} (hl : lev δ u = lev δ w)
    (hy : u.2 < w.2) : Before δ' w u := by
  have key := lev_sub_lev_of_lev_eq δ' hl
  have h1 : 0 < (δ - δ') * (w.2 - u.2) := mul_pos (sub_pos.2 h) (sub_pos.2 hy)
  exact Or.inl (by nlinarith)

/-- Two distinct points do not lie on one sweep line of any tilt slightly larger than a given
one. -/
theorem eventually_gt_lev_ne (δ : ℝ) {u w : ℝ × ℝ} (h : u ≠ w) :
    ∀ᶠ δ' in 𝓝[>] δ, lev δ' u ≠ lev δ' w := by
  by_cases hl : lev δ u = lev δ w
  · have hy : u.2 ≠ w.2 := by
      intro hy
      refine h (Prod.ext ?_ hy)
      simp only [lev, hy] at hl
      linarith
    filter_upwards [self_mem_nhdsWithin] with δ' (hδ : δ < δ')
    have key := lev_sub_lev_of_lev_eq δ' hl
    intro h'
    rw [h', sub_self] at key
    rcases mul_eq_zero.1 key.symm with h1 | h1
    · linarith
    · exact hy (by linarith)
  · exact nhdsWithin_le_nhds ((isOpen_ne_fun (continuous_lev u) (continuous_lev w)).mem_nhds hl)

/-! ### The corrections of the winding numbers -/

/-- As the tilt decreases, a direction changes between forward and backward at most once. -/
private theorem fwd_iff_or_fwd_iff {δ δ' δ'' : ℝ} (h : δ'' ≤ δ') (h' : δ' ≤ δ) (v : ℝ × ℝ) :
    (Fwd δ v ↔ Fwd δ' v) ∨ (Fwd δ' v ↔ Fwd δ'' v) := by
  rcases lt_trichotomy v.2 0 with hv | hv | hv
  · -- the status decreases with the tilt
    have key : ∀ {a b : ℝ}, a ≤ b → Fwd b v → Fwd a v := by
      intro a b hab hb
      refine Or.inl ?_
      have h1 : 0 ≤ lev b v := by
        rcases hb with hb | ⟨hb, -⟩
        · exact hb.le
        · exact hb.ge
      have h2 : lev a v - lev b v = (b - a) * (-v.2) := by simp only [lev]; ring
      have h3 : 0 ≤ (b - a) * (-v.2) := mul_nonneg (sub_nonneg.2 hab) (by linarith)
      rcases hb with hb | ⟨-, hb⟩
      · linarith
      · linarith
    by_cases hf : Fwd δ' v
    · exact Or.inr (iff_of_true hf (key h hf))
    · exact Or.inl (iff_of_false (fun hδ => hf (key h' hδ)) hf)
  · have key : ∀ a b : ℝ, Fwd a v ↔ Fwd b v := by
      intro a b
      simp [Fwd, lev, hv]
    exact Or.inl (key δ δ')
  · -- the status increases with the tilt
    have key : ∀ {a b : ℝ}, a ≤ b → Fwd a v → Fwd b v := by
      intro a b hab ha
      have h1 : 0 ≤ lev a v := by
        rcases ha with ha | ⟨ha, -⟩
        · exact ha.le
        · exact ha.ge
      have h2 : lev b v - lev a v = (b - a) * v.2 := by simp only [lev]; ring
      have h3 : 0 ≤ (b - a) * v.2 := mul_nonneg (sub_nonneg.2 hab) hv.le
      rcases (show 0 ≤ lev b v by linarith).lt_or_eq with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨h4.symm, hv⟩
    by_cases hf : Fwd δ' v
    · exact Or.inl (iff_of_true (key h' hf) hf)
    · exact Or.inr (iff_of_false hf fun hδ => hf (key h hδ))

/-- The corrections of the winding numbers add up when the tilt decreases in two steps. -/
theorem corr_add {δ δ' δ'' : ℝ} (h : δ'' ≤ δ') (h' : δ' ≤ δ) (v : ℝ × ℝ) :
    corr δ δ' v + corr δ' δ'' v = corr δ δ'' v := by
  have key := fwd_iff_or_fwd_iff h h' v
  by_cases a : (Fwd δ v ↔ Fwd δ' v) <;> by_cases b : (Fwd δ' v ↔ Fwd δ'' v)
  · have c : (Fwd δ v ↔ Fwd δ'' v) := a.trans b
    simp [corr, a, b]
  · have c : ¬ (Fwd δ v ↔ Fwd δ'' v) := fun c => b (a.symm.trans c)
    have h1 : δ'' < δ' := lt_of_le_of_ne h fun e => b (by rw [e])
    simp [corr, a, b, h1, h1.trans_le h']
  · have c : ¬ (Fwd δ v ↔ Fwd δ'' v) := fun c => a (c.trans b.symm)
    have h1 : δ' < δ := lt_of_le_of_ne h' fun e => a (by rw [e])
    simp [corr, b, c, h1, h.trans_lt h1]
  · exact absurd key (not_or.2 ⟨a, b⟩)

/-! ### Moving the points of a configuration -/

variable (C : Cfg S) (φ φ' : ℝ × ℝ → ℝ × ℝ)

/-- Moving the points of a configuration does not change the labels of its inputs. -/
theorem Cfg.map_dom : (C.map φ).dom = C.dom := by
  simp [Cfg.map, Cfg.dom, Function.comp_def]

/-- Moving the points of a configuration does not change the labels of its outputs. -/
theorem Cfg.map_cod : (C.map φ).cod = C.cod := by
  simp [Cfg.map, Cfg.cod, Function.comp_def]

/-- Moving the points of a configuration by the identity map gives the configuration back. -/
theorem Cfg.map_id : C.map id = C := by
  have he : (Edge.map id : Edge S.Obj → Edge S.Obj) = id := funext fun _ => rfl
  cases C
  simp [Cfg.map, he]

/-- Moving the points of a configuration by two maps in turn moves them by the composite. -/
theorem Cfg.map_map : (C.map φ).map φ' = C.map (φ' ∘ φ) := by
  simp [Cfg.map, Edge.map, Edge.src, Edge.tgt, Edge.obj, Edge.num, Function.comp_def]

/-- Two maps of the plane that agree at the vertices and at the input and output points of a
configuration move it to the same configuration. -/
theorem Cfg.map_congr {C : Cfg S} {φ φ' : ℝ × ℝ → ℝ × ℝ}
    (h : ∀ p, C.IsVertex p ∨ C.IsIn p ∨ C.IsOut p → φ p = φ' p) : C.map φ = C.map φ' := by
  have he : C.edges.map (Edge.map φ) = C.edges.map (Edge.map φ') := by
    refine List.map_congr_left fun e he => ?_
    have h1 : φ e.src = φ' e.src := h _ (Or.inl (Or.inl ⟨e, he, Or.inl rfl⟩))
    have h2 : φ e.tgt = φ' e.tgt := h _ (Or.inl (Or.inl ⟨e, he, Or.inr rfl⟩))
    simp only [Edge.map, h1, h2]
  have hb : C.boxes.map (Prod.map φ id) = C.boxes.map (Prod.map φ' id) := by
    refine List.map_congr_left fun b hb => ?_
    have h1 : φ b.1 = φ' b.1 := h _ (Or.inl (Or.inr (List.mem_map_of_mem hb)))
    simp only [Prod.map, h1]
  have hi : C.ins.map (Prod.map φ id) = C.ins.map (Prod.map φ' id) := by
    refine List.map_congr_left fun x hx => ?_
    have h1 : φ x.1 = φ' x.1 := h _ (Or.inr (Or.inl (List.mem_map_of_mem hx)))
    simp only [Prod.map, h1]
  have ho : C.outs.map (Prod.map φ id) = C.outs.map (Prod.map φ' id) := by
    refine List.map_congr_left fun x hx => ?_
    have h1 : φ x.1 = φ' x.1 := h _ (Or.inr (Or.inr (List.mem_map_of_mem hx)))
    simp only [Prod.map, h1]
  simp only [Cfg.map, he, hb, hi, ho]

end Autonomous
