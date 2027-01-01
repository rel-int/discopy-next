/-
The winding numbers along a motion of diagrams.
-/
import Canon.Lemmas.Autonomous.Sweep.Move
import Canon.Lemmas.Autonomous.Sweep.Rigid
import Canon.Lemmas.Autonomous.Sweep.Bridge
import Canon.Lemmas.Autonomous.Sweep.Unique

/-!
# The winding numbers along a motion

The winding numbers of a diagram are determined by its other data (`Cfg.Valid.setNum_eq`), and
they persist when the points are moved slightly, up to the correction of an edge that passes
through the vertical.  So when only the points of a family of diagrams are known to move
continuously, the winding numbers follow the rule of turns, and the family is a motion
(`Diagram.PointsMove.isMotion`).
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-- A direction `w` close to a direction `v` which the sweep lines of the tilts `δ` and `0` pass
in the same way: the correction of the winding number at the tilt `0` is the change at a turn
from `v` to `w`. -/
private theorem eventually_turn_corr {δ : ℝ} (hδ : 0 < δ) {v : ℝ × ℝ} (hv : v ≠ 0)
    (hf : Fwd δ v ↔ Fwd 0 v) (n : ℤ) :
    ∀ᶠ w in 𝓝 v, Turn v n w (n + corr δ 0 w) := by
  have hc1 : Continuous fun w : ℝ × ℝ => w.1 := continuous_fst
  have hc2 : Continuous fun w : ℝ × ℝ => w.2 := continuous_snd
  have hcl : Continuous fun w : ℝ × ℝ => lev δ w := by unfold lev; fun_prop
  have same : ∀ w : ℝ × ℝ, (Fwd δ w ↔ Fwd 0 w) → Turn v n w (n + corr δ 0 w) := fun w h =>
    Or.inl (by simp [corr, h])
  have up : ∀ w : ℝ × ℝ, 0 < cross v w → ¬ (Fwd δ w ↔ Fwd 0 w) →
      Turn v n w (n + corr δ 0 w) := fun w h h' =>
    Or.inr (Or.inl ⟨by simp [corr, h', hδ], h⟩)
  rcases lt_trichotomy v.1 0 with h1 | h1 | h1
  · have h2 : lev δ v < 0 := by
      have h0 : ¬ Fwd 0 v := by simp [Fwd, lev, h1.not_gt, h1.ne]
      have hd : ¬ Fwd δ v := fun h => h0 (hf.1 h)
      simp only [Fwd, not_or, not_and, not_lt] at hd
      refine hd.1.lt_of_ne fun he => ?_
      have := hd.2 he
      simp only [lev] at he
      nlinarith
    filter_upwards [hc1.continuousAt.eventually_lt continuousAt_const h1,
      hcl.continuousAt.eventually_lt continuousAt_const h2] with w hw hw'
    refine same w (iff_of_false ?_ ?_)
    · simp [Fwd, hw'.not_gt, hw'.ne]
    · simp [Fwd, lev, hw.not_gt, hw.ne]
  · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
    rcases h2.lt_or_gt with h2 | h2
    · have hl : lev δ v < 0 := by simp only [lev, h1]; nlinarith
      filter_upwards [hc2.continuousAt.eventually_lt continuousAt_const h2,
        hcl.continuousAt.eventually_lt continuousAt_const hl] with w hw hw'
      by_cases h : Fwd δ w ↔ Fwd 0 w
      · exact same w h
      refine up w ?_ h
      have hd : ¬ Fwd δ w := by simp [Fwd, hw'.not_gt, hw'.ne]
      have h0 : Fwd 0 w := not_not.1 fun h0 => h (iff_of_false hd h0)
      simp only [Fwd, lev, zero_mul, add_zero] at h0
      have hx : 0 < w.1 := h0.elim id fun h => absurd h.2 hw.not_gt
      simp only [cross, h1]
      nlinarith
    · have hl : 0 < lev δ v := by simp only [lev, h1]; nlinarith
      filter_upwards [continuousAt_const.eventually_lt hc2.continuousAt h2,
        continuousAt_const.eventually_lt hcl.continuousAt hl] with w hw hw'
      by_cases h : Fwd δ w ↔ Fwd 0 w
      · exact same w h
      refine up w ?_ h
      have hd : Fwd δ w := Or.inl hw'
      have h0 : ¬ Fwd 0 w := fun h0 => h (iff_of_true hd h0)
      simp only [Fwd, lev, zero_mul, add_zero, not_or, not_and] at h0
      have hx : w.1 < 0 := lt_of_le_of_ne (not_lt.1 h0.1) fun he => h0.2 he hw
      simp only [cross, h1]
      nlinarith
  · have h2 : 0 < lev δ v := by
      have hd : Fwd δ v := hf.2 (Or.inl (by simpa [lev] using h1))
      rcases hd with h | ⟨he, h⟩
      · exact h
      · simp only [lev] at he
        nlinarith
    filter_upwards [continuousAt_const.eventually_lt hc1.continuousAt h1,
      continuousAt_const.eventually_lt hcl.continuousAt h2] with w hw hw'
    exact same w (iff_of_true (Or.inl hw') (Or.inl (by simpa [lev] using hw)))

namespace Diagram

/-- When the points of a family of diagrams move continuously, near every time the winding
number of each edge changes only as at a turn from its direction at that time. -/
theorem PointsMove.eventually_turn {γ : ℝ → Diagram S} (hγ : PointsMove γ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀,
      List.Forall₂ (fun e₀ e => Turn (e₀.tgt - e₀.src) e₀.num (e.tgt - e.src) e.num)
        (γ t₀).edges (γ t).edges := by
  obtain ⟨δ₀, hδ₀, hval, hgen⟩ := (γ t₀).exists_tilt
  have hv0 := (hval 0 ⟨le_rfl, hδ₀.le⟩).1
  obtain ⟨hvδ, -, hfw⟩ := hval δ₀ ⟨hδ₀.le, le_rfl⟩
  have hG := hgen δ₀ ⟨hδ₀, le_rfl⟩
  have hbox : ∀ b ∈ (γ t₀).cfg.boxes, ∀ e ∈ (γ t₀).cfg.edges, e.EndsAt b.1 →
      0 < lev 0 (e.tgt - e.src) * lev δ₀ (e.tgt - e.src) := by
    intro b hb e he heb
    have h1 := hv0.box_side b hb e he heb
    have h2 := hvδ.box_side b hb e he heb
    have h3 := hfw e he
    simp only [Fwd] at h3
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · exact absurd (h3.1 (Or.inl h2)) (by rintro (h | ⟨h, -⟩) <;> linarith)
    · exact absurd (h3.2 (Or.inl h1)) (by rintro (h | ⟨h, -⟩) <;> linarith)
    · exact mul_pos h1 h2
  obtain ⟨φ, hφ, hshape⟩ := hγ.exists_map ht₀
  have hrob := hvδ.eventually_map_robust hG hv0.ins_before hv0.outs_after hbox
  have hturn : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ∀ e ∈ (γ t₀).edges,
      Turn (e.tgt - e.src) e.num (φ t e.tgt - φ t e.src)
        (e.num + corr δ₀ 0 (φ t e.tgt - φ t e.src)) := by
    refine (List.finite_toSet (γ t₀).edges).eventually_all.2 fun e he => ?_
    have hd : Tendsto (fun t => φ t e.tgt - φ t e.src) (𝓝[Set.Icc 0 1] t₀)
        (𝓝 (e.tgt - e.src)) :=
      ((tendsto_nearId_apply _).comp hφ).sub ((tendsto_nearId_apply _).comp hφ)
    exact hd.eventually (eventually_turn_corr hδ₀
      (sub_ne_zero.2 ((γ t₀).edge_ne e he).symm) (hfw e he) e.num)
  filter_upwards [hφ.eventually hrob, hshape, hturn] with t hr hs ht
  have huniq := (hr.1 0 Set.left_mem_uIcc).setNum_eq (γ t).cfg_valid hs
  have hid : (γ t).cfg.edges.map (Edge.setNum Edge.num) = (γ t).edges := by
    have h1 : (Edge.setNum Edge.num : Edge S.Obj → Edge S.Obj) = id := funext fun e => rfl
    rw [h1, List.map_id]
    rfl
  rw [hid] at huniq
  rw [← huniq]
  show List.Forall₂ _ (γ t₀).edges
    (((γ t₀).edges.map (Edge.map (φ t))).map (Edge.setNum (Edge.numAt δ₀ 0)))
  rw [List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
  exact ht

/-- A family of diagrams whose points move continuously is a motion. -/
theorem PointsMove.isMotion {γ : ℝ → Diagram S} (hγ : PointsMove γ) : IsMotion γ :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, hγ.2.2.2.2.1, hγ.2.2.2.2.2.1, hγ.2.2.2.2.2.2.1,
    hγ.2.2.2.2.2.2.2, fun _ ht => hγ.eventually_turn ht⟩

end Diagram

end Autonomous
