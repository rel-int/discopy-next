/-
Changing the tilt of the sweep lines of a valid configuration: the winding numbers for another
tilt.
-/
import Canon.Lemmas.Autonomous.Sweep.Cfg
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Winding numbers for another tilt

The winding number of an edge of a configuration is counted with respect to the sweep lines.
When the tilt of the sweep lines changes from `δ₀` to `δ`, the number of an edge changes by
`corr δ₀ δ` of its direction: it changes by one exactly when the direction of the edge is passed
by the sweep direction.

* `Cfg.Valid.retilt`: a configuration that is valid for the tilt `δ₀` is valid for the tilt
  `δ` with the corrected winding numbers, as soon as for the tilt `δ` the inputs are still passed
  first and the outputs last and no edge at a box has changed its side.
* `Cfg.Valid.robust`: if these conditions hold for the tilt `0`, then they hold for all tilts
  between `0` and `δ₀`, so the configuration is robust.

The only laws that depend on the tilt are those on the directions of the edges, on the turns at
the joints, on the sides and the labels of the edges at the boxes, and on the position of the
inputs and outputs.  At a joint where exactly one of the two edges changes its status, the sign
of the cross product of the two directions is forced (`retilt_cross_sign`), and this is what the
law on turns needs.
-/

namespace Autonomous

universe u

variable {S : Signature.{u}}

/-! ### Vectors and their status -/

/-- The level of the opposite vector is the opposite level. -/
private theorem retilt_lev_neg (δ : ℝ) (v : ℝ × ℝ) : lev δ (-v) = -lev δ v := by
  simp only [lev, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The cross product changes sign with its first argument. -/
private theorem retilt_cross_neg_left (u v : ℝ × ℝ) : cross (-u) v = -cross u v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The cross product changes sign with its second argument. -/
private theorem retilt_cross_neg_right (u v : ℝ × ℝ) : cross u (-v) = -cross u v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The cross product is antisymmetric. -/
private theorem retilt_cross_swap (u v : ℝ × ℝ) : cross v u = -cross u v := by
  simp only [cross]
  ring

/-- The cross product of a vector with itself vanishes. -/
private theorem retilt_cross_self (u : ℝ × ℝ) : cross u u = 0 := by
  simp only [cross]
  ring

/-- The cross product with the zero vector vanishes. -/
private theorem retilt_cross_zero_right (u : ℝ × ℝ) : cross u 0 = 0 := by
  simp [cross]

/-- If `s * a` and `a * b` are positive, then so is `s * b`: the numbers `a` and `b` have the
same sign. -/
private theorem retilt_pos_mul {s a b : ℝ} (h1 : 0 < s * a) (h2 : 0 < a * b) : 0 < s * b := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h1
  have h3 : 0 < (s * b) * (a * a) := by
    have e : (s * b) * (a * a) = (s * a) * (a * b) := by ring
    rw [e]
    exact mul_pos h1 h2
  exact (pos_iff_pos_of_mul_pos h3).2 (mul_self_pos.2 ha)

/-- Of two distinct members of a list that is pairwise related, one is related to the other. -/
private theorem retilt_pairwise_or {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => simp at ha
  | cons hx _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl (hx _ hb')
    · exact Or.inr (hx _ ha')
    · exact ih ha' hb'

/-- If exactly one of two statements changes its truth value, then the two new values agree
exactly when the two old values differ. -/
private theorem retilt_iff_flip {A A' B B' : Prop} (hA : ¬ (A ↔ A')) (hB : B ↔ B') :
    (A' ↔ B') ↔ ¬ (A ↔ B) := by
  by_cases a : A <;> by_cases a' : A' <;> by_cases b : B <;> by_cases b' : B' <;> simp_all

/-- A vector that runs forward is not zero. -/
private theorem retilt_ne_zero_of_fwd {δ : ℝ} {v : ℝ × ℝ} (h : Fwd δ v) : v ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨-, h⟩
  · simp [lev] at h
  · simp at h

/-- A nonzero vector runs backward exactly when it does not run forward. -/
private theorem retilt_fwd_neg_iff {δ : ℝ} {v : ℝ × ℝ} (hv : v ≠ 0) :
    Fwd δ (-v) ↔ ¬ Fwd δ v := by
  unfold Fwd
  rw [retilt_lev_neg, Prod.snd_neg]
  constructor
  · rintro (h | ⟨h, h'⟩) (g | ⟨g, g'⟩) <;> linarith
  · intro h
    rw [not_or, not_and] at h
    obtain ⟨h1, h2⟩ := h
    rcases lt_or_eq_of_le (not_lt.1 h1) with h3 | h3
    · exact Or.inl (by linarith)
    · refine Or.inr ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le (not_lt.1 (h2 h3)) with h5 | h5
      · linarith
      · exfalso
        apply hv
        have h6 : v.1 = 0 := by
          simp only [lev, h5, mul_zero, add_zero] at h3
          exact h3
        exact Prod.ext h6 h5

/-- A direction that agrees with a winding number is not zero. -/
private theorem retilt_ne_zero_of_runsAt {δ : ℝ} {v : ℝ × ℝ} {n : ℤ} (h : RunsAt δ v n) :
    v ≠ 0 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact retilt_ne_zero_of_fwd h
  · intro hv
    exact retilt_ne_zero_of_fwd h (by simp [hv])

/-- The winding number of a direction is even exactly when the direction runs forward. -/
private theorem retilt_even_iff_fwd {δ : ℝ} {v : ℝ × ℝ} {n : ℤ} (h : RunsAt δ v n) :
    Even n ↔ Fwd δ v := by
  have hv := retilt_ne_zero_of_runsAt h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · have h3 := (retilt_fwd_neg_iff hv).1 h2
    exact ⟨fun h4 => absurd h4 (Int.not_even_iff_odd.2 h1), fun h4 => absurd h4 h3⟩

/-- A nonzero direction agrees with every number that is even exactly when the direction runs
forward. -/
private theorem retilt_runsAt_of_iff {δ : ℝ} {v : ℝ × ℝ} (hv : v ≠ 0) {n : ℤ}
    (h : Even n ↔ Fwd δ v) : RunsAt δ v n := by
  by_cases hn : Even n
  · exact Or.inl ⟨hn, h.1 hn⟩
  · exact Or.inr ⟨Int.not_even_iff_odd.1 hn, (retilt_fwd_neg_iff hv).2 fun hf => hn (h.2 hf)⟩

/-! ### The correction of the winding numbers -/

/-- The winding number of a direction that keeps its status is not corrected. -/
private theorem retilt_corr_of_iff {δ₀ δ : ℝ} {v : ℝ × ℝ} (h : Fwd δ₀ v ↔ Fwd δ v) :
    corr δ₀ δ v = 0 := by
  unfold corr
  rw [if_pos h]

/-- The winding number of a direction that changes its status goes up by one when the tilt
decreases. -/
private theorem retilt_corr_of_lt {δ₀ δ : ℝ} {v : ℝ × ℝ} (h : ¬ (Fwd δ₀ v ↔ Fwd δ v))
    (hlt : δ < δ₀) : corr δ₀ δ v = 1 := by
  unfold corr
  rw [if_neg h, if_pos hlt]

/-- The winding number of a direction that changes its status goes down by one when the tilt
increases. -/
private theorem retilt_corr_of_gt {δ₀ δ : ℝ} {v : ℝ × ℝ} (h : ¬ (Fwd δ₀ v ↔ Fwd δ v))
    (hlt : δ₀ < δ) : corr δ₀ δ v = -1 := by
  unfold corr
  rw [if_neg h, if_neg (not_lt.2 hlt.le)]

/-- The correction is even exactly when the direction keeps its status. -/
private theorem retilt_even_corr {δ₀ δ : ℝ} {v : ℝ × ℝ} :
    Even (corr δ₀ δ v) ↔ (Fwd δ₀ v ↔ Fwd δ v) := by
  by_cases h : (Fwd δ₀ v ↔ Fwd δ v)
  · rw [retilt_corr_of_iff h]
    exact ⟨fun _ => h, fun _ => Even.zero⟩
  · rcases lt_trichotomy δ δ₀ with hlt | heq | hgt
    · rw [retilt_corr_of_lt h hlt]
      exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 h⟩
    · subst heq
      exact absurd Iff.rfl h
    · rw [retilt_corr_of_gt h hgt]
      exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 h⟩

/-- A direction whose levels for the two tilts have the same sign keeps its status. -/
private theorem retilt_corr_of_mul_pos {δ₀ δ : ℝ} {v : ℝ × ℝ}
    (h : 0 < lev δ v * lev δ₀ v) : corr δ₀ δ v = 0 := by
  apply retilt_corr_of_iff
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => Or.inl h1, fun _ => Or.inl h2⟩
  · constructor
    · rintro (g | ⟨g, -⟩) <;> linarith
    · rintro (g | ⟨g, -⟩) <;> linarith

/-- The law on the directions of the edges for the new tilt: a direction agrees with its
corrected winding number. -/
private theorem retilt_runsAt {δ₀ δ : ℝ} {v : ℝ × ℝ} {n : ℤ} (h : RunsAt δ₀ v n) :
    RunsAt δ v (n + corr δ₀ δ v) := by
  have hv := retilt_ne_zero_of_runsAt h
  have hp := retilt_even_iff_fwd h
  apply retilt_runsAt_of_iff hv
  rw [Int.even_add, retilt_even_corr, hp]
  by_cases a : Fwd δ₀ v <;> by_cases b : Fwd δ v <;> simp [a, b]

/-! ### Turns -/

/-- Let `δ' < δ`.  If `u` runs forward for the tilt `δ` but not for the tilt `δ'`, and `v` runs
forward for both tilts, then `v` lies to the right of `u`. -/
private theorem retilt_cross_neg {δ' δ : ℝ} (hlt : δ' < δ) {u v : ℝ × ℝ} (hu : Fwd δ u)
    (hu' : ¬ Fwd δ' u) (hv : Fwd δ v) (hv' : Fwd δ' v) : cross u v < 0 := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [Fwd, lev, cross, not_or, not_and, not_lt] at *
  obtain ⟨hu1, hu2⟩ := hu'
  have hb : 0 < b := by
    rcases hu with h | ⟨-, h'⟩
    · by_contra hb
      have h1 : (δ - δ') * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hb)
      nlinarith
    · exact h'
  have hlev' : a + δ' * b < 0 := by
    rcases lt_or_eq_of_le hu1 with h | h
    · exact h
    · exact absurd (hu2 h) (not_le.2 hb)
  have hlev : 0 ≤ a + δ * b := by
    rcases hu with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  rcases le_or_gt 0 d with hd | hd
  · have e : a * d - b * c = (a + δ' * b) * d - b * (c + δ' * d) := by ring
    rw [e]
    rcases hv' with h | ⟨h, h'⟩
    · have h1 : (a + δ' * b) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlev'.le hd
      have h2 : 0 < b * (c + δ' * d) := mul_pos hb h
      linarith
    · have h1 : (a + δ' * b) * d < 0 := mul_neg_of_neg_of_pos hlev' h'
      rw [h, mul_zero]
      linarith
  · have e : a * d - b * c = (a + δ * b) * d - b * (c + δ * d) := by ring
    rw [e]
    have hlv : 0 < c + δ * d := by
      rcases hv with h | ⟨-, h'⟩
      · exact h
      · exact absurd h' (not_lt.2 hd.le)
    have h1 : (a + δ * b) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlev hd.le
    have h2 : 0 < b * (c + δ * d) := mul_pos hb hlv
    linarith

/-- Let `δ' < δ`, and let `u`, `v` be nonzero vectors such that `u` changes its status between
the tilts `δ'` and `δ` and `v` does not.  If `u` and `v` have the same status for the tilt `δ`,
then `v` lies to the right of `u`; otherwise it lies to the left of `u`. -/
private theorem retilt_cross_sign {δ' δ : ℝ} (hlt : δ' < δ) {u v : ℝ × ℝ} (hu0 : u ≠ 0)
    (hv0 : v ≠ 0) (hu : ¬ (Fwd δ' u ↔ Fwd δ u)) (hv : Fwd δ' v ↔ Fwd δ v) :
    ((Fwd δ u ↔ Fwd δ v) → cross u v < 0) ∧ (¬ (Fwd δ u ↔ Fwd δ v) → 0 < cross u v) := by
  have hnu : (-u) ≠ 0 := neg_ne_zero.2 hu0
  by_cases h1 : Fwd δ u <;> by_cases h2 : Fwd δ v
  · have h1' : ¬ Fwd δ' u := fun h => hu ⟨fun _ => h1, fun _ => h⟩
    have key := retilt_cross_neg hlt h1 h1' h2 (hv.2 h2)
    exact ⟨fun _ => key, fun h => absurd ⟨fun _ => h2, fun _ => h1⟩ h⟩
  · have h1' : ¬ Fwd δ' u := fun h => hu ⟨fun _ => h1, fun _ => h⟩
    have h2' : ¬ Fwd δ' v := fun h => h2 (hv.1 h)
    have key := retilt_cross_neg hlt h1 h1' ((retilt_fwd_neg_iff hv0).2 h2)
      ((retilt_fwd_neg_iff hv0).2 h2')
    rw [retilt_cross_neg_right] at key
    exact ⟨fun h => absurd (h.1 h1) h2, fun _ => by linarith⟩
  · have h1' : Fwd δ' u := by
      by_contra h
      exact hu ⟨fun h' => absurd h' h, fun h' => absurd h' h1⟩
    have key := retilt_cross_neg hlt ((retilt_fwd_neg_iff hu0).2 h1)
      (fun h => (retilt_fwd_neg_iff hu0).1 h h1') h2 (hv.2 h2)
    rw [retilt_cross_neg_left] at key
    exact ⟨fun h => absurd (h.2 h2) h1, fun _ => by linarith⟩
  · have h1' : Fwd δ' u := by
      by_contra h
      exact hu ⟨fun h' => absurd h' h, fun h' => absurd h' h1⟩
    have h2' : ¬ Fwd δ' v := fun h => h2 (hv.1 h)
    have key := retilt_cross_neg hlt ((retilt_fwd_neg_iff hu0).2 h1)
      (fun h => (retilt_fwd_neg_iff hu0).1 h h1') ((retilt_fwd_neg_iff hv0).2 h2)
      ((retilt_fwd_neg_iff hv0).2 h2')
    rw [retilt_cross_neg_left, retilt_cross_neg_right, neg_neg] at key
    exact ⟨fun _ => key, fun h => absurd ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩ h⟩

/-- The law on turns for the new tilt: two consecutive pieces of a wire whose winding numbers
obey the law for the tilt `δ₀` obey it for the tilt `δ` with the corrected numbers. -/
private theorem retilt_turn {δ₀ δ : ℝ} {u v : ℝ × ℝ} {n m : ℤ} (hu : RunsAt δ₀ u n)
    (hv : RunsAt δ₀ v m) (ht : Turn u n v m) :
    Turn u (n + corr δ₀ δ u) v (m + corr δ₀ δ v) := by
  have hu0 := retilt_ne_zero_of_runsAt hu
  have hv0 := retilt_ne_zero_of_runsAt hv
  have hpu := retilt_even_iff_fwd hu
  have hpv := retilt_even_iff_fwd hv
  have hsame : m = n → (Fwd δ₀ u ↔ Fwd δ₀ v) := fun h => by rw [← hpu, ← hpv, h]
  have hup : m = n + 1 → ¬ (Fwd δ₀ u ↔ Fwd δ₀ v) := fun h => by
    rw [← hpu, ← hpv, h, Int.even_add_one]
    exact iff_not_self
  have hdown : m = n - 1 → ¬ (Fwd δ₀ u ↔ Fwd δ₀ v) := fun h => by
    rw [← hpu, ← hpv, h, Int.even_sub_one]
    exact iff_not_self
  by_cases hfu : (Fwd δ₀ u ↔ Fwd δ u) <;> by_cases hfv : (Fwd δ₀ v ↔ Fwd δ v)
  · rw [retilt_corr_of_iff hfu, retilt_corr_of_iff hfv, add_zero, add_zero]
    exact ht
  · -- only `v` changes its status
    rcases lt_trichotomy δ δ₀ with hlt | heq | hgt
    · rw [retilt_corr_of_iff hfu, retilt_corr_of_lt hfv hlt, add_zero]
      obtain ⟨k1, k2⟩ := retilt_cross_sign hlt hv0 hu0 (fun h => hfv h.symm) hfu.symm
      rw [retilt_cross_swap u v] at k1 k2
      rcases ht with h | ⟨h, hc⟩ | ⟨h, hc⟩
      · have h3 := k1 (hsame h).symm
        exact Or.inr (Or.inl ⟨by omega, by linarith⟩)
      · have h3 := k2 fun h' => hup h h'.symm
        linarith
      · exact Or.inl (by omega)
    · subst heq
      exact absurd Iff.rfl hfv
    · rw [retilt_corr_of_iff hfu, retilt_corr_of_gt hfv hgt, add_zero]
      obtain ⟨k1, k2⟩ := retilt_cross_sign hgt hv0 hu0 hfv hfu
      rw [retilt_cross_swap u v] at k1 k2
      rcases ht with h | ⟨h, hc⟩ | ⟨h, hc⟩
      · have h3 := k2 fun h' => (retilt_iff_flip hfv hfu).1 h' (hsame h).symm
        exact Or.inr (Or.inr ⟨by omega, by linarith⟩)
      · exact Or.inl (by omega)
      · have h3 := k1 ((retilt_iff_flip hfv hfu).2 fun h' => hdown h h'.symm)
        linarith
  · -- only `u` changes its status
    rcases lt_trichotomy δ δ₀ with hlt | heq | hgt
    · rw [retilt_corr_of_lt hfu hlt, retilt_corr_of_iff hfv, add_zero]
      obtain ⟨k1, k2⟩ := retilt_cross_sign hlt hu0 hv0 (fun h => hfu h.symm) hfv.symm
      rcases ht with h | ⟨h, hc⟩ | ⟨h, hc⟩
      · exact Or.inr (Or.inr ⟨by omega, k1 (hsame h)⟩)
      · exact Or.inl (by omega)
      · have h3 := k2 (hdown h)
        linarith
    · subst heq
      exact absurd Iff.rfl hfu
    · rw [retilt_corr_of_gt hfu hgt, retilt_corr_of_iff hfv, add_zero]
      obtain ⟨k1, k2⟩ := retilt_cross_sign hgt hu0 hv0 hfu hfv
      rcases ht with h | ⟨h, hc⟩ | ⟨h, hc⟩
      · have h3 := k2 fun h' => (retilt_iff_flip hfu hfv).1 h' (hsame h)
        exact Or.inr (Or.inl ⟨by omega, h3⟩)
      · have h3 := k1 ((retilt_iff_flip hfu hfv).2 (hup h))
        linarith
      · exact Or.inl (by omega)
  · -- both change their status
    rcases lt_trichotomy δ δ₀ with hlt | heq | hgt
    · rw [retilt_corr_of_lt hfu hlt, retilt_corr_of_lt hfv hlt]
      rcases ht with h | ⟨h, hc⟩ | ⟨h, hc⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, hc⟩)
      · exact Or.inr (Or.inr ⟨by omega, hc⟩)
    · subst heq
      exact absurd Iff.rfl hfu
    · rw [retilt_corr_of_gt hfu hgt, retilt_corr_of_gt hfv hgt]
      rcases ht with h | ⟨h, hc⟩ | ⟨h, hc⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, hc⟩)
      · exact Or.inr (Or.inr ⟨by omega, hc⟩)

/-! ### Fans -/

/-- The edges at a point on one side of it carry the same labels for the new tilt, provided that
no edge at the point changes its side and that the winding numbers of these edges are the
same. -/
private theorem retilt_isFanAt {α : Type u} {δ₀ δ : ℝ} {ν ν' : Edge α → ℤ}
    {edges : List (Edge α)} {p : ℝ × ℝ} {s : ℝ} {ws : List (α × ℤ)}
    (hsame : ∀ e ∈ edges, e.EndsAt p →
      0 < lev δ (e.tgt - e.src) * lev δ₀ (e.tgt - e.src) ∧ ν' e = ν e)
    (h : IsFanAt δ₀ ν edges p s ws) : IsFanAt δ ν' edges p s ws := by
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := h
  have hend : ∀ e : Edge α, ∀ q, e.Joins p q → e.EndsAt p := by
    rintro e q (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  have hsign : ∀ e ∈ edges, ∀ q, e.Joins p q → 0 < lev δ (q - p) * lev δ₀ (q - p) := by
    intro e he q hq
    have h0 := (hsame e he (hend e q hq)).1
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at h0
    · rw [h1, h2, ← neg_sub q p, retilt_lev_neg, retilt_lev_neg, neg_mul_neg] at h0
      exact h0
  refine ⟨l, hl1, hl2, fun x hx => ?_, fun e he q hq hpos => ?_⟩
  · obtain ⟨hpos, e, he, hj, hlab⟩ := hl3 x hx
    refine ⟨?_, e, he, hj, ?_⟩
    · have h1 := hsign e he x.1 hj
      rw [mul_comm] at h1
      exact retilt_pos_mul hpos h1
    · rw [(hsame e he (hend e x.1 hj)).2]
      exact hlab
  · have h1 := hl4 e he q hq (retilt_pos_mul hpos (hsign e he q hq))
    rwa [(hsame e he (hend e q hq)).2]

/-! ### The configuration for another tilt -/

/-- A configuration that is valid for the tilt `δ₀` with the winding numbers `ν` is valid for
the tilt `δ` with the winding numbers corrected by `corr δ₀ δ`, provided that for the tilt `δ`
the inputs are passed before all other vertices, the outputs after all other vertices, and the
direction of no edge at a box has changed the sign of its level. -/
theorem Cfg.Valid.retilt {C : Cfg S} {δ₀ δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ₀ ν)
    (hin : ∀ x ∈ C.ins, ∀ q, C.IsVertex q → ¬ C.IsIn q → lev δ x.1 < lev δ q)
    (hout : ∀ x ∈ C.outs, ∀ q, C.IsVertex q → ¬ C.IsOut q → lev δ q < lev δ x.1)
    (hbox : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, e.EndsAt b.1 →
      0 < lev δ (e.tgt - e.src) * lev δ₀ (e.tgt - e.src)) :
    C.Valid δ (fun e => ν e + corr δ₀ δ (e.tgt - e.src)) := by
  have hne : ∀ e ∈ C.edges, e.src ≠ e.tgt := fun e he hst =>
    retilt_ne_zero_of_runsAt (h.runs e he) (by rw [hst, sub_self])
  have hother : ∀ e ∈ C.edges, ∀ p q, e.Joins p q → C.IsVertex q ∧ p ≠ q := by
    rintro e he p q (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl ⟨e, he, Or.inr h2⟩, by rw [← h1, ← h2]; exact hne e he⟩
    · exact ⟨Or.inl ⟨e, he, Or.inl h1⟩, by rw [← h1, ← h2]; exact (hne e he).symm⟩
  -- an edge at an input point keeps its status
  have hcin : ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsIn p → corr δ₀ δ (e.tgt - e.src) = 0 := by
    intro e he p hp hpin
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpin
    have key : ∀ q, e.Joins x.1 q → lev δ₀ x.1 < lev δ₀ q ∧ lev δ x.1 < lev δ q := by
      intro q hq
      obtain ⟨hqv, hqx⟩ := hother e he x.1 q hq
      have hqn : ¬ C.IsIn q := by
        intro hqin
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hqin
        have hxy : x ≠ y := fun hxy => hqx (by rw [hxy])
        rcases retilt_pairwise_or h.ins_order hx hy hxy with hR | hR
        · have h1 := (hR y.1 x.1 ⟨e, he, hq⟩ ⟨e, he, hq.symm⟩).1
          rw [retilt_cross_self] at h1
          exact lt_irrefl _ h1
        · have h1 := (hR x.1 y.1 ⟨e, he, hq.symm⟩ ⟨e, he, hq⟩).1
          rw [retilt_cross_self] at h1
          exact lt_irrefl _ h1
      exact ⟨h.ins_before x hx q hqv hqn, hin x hx q hqv hqn⟩
    apply retilt_corr_of_mul_pos
    rcases hp with hp | hp
    · obtain ⟨k1, k2⟩ := key e.tgt (Or.inl ⟨hp, rfl⟩)
      rw [lev_sub, lev_sub, hp]
      exact mul_pos (by linarith) (by linarith)
    · obtain ⟨k1, k2⟩ := key e.src (Or.inr ⟨rfl, hp⟩)
      rw [lev_sub, lev_sub, hp]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  -- an edge at an output point keeps its status
  have hcout : ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsOut p → corr δ₀ δ (e.tgt - e.src) = 0 := by
    intro e he p hp hpout
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpout
    have key : ∀ q, e.Joins x.1 q → lev δ₀ q < lev δ₀ x.1 ∧ lev δ q < lev δ x.1 := by
      intro q hq
      obtain ⟨hqv, hqx⟩ := hother e he x.1 q hq
      have hqn : ¬ C.IsOut q := by
        intro hqout
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hqout
        have hxy : x ≠ y := fun hxy => hqx (by rw [hxy])
        rcases retilt_pairwise_or h.outs_order hx hy hxy with hR | hR
        · have h1 := (hR y.1 x.1 ⟨e, he, hq⟩ ⟨e, he, hq.symm⟩).1
          rw [sub_self, retilt_cross_zero_right] at h1
          exact lt_irrefl _ h1
        · have h1 := (hR x.1 y.1 ⟨e, he, hq.symm⟩ ⟨e, he, hq⟩).1
          rw [sub_self, retilt_cross_zero_right] at h1
          exact lt_irrefl _ h1
      exact ⟨h.outs_after x hx q hqv hqn, hout x hx q hqv hqn⟩
    apply retilt_corr_of_mul_pos
    rcases hp with hp | hp
    · obtain ⟨k1, k2⟩ := key e.tgt (Or.inl ⟨hp, rfl⟩)
      rw [lev_sub, lev_sub, hp]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · obtain ⟨k1, k2⟩ := key e.src (Or.inr ⟨rfl, hp⟩)
      rw [lev_sub, lev_sub, hp]
      exact mul_pos (by linarith) (by linarith)
  -- an edge at a box keeps its status
  have hcbox : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, e.EndsAt b.1 →
      0 < lev δ (e.tgt - e.src) * lev δ₀ (e.tgt - e.src) ∧
        ν e + corr δ₀ δ (e.tgt - e.src) = ν e := fun b hb e he hend =>
    ⟨hbox b hb e he hend, by rw [retilt_corr_of_mul_pos (hbox b hb e he hend), add_zero]⟩
  exact
    { edges_nodup := h.edges_nodup
      boxes_nodup := h.boxes_nodup
      runs := fun e he => retilt_runsAt (h.runs e he)
      planar := h.planar
      box_planar := h.box_planar
      joint_tgt := fun e he h1 h2 h3 => by
        obtain ⟨e', he', hs, ho, ht⟩ := h.joint_tgt e he h1 h2 h3
        exact ⟨e', he', hs, ho, retilt_turn (h.runs e he) (h.runs e' he') ht⟩
      joint_src := h.joint_src
      tgt_inj := h.tgt_inj
      src_inj := h.src_inj
      joint_inner := h.joint_inner
      box_inner := h.box_inner
      ins_edge := fun x hx => by
        obtain ⟨e, he, hend, hlab⟩ := h.ins_edge x hx
        refine ⟨e, he, hend, ?_⟩
        show (e.obj, ν e + corr δ₀ δ (e.tgt - e.src)) = x.2
        rw [hcin e he x.1 hend (List.mem_map_of_mem hx), add_zero]
        exact hlab
      outs_edge := fun x hx => by
        obtain ⟨e, he, hend, hlab⟩ := h.outs_edge x hx
        refine ⟨e, he, hend, ?_⟩
        show (e.obj, ν e + corr δ₀ δ (e.tgt - e.src)) = x.2
        rw [hcout e he x.1 hend (List.mem_map_of_mem hx), add_zero]
        exact hlab
      edge_ins := fun e he p hp hpin => by
        show (p, (e.obj, ν e + corr δ₀ δ (e.tgt - e.src))) ∈ C.ins
        rw [hcin e he p hp hpin, add_zero]
        exact h.edge_ins e he p hp hpin
      edge_outs := fun e he p hp hpout => by
        show (p, (e.obj, ν e + corr δ₀ δ (e.tgt - e.src))) ∈ C.outs
        rw [hcout e he p hp hpout, add_zero]
        exact h.edge_outs e he p hp hpout
      ins_before := hin
      outs_after := hout
      ins_order := h.ins_order
      outs_order := h.outs_order
      box_side := fun b hb e he hend =>
        (pos_and_pos_or_neg_and_neg_of_mul_pos (hbox b hb e he hend)).elim (fun h' => h'.1.ne')
          (fun h' => h'.1.ne)
      box_dom := fun b hb => retilt_isFanAt (hcbox b hb) (h.box_dom b hb)
      box_cod := fun b hb => retilt_isFanAt (hcbox b hb) (h.box_cod b hb) }

/-- A vector whose levels for the tilts `0` and `δ₀` are positive has a positive level for
every tilt between them: the level is affine in the tilt. -/
private theorem retilt_lev_pos {δ₀ δ : ℝ} (hδ : δ ∈ Set.uIcc 0 δ₀) {v : ℝ × ℝ}
    (h0 : 0 < lev 0 v) (h1 : 0 < lev δ₀ v) : 0 < lev δ v := by
  simp only [lev, zero_mul, add_zero] at *
  rcases Set.mem_uIcc.1 hδ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases le_total 0 v.2 with hv | hv
  · linarith [mul_nonneg a hv]
  · linarith [mul_le_mul_of_nonpos_right b hv]
  · linarith [mul_le_mul_of_nonneg_right a hv]
  · linarith [mul_nonneg_of_nonpos_of_nonpos b hv]

/-- A configuration that is valid for the tilt `δ₀` with its own winding numbers is robust,
that is, valid for every tilt between `0` and `δ₀` with the winding numbers counted accordingly,
provided that for the tilt `0` the inputs are passed before all other vertices, the outputs
after all other vertices, and the direction of no edge at a box has changed the sign of its
level. -/
theorem Cfg.Valid.robust {C : Cfg S} {δ₀ : ℝ} (h : C.Valid δ₀ Edge.num)
    (hin : ∀ x ∈ C.ins, ∀ q, C.IsVertex q → ¬ C.IsIn q → lev 0 x.1 < lev 0 q)
    (hout : ∀ x ∈ C.outs, ∀ q, C.IsVertex q → ¬ C.IsOut q → lev 0 q < lev 0 x.1)
    (hbox : ∀ b ∈ C.boxes, ∀ e ∈ C.edges, e.EndsAt b.1 →
      0 < lev 0 (e.tgt - e.src) * lev δ₀ (e.tgt - e.src)) : C.Robust δ₀ := by
  intro δ hδ
  have key : ∀ u w : ℝ × ℝ, lev 0 u < lev 0 w → lev δ₀ u < lev δ₀ w → lev δ u < lev δ w := by
    intro u w a b
    have h1 := retilt_lev_pos hδ (v := w - u) (by rw [lev_sub]; linarith)
      (by rw [lev_sub]; linarith)
    rw [lev_sub] at h1
    linarith
  refine h.retilt (fun x hx q hq hqn => key _ _ (hin x hx q hq hqn) (h.ins_before x hx q hq hqn))
    (fun x hx q hq hqn => key _ _ (hout x hx q hq hqn) (h.outs_after x hx q hq hqn))
    (fun b hb e he hend => ?_)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hbox b hb e he hend) with ⟨a, b'⟩ | ⟨a, b'⟩
  · exact mul_pos (retilt_lev_pos hδ a b') b'
  · have a' : 0 < lev 0 (-(e.tgt - e.src)) := by rw [retilt_lev_neg]; linarith
    have b'' : 0 < lev δ₀ (-(e.tgt - e.src)) := by rw [retilt_lev_neg]; linarith
    have h1 := retilt_lev_pos hδ a' b''
    rw [retilt_lev_neg] at h1
    exact mul_pos_of_neg_of_neg (by linarith) b'

end Autonomous
