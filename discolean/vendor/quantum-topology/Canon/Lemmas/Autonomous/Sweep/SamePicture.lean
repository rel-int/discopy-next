/-
Diagrams that show the same picture have the same sweep.
-/
import Canon.Lemmas.Autonomous.Segment
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.Autonomous.Sweep.Tilt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.Compact

/-!
# The sweep of a picture

Two diagrams that show the same picture (`Diagram.SamePicture`: the same boxes, inputs and
outputs and the same labelled points on the wires, with possibly other vertices on the straight
pieces of the wires) have the same sweep (`Diagram.SamePicture.sweep_eq`).

* The generators agree at every point.  At a point `p` where a wire of `D` turns back, the edge
  of `D` that ends at `p` is covered by finitely many edges of `D'` with its label; one of them
  contains `p` and a further point of that edge, and it ends at `p` since its direction agrees
  with its winding number.  As the two edges of `D'` through `p` are distinct, they are the edge
  that ends at `p` and the edge that starts at `p`, with the labels that they have in `D`.
* The numbers of edges passing above a point agree.  For a slightly tilted sweep line through
  `p` no end point of an edge other than `p` lies on the line, and then the edges passing above
  `p` correspond to the points of the picture on the line above `p`.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

section Ray

variable {α : Type u} {δ : ℝ} {p : ℝ × ℝ}

/-- For a point `x` of the line through `a` and `b` on the sweep line of `p`, the point `p` lies
on the right of the vector from `a` to `b` exactly when it lies below `x` (if `b` is on a
higher level than `a`). -/
private theorem sp_cross_eq {a b x : ℝ × ℝ} {t : ℝ} (hx1 : x.1 = a.1 + t * (b.1 - a.1))
    (hx2 : x.2 = a.2 + t * (b.2 - a.2)) (hl : lev δ x = lev δ p) :
    cross (b - a) (p - a) = lev δ (b - a) * (p.2 - x.2) := by
  simp only [lev] at hl
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub]
  rw [hx1, hx2] at hl
  rw [hx2]
  linear_combination (b.2 - a.2) * hl

/-- A segment whose ends lie on two sides of the sweep line of `p`, with `p` on the right of
the vector from the lower end to the higher end, meets the sweep line above `p`. -/
private theorem sp_exists_of_cross {a b : ℝ × ℝ} (ha : lev δ a < lev δ p) (hb : lev δ p < lev δ b)
    (hc : cross (b - a) (p - a) < 0) :
    ∃ x ∈ segment ℝ a b, lev δ x = lev δ p ∧ p.2 < x.2 := by
  have hab : 0 < lev δ b - lev δ a := by linarith
  set t : ℝ := (lev δ p - lev δ a) / (lev δ b - lev δ a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hab.le
  have ht1 : t ≤ 1 := (div_le_one hab).2 (by linarith)
  have hx : (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) ∈ segment ℝ a b :=
    mem_segment_iff_exists.2 ⟨t, ht0, ht1, rfl, rfl⟩
  have hl : lev δ (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) = lev δ p := by
    have h1 : t * (lev δ b - lev δ a) = lev δ p - lev δ a := div_mul_cancel₀ _ hab.ne'
    simp only [lev] at h1 ⊢
    linear_combination h1
  refine ⟨_, hx, hl, ?_⟩
  have key := sp_cross_eq (δ := δ) (p := p) (a := a) (b := b) (t := t) rfl rfl hl
  rw [key, lev_sub] at hc
  have := neg_of_mul_neg_right hc hab.le
  linarith

/-- A point of a segment on the sweep line of `p`, when the ends of the segment lie on two
sides of that line: if it is above `p`, then `p` is on the right of the vector from the lower
end to the higher end. -/
private theorem sp_cross_of_mem {a b x : ℝ × ℝ} (ha : lev δ a < lev δ p) (hb : lev δ p < lev δ b)
    (hx : x ∈ segment ℝ a b) (hl : lev δ x = lev δ p) (hy : p.2 < x.2) :
    cross (b - a) (p - a) < 0 := by
  obtain ⟨t, -, -, hx1, hx2⟩ := mem_segment_iff_exists.1 hx
  rw [sp_cross_eq hx1 hx2 hl, lev_sub]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- The level along a segment: a point of the segment on the sweep line of `p` lies between
the levels of the ends. -/
private theorem sp_lev_mem {a b x : ℝ × ℝ} (hx : x ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ lev δ x = lev δ a + t * (lev δ b - lev δ a) ∧
      x.1 = a.1 + t * (b.1 - a.1) ∧ x.2 = a.2 + t * (b.2 - a.2) := by
  obtain ⟨t, h0, h1, hx1, hx2⟩ := mem_segment_iff_exists.1 hx
  refine ⟨t, h0, h1, ?_, hx1, hx2⟩
  simp only [lev, hx1, hx2]
  ring

/-- Two points of a segment on one sweep line are equal, when the ends of the segment are not
on one sweep line. -/
private theorem sp_eq_of_lev_eq {a b x y : ℝ × ℝ} (hab : lev δ a ≠ lev δ b)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) (hl : lev δ x = lev δ y) : x = y := by
  obtain ⟨t, -, -, hxl, hx1, hx2⟩ := sp_lev_mem (δ := δ) hx
  obtain ⟨r, -, -, hyl, hy1, hy2⟩ := sp_lev_mem (δ := δ) hy
  have h1 : (t - r) * (lev δ b - lev δ a) = 0 := by linear_combination hl + hyl - hxl
  have h2 : t = r := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact absurd (by linarith) hab
  subst h2
  exact Prod.ext (hx1.trans hy1.symm) (hx2.trans hy2.symm)

/-- An edge whose ends are not on the sweep line of `p` passes above `p` exactly when it has a
point on that line above `p`. -/
private theorem sp_passesAbove_iff {e : Edge α} (hs : lev δ e.src ≠ lev δ p)
    (ht : lev δ e.tgt ≠ lev δ p) :
    e.PassesAbove δ p ↔ ∃ x ∈ segment ℝ e.src e.tgt, lev δ x = lev δ p ∧ p.2 < x.2 := by
  have hb : ∀ {a b : ℝ × ℝ}, lev δ a ≠ lev δ b → (Before δ a b ↔ lev δ a < lev δ b) := by
    intro a b hab
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hab
    · exact fun h => Or.inl h
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact sp_exists_of_cross ((hb hs).1 h1) ((hb ht.symm).1 h2) h3
    · obtain ⟨x, hx, hl, hy⟩ := sp_exists_of_cross ((hb ht).1 h1) ((hb hs.symm).1 h2) h3
      exact ⟨x, segment_symm ℝ e.tgt e.src ▸ hx, hl, hy⟩
  · rintro ⟨x, hx, hl, hy⟩
    obtain ⟨t, h0, h1, hxl, -, -⟩ := sp_lev_mem (δ := δ) hx
    rw [hl] at hxl
    rcases lt_or_gt_of_ne hs with hs' | hs' <;> rcases lt_or_gt_of_ne ht with ht' | ht'
    · exfalso
      rcases h0.eq_or_lt with h | h
      · rw [← h] at hxl
        linarith
      · nlinarith [mul_pos h (sub_pos.2 ht'), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs'.le)]
    · exact Or.inl ⟨Or.inl hs', Or.inl ht', sp_cross_of_mem hs' ht' hx hl hy⟩
    · exact Or.inr ⟨Or.inl ht', Or.inl hs',
        sp_cross_of_mem ht' hs' (segment_symm ℝ e.src e.tgt ▸ hx) hl hy⟩
    · exfalso
      rcases h0.eq_or_lt with h | h
      · rw [← h] at hxl
        linarith
      · nlinarith [mul_pos h (sub_pos.2 ht'), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs'.le)]

/-- The number of edges passing above a point is monotone in the picture: if every point of the
edges `es` lies on an edge of `es'`, the edges `es` meet only in end points, and no end point of
an edge of either list other than `p` lies on the sweep line of `p`, then at most as many edges
of `es` as of `es'` pass above `p`. -/
private theorem sp_above_le {es es' : List (Edge α)} (hnd : es.Nodup)
    (hpl : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' → ∀ x ∈ segment ℝ e.src e.tgt,
      x ∈ segment ℝ e'.src e'.tgt → e.EndsAt x ∧ e'.EndsAt x)
    (hgen : ∀ e ∈ es, ∀ w, e.EndsAt w → w ≠ p → lev δ w ≠ lev δ p)
    (hne' : ∀ e ∈ es', e.src ≠ e.tgt)
    (hgen' : ∀ e ∈ es', ∀ w, e.EndsAt w → w ≠ p → lev δ w ≠ lev δ p)
    (hpic : ∀ x, (∃ e ∈ es, x ∈ segment ℝ e.src e.tgt) → ∃ e ∈ es', x ∈ segment ℝ e.src e.tgt) :
    above δ es p ≤ above δ es' p := by
  classical
  -- an edge passing above `p` has its ends off the sweep line of `p`
  have hoff : ∀ e ∈ es, e.PassesAbove δ p → lev δ e.src ≠ lev δ p ∧ lev δ e.tgt ≠ lev δ p := by
    intro e he hP
    have hs : e.src ≠ p := by
      rintro h
      rcases hP with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
      · exact Before.irrefl δ p (h ▸ h1)
      · exact Before.irrefl δ p (h ▸ h2)
    have ht : e.tgt ≠ p := by
      rintro h
      rcases hP with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
      · exact Before.irrefl δ p (h ▸ h2)
      · exact Before.irrefl δ p (h ▸ h1)
    exact ⟨hgen e he _ (Or.inl rfl) hs, hgen e he _ (Or.inr rfl) ht⟩
  -- an edge with a point on the sweep line above `p` has its ends off that line
  have hoff' : ∀ e ∈ es', ∀ x ∈ segment ℝ e.src e.tgt, lev δ x = lev δ p → p.2 < x.2 →
      lev δ e.src ≠ lev δ p ∧ lev δ e.tgt ≠ lev δ p := by
    intro e he x hx hl hy
    have hxp : x ≠ p := fun h => by rw [h] at hy; exact lt_irrefl _ hy
    by_cases hs : e.src = p
    · have ht : e.tgt ≠ p := fun h => hne' e he (hs.trans h.symm)
      have ht' := hgen' e he e.tgt (Or.inr rfl) ht
      refine absurd ?_ hxp
      rw [← hs]
      refine sp_eq_of_lev_eq (δ := δ) ?_ hx (left_mem_segment ℝ _ _) (by rw [hl, hs])
      rw [hs]
      exact ht'.symm
    · by_cases ht : e.tgt = p
      · have hs' := hgen' e he e.src (Or.inl rfl) hs
        refine absurd ?_ hxp
        rw [← ht]
        refine sp_eq_of_lev_eq (δ := δ) ?_ hx (right_mem_segment ℝ _ _) (by rw [hl, ht])
        rw [ht]
        exact hs'
      · exact ⟨hgen' e he e.src (Or.inl rfl) hs, hgen' e he e.tgt (Or.inr rfl) ht⟩
  -- every edge of `es` passing above `p` shares its point on the line with such an edge of `es'`
  have key : ∀ e ∈ es.filter (fun e => decide (e.PassesAbove δ p)),
      ∃ e' ∈ es'.filter (fun e => decide (e.PassesAbove δ p)), ∃ x,
        x ∈ segment ℝ e.src e.tgt ∧ x ∈ segment ℝ e'.src e'.tgt ∧ lev δ x = lev δ p ∧
          p.2 < x.2 := by
    intro e he
    rw [List.mem_filter, decide_eq_true_iff] at he
    obtain ⟨x, hx, hl, hy⟩ := (sp_passesAbove_iff (hoff e he.1 he.2).1 (hoff e he.1 he.2).2).1 he.2
    obtain ⟨e', he', hx'⟩ := hpic x ⟨e, he.1, hx⟩
    refine ⟨e', ?_, x, hx, hx', hl, hy⟩
    rw [List.mem_filter, decide_eq_true_iff]
    have h2 := hoff' e' he' x hx' hl hy
    exact ⟨he', (sp_passesAbove_iff h2.1 h2.2).2 ⟨x, hx', hl, hy⟩⟩
  choose! f hf using key
  have hinj : Set.InjOn f ↑(es.filter (fun e => decide (e.PassesAbove δ p))).toFinset := by
    intro e₁ h₁ e₂ h₂ heq
    rw [Finset.mem_coe, List.mem_toFinset] at h₁ h₂
    obtain ⟨h₁', x₁, hx₁, hx₁', hl₁, hy₁⟩ := hf e₁ h₁
    obtain ⟨-, x₂, hx₂, hx₂', hl₂, hy₂⟩ := hf e₂ h₂
    rw [← heq] at hx₂'
    have hm := (List.mem_filter.1 h₁').1
    have h3 := hoff' (f e₁) hm x₁ hx₁' hl₁ hy₁
    have hab : lev δ (f e₁).src ≠ lev δ (f e₁).tgt := by
      intro hab
      obtain ⟨t, -, -, hxl, -, -⟩ := sp_lev_mem (δ := δ) hx₁'
      rw [hab, sub_self, mul_zero, add_zero, hl₁] at hxl
      exact h3.2 hxl.symm
    have hxx : x₁ = x₂ := sp_eq_of_lev_eq hab hx₁' hx₂' (hl₁.trans hl₂.symm)
    by_contra hne
    have h4 := (hpl e₁ (List.mem_filter.1 h₁).1 e₂ (List.mem_filter.1 h₂).1 hne x₁ hx₁
      (hxx ▸ hx₂)).1
    have hxp : x₁ ≠ p := fun h => by rw [h] at hy₁; exact lt_irrefl _ hy₁
    exact hgen e₁ (List.mem_filter.1 h₁).1 x₁ h4 hxp hl₁
  unfold above
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  calc (es.filter (fun e => decide (e.PassesAbove δ p))).length
      = (es.filter (fun e => decide (e.PassesAbove δ p))).toFinset.card :=
        (List.toFinset_card_of_nodup (hnd.filter _)).symm
    _ ≤ (es'.filter (fun e => decide (e.PassesAbove δ p))).toFinset.card := by
        refine Finset.card_le_card_of_injOn f ?_ hinj
        intro e he
        rw [Finset.mem_coe, List.mem_toFinset] at he ⊢
        exact (hf e he).1
    _ ≤ (es'.filter (fun e => decide (e.PassesAbove δ p))).length := List.toFinset_card_le _

/-- Two lists of edges that cover the same points of the plane, each meeting only in end points,
have the same number of edges passing above a point `p`, when no end point of an edge other than
`p` lies on the sweep line of `p`. -/
private theorem sp_above_eq {es es' : List (Edge α)} (hnd : es.Nodup) (hnd' : es'.Nodup)
    (hpl : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' → ∀ x ∈ segment ℝ e.src e.tgt,
      x ∈ segment ℝ e'.src e'.tgt → e.EndsAt x ∧ e'.EndsAt x)
    (hpl' : ∀ e ∈ es', ∀ e' ∈ es', e ≠ e' → ∀ x ∈ segment ℝ e.src e.tgt,
      x ∈ segment ℝ e'.src e'.tgt → e.EndsAt x ∧ e'.EndsAt x)
    (hne : ∀ e ∈ es, e.src ≠ e.tgt) (hne' : ∀ e ∈ es', e.src ≠ e.tgt)
    (hgen : ∀ e ∈ es, ∀ w, e.EndsAt w → w ≠ p → lev δ w ≠ lev δ p)
    (hgen' : ∀ e ∈ es', ∀ w, e.EndsAt w → w ≠ p → lev δ w ≠ lev δ p)
    (hpic : ∀ x, (∃ e ∈ es, x ∈ segment ℝ e.src e.tgt) ↔ ∃ e ∈ es', x ∈ segment ℝ e.src e.tgt) :
    above δ es p = above δ es' p :=
  le_antisymm (sp_above_le hnd hpl hgen hne' hgen' fun x => (hpic x).1)
    (sp_above_le hnd' hpl' hgen' hne hgen fun x => (hpic x).2)

end Ray

section Cover

variable {α : Type u}

/-- A segment of the plane is closed. -/
private theorem sp_isClosed_segment (a b : ℝ × ℝ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- A property that holds eventually for each member of a list holds eventually for all its
members. -/
private theorem sp_eventually_forall_mem {ι X : Type*} {F : Filter X} {P : ι → X → Prop}
    (l : List ι) (h : ∀ i ∈ l, ∀ᶠ x in F, P i x) : ∀ᶠ x in F, ∀ i ∈ l, P i x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
    exact h.1.and (ih h.2)

/-- If every point of the segment from `a` to `p` lies on an edge of a list with a property `P`,
then one of these edges contains `p` and a point of the segment other than `p`. -/
private theorem sp_exists_edge_through (es : List (Edge α)) {a p : ℝ × ℝ} (P : Edge α → Prop)
    (hcover : ∀ x ∈ segment ℝ a p, ∃ f ∈ es, P f ∧ x ∈ segment ℝ f.src f.tgt) :
    ∃ f ∈ es, P f ∧ p ∈ segment ℝ f.src f.tgt ∧
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p + s • (a - p) ∈ segment ℝ f.src f.tgt := by
  -- near `p`, only the edges through `p` are met
  have h1 : ∀ f ∈ es, ∀ᶠ x in 𝓝 p, p ∉ segment ℝ f.src f.tgt → x ∉ segment ℝ f.src f.tgt := by
    intro f _
    by_cases hp : p ∈ segment ℝ f.src f.tgt
    · exact Eventually.of_forall fun x h => absurd hp h
    · filter_upwards [(sp_isClosed_segment f.src f.tgt).isOpen_compl.mem_nhds hp] with x hx _
      exact hx
  have h2 := sp_eventually_forall_mem es h1
  have hc : Tendsto (fun s : ℝ => p + s • (a - p)) (𝓝 0) (𝓝 p) := by
    have : Continuous fun s : ℝ => p + s • (a - p) := by fun_prop
    simpa using this.tendsto 0
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ f ∈ es, p ∉ segment ℝ f.src f.tgt →
      p + s • (a - p) ∉ segment ℝ f.src f.tgt := nhdsWithin_le_nhds (hc.eventually h2)
  obtain ⟨s, hs, hs01⟩ := (h3.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hx : p + s • (a - p) ∈ segment ℝ a p := by
    refine ⟨s, 1 - s, hs01.1.le, by linarith [hs01.2], by ring, ?_⟩
    ext <;> simp <;> ring
  obtain ⟨f, hf, hPf, hxf⟩ := hcover _ hx
  refine ⟨f, hf, hPf, ?_, s, hs01.1, hs01.2, hxf⟩
  by_contra hpf
  exact hs f hf hpf hxf

/-- Two vectors that are negative multiples of each other do not both run forward. -/
private theorem sp_not_forward {u v : ℝ × ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h1 : r * u.1 = -(s * v.1)) (h2 : r * u.2 = -(s * v.2)) (hu : Forward u) (hv : Forward v) :
    False := by
  rcases hu with hu | ⟨hu1, hu2⟩ <;> rcases hv with hv | ⟨hv1, hv2⟩
  · nlinarith [mul_pos hr hu, mul_pos hs hv]
  · rw [hv1, mul_zero, neg_zero] at h1
    nlinarith [mul_pos hr hu]
  · rw [hu1, mul_zero] at h1
    nlinarith [mul_pos hs hv]
  · nlinarith [mul_pos hr hu2, mul_pos hs hv2]

/-- Two vectors that are negative multiples of each other do not both agree with one winding
number. -/
private theorem sp_not_runs {u v : ℝ × ℝ} {r s : ℝ} {n : ℤ} (hr : 0 < r) (hs : 0 < s)
    (h1 : r * u.1 = -(s * v.1)) (h2 : r * u.2 = -(s * v.2)) (hu : Runs u n) (hv : Runs v n) :
    False := by
  rcases hu with ⟨he, hu⟩ | ⟨ho, hu⟩ <;> rcases hv with ⟨he', hv⟩ | ⟨ho', hv⟩
  · exact sp_not_forward hr hs h1 h2 hu hv
  · exact (Int.not_even_iff_odd.2 ho') he
  · exact (Int.not_even_iff_odd.2 ho) he'
  · refine sp_not_forward (u := -u) (v := -v) hr hs ?_ ?_ hu hv
    · simp only [Prod.fst_neg]
      linarith
    · simp only [Prod.snd_neg]
      linarith

end Cover

namespace Diagram

variable {S : Signature.{u}}

/-- Showing the same picture is symmetric. -/
private theorem sp_symm {D D' : Diagram S} (h : D.SamePicture D') : D'.SamePicture D :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun b => (h.2.2.2.2.1 b).symm,
    fun p w => (h.2.2.2.2.2 p w).symm⟩

/-- A generator of a diagram at a point is also the generator at that point of every diagram
showing the same picture. -/
private theorem sp_genAt_eq_some {D D' : Diagram S} (h : D.SamePicture D') {p : ℝ × ℝ}
    {g : Gen S.wordSig} (hg : D.genAt p = some g) : D'.genAt p = some g := by
  obtain ⟨hl, hr, -, -, hbox, hpic⟩ := h
  unfold Diagram.genAt at hg ⊢
  by_cases hb : p ∈ D.boxes.map Prod.fst
  · obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hb
    rw [genAt_of_box hbm rfl D.boxes_nodup] at hg
    rw [genAt_of_box ((hbox b).1 hbm) rfl D'.boxes_nodup]
    exact hg
  · have hb' : p ∉ D'.boxes.map Prod.fst := by
      intro hp
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hp
      exact hb (List.mem_map.2 ⟨b, (hbox b).2 hbm, rfl⟩)
    -- the two edges of `D` at `p`
    obtain ⟨e, he, hep⟩ : ∃ e ∈ D.edges, e.tgt = p := by
      by_contra hcon
      push Not at hcon
      rw [genAt_eq_none_of_forall_tgt_ne hb hcon] at hg
      cases hg
    obtain ⟨e', he', he'p⟩ : ∃ e ∈ D.edges, e.src = p := by
      by_contra hcon
      push Not at hcon
      rw [genAt_eq_none_of_forall_src_ne hb hcon] at hg
      cases hg
    have hD := genAt_of_joint (ν := Edge.num) hb he he' hep he'p
      (fun f hf hfp => D.tgt_inj f hf e he (hfp.trans hep.symm) (by rwa [hfp]))
      (fun f hf hfp => D.src_inj f hf e' he' (hfp.trans he'p.symm) (by rwa [hfp]))
    have hnum : e.num ≠ e'.num := by
      intro heq
      rw [hD, if_pos heq] at hg
      cases hg
    -- the edge of `D'` along the edge of `D` that ends at `p`
    obtain ⟨f, hf, hfl, hpf, s, hs0, hs1, hxf⟩ := sp_exists_edge_through D'.edges
      (a := e.src) (p := p) (fun f => f.label = e.label) fun x hx =>
        (hpic x e.label).1 ⟨e, he, rfl, by rwa [hep]⟩
    obtain ⟨f', hf', hfl', hpf'⟩ := (hpic p e'.label).1
      ⟨e', he', rfl, by rw [← he'p]; exact left_mem_segment ℝ _ _⟩
    have hff' : f ≠ f' := by
      intro heq
      rw [← heq, hfl] at hfl'
      exact hnum (congrArg Prod.snd hfl')
    obtain ⟨hfe, hfe'⟩ := D'.planar f hf f' hf' hff' p hpf hpf'
    have hft : f.tgt = p := by
      rcases hfe with hsrc | htgt
      · exfalso
        rw [hsrc] at hxf
        obtain ⟨r, hr0, hr1, hx1, hx2⟩ := mem_segment_iff_exists.1 hxf
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub] at hx1 hx2
        have hrpos : 0 < r := by
          rcases hr0.eq_or_lt with h0 | h0
          · exfalso
            rw [← h0] at hx1 hx2
            have h1 : e.src.1 = p.1 := by
              have : s * (e.src.1 - p.1) = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h
              · exact absurd h hs0.ne'
              · linarith
            have h2 : e.src.2 = p.2 := by
              have : s * (e.src.2 - p.2) = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h
              · exact absurd h hs0.ne'
              · linarith
            exact D.edge_ne e he ((Prod.ext h1 h2).trans hep.symm)
          · exact h0
        have hrf := D'.edge_runs f hf
        have hre := D.edge_runs e he
        have hnum' : f.num = e.num := congrArg Prod.snd hfl
        rw [hnum'] at hrf
        refine sp_not_runs hrpos hs0 ?_ ?_ hrf hre
        · simp only [Prod.fst_sub, hsrc, hep]
          linarith
        · simp only [Prod.snd_sub, hsrc, hep]
          linarith
      · exact htgt
    have hfs' : f'.src = p := by
      rcases hfe' with hsrc | htgt
      · exact hsrc
      · exact absurd (D'.tgt_inj f hf f' hf' (hft.trans htgt.symm) (by rwa [hft])) hff'
    have hD' := genAt_of_joint (ν := Edge.num) hb' hf hf' hft hfs'
      (fun k hk hkp => D'.tgt_inj k hk f hf (hkp.trans hft.symm) (by rwa [hkp]))
      (fun k hk hkp => D'.src_inj k hk f' hf' (hkp.trans hfs'.symm) (by rwa [hkp]))
    have e1 : f.num = e.num := congrArg Prod.snd hfl
    have e2 : f'.num = e'.num := congrArg Prod.snd hfl'
    have e3 : f.obj = e.obj := congrArg Prod.fst hfl
    rw [hD', e1, e2, e3, ← hD]
    exact hg

/-- Diagrams showing the same picture have the same generator at every point. -/
private theorem sp_genAt_eq {D D' : Diagram S} (h : D.SamePicture D') (p : ℝ × ℝ) :
    D.genAt p = D'.genAt p := by
  cases hg : D.genAt p with
  | some g => exact (sp_genAt_eq_some h hg).symm
  | none =>
    cases hg' : D'.genAt p with
    | none => rfl
    | some g =>
      rw [sp_genAt_eq_some (sp_symm h) hg'] at hg
      cases hg

/-- Diagrams showing the same picture have the same number of edges passing above every
point. -/
private theorem sp_above_zero_eq {D D' : Diagram S} (h : D.SamePicture D') (p : ℝ × ℝ) :
    Autonomous.above 0 D.edges p = Autonomous.above 0 D'.edges p := by
  -- a small tilt for which no end point of an edge other than `p` is on the sweep line of `p`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, ∀ w ∈ D.edges.map Edge.src ++ D.edges.map Edge.tgt ++
      (D'.edges.map Edge.src ++ D'.edges.map Edge.tgt),
      (Before δ p w ↔ Before 0 p w) ∧ (Before δ w p ↔ Before 0 w p) ∧
        (w ≠ p → lev δ w ≠ lev δ p) := by
    refine (sp_eventually_forall_mem (F := 𝓝[>] (0 : ℝ)) _ fun w _ => ?_).exists
    by_cases hw : w = p
    · filter_upwards [eventually_gt_before_iff 0 p w, eventually_gt_before_iff 0 w p]
        with δ h1 h2
      exact ⟨h1, h2, fun h => absurd hw h⟩
    · filter_upwards [eventually_gt_before_iff 0 p w, eventually_gt_before_iff 0 w p,
        eventually_gt_lev_ne 0 hw] with δ h1 h2 h3
      exact ⟨h1, h2, fun _ => h3⟩
  have hW : ∀ e ∈ D.edges, ∀ w, e.EndsAt w → w ∈ D.edges.map Edge.src ++
      D.edges.map Edge.tgt ++ (D'.edges.map Edge.src ++ D'.edges.map Edge.tgt) := by
    rintro e he w (rfl | rfl)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  have hW' : ∀ e ∈ D'.edges, ∀ w, e.EndsAt w → w ∈ D.edges.map Edge.src ++
      D.edges.map Edge.tgt ++ (D'.edges.map Edge.src ++ D'.edges.map Edge.tgt) := by
    rintro e he w (rfl | rfl)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem he))
  rw [← above_congr_tilt (δ := 0) (δ' := δ) fun w ⟨e, he, hw⟩ =>
      ⟨(hδ w (hW e he w hw)).1, (hδ w (hW e he w hw)).2.1⟩,
    ← above_congr_tilt (δ := 0) (δ' := δ) fun w ⟨e, he, hw⟩ =>
      ⟨(hδ w (hW' e he w hw)).1, (hδ w (hW' e he w hw)).2.1⟩]
  refine sp_above_eq D.edges_nodup D'.edges_nodup D.planar D'.planar D.edge_ne D'.edge_ne
    (fun e he w hw => (hδ w (hW e he w hw)).2.2) (fun e he w hw => (hδ w (hW' e he w hw)).2.2)
    fun x => ?_
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨e', he', -, hx'⟩ := (h.2.2.2.2.2 x e.label).1 ⟨e, he, rfl, hx⟩
    exact ⟨e', he', hx'⟩
  · rintro ⟨e, he, hx⟩
    obtain ⟨e', he', -, hx'⟩ := (h.2.2.2.2.2 x e.label).2 ⟨e, he, rfl, hx⟩
    exact ⟨e', he', hx'⟩

/-- Diagrams that show the same picture have the same sweep. -/
theorem SamePicture.sweep_eq {D D' : Diagram S} (h : D.SamePicture D') :
    D.sweep = D'.sweep := by
  have hgen : Autonomous.genAt Edge.num D.edges D.boxes =
      Autonomous.genAt Edge.num D'.edges D'.boxes :=
    funext (sp_genAt_eq h)
  have hev : Autonomous.events 0 Edge.num D.edges D.boxes =
      Autonomous.events 0 Edge.num D'.edges D'.boxes :=
    events_eq_of pairwise_events fun p => by rw [mem_events, hgen]
  have hdom : D.dom = D'.dom := by
    unfold Diagram.dom
    rw [h.2.2.1]
  unfold Diagram.sweep sweepAt skel
  rw [hdom, hev, hgen]
  congr 1
  refine List.filterMap_congr fun p _ => ?_
  rw [sp_above_zero_eq h p]

end Diagram

end Autonomous
