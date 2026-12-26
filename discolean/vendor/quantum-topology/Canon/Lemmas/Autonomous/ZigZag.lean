/-
The zig-zag piece: a wire that turns back twice.
-/
import Canon.Lemmas.Autonomous.SlabLemmas

/-!
# The zig-zag piece

`zz x₀ x₁ w h p q` is the diagram of one wire with label `w` that enters at the height `h` on the
left side, runs to the point `p`, then to the point `q`, and leaves at the height `h` on the right
side.  One of the two points lies above the height `h` and the other below it, so the three
edges do not cross, wherever the two points are placed between the sides.  When `q` is to the
left of `p` the wire turns back twice; when `q` is to the right of `p` it does not turn back.
In between, the middle edge is vertical.
-/

namespace Autonomous

universe u

/-- When the vector from `p` to `q` runs forward, the direction of `mkEdge w p q` agrees with its
winding number; the edge may be vertical. -/
private theorem mkEdge_runs_of_forward {α : Type u} (w : α × ℤ) (p q : ℝ × ℝ)
    (hpq : Forward (q - p)) :
    Runs ((mkEdge w p q).tgt - (mkEdge w p q).src) (mkEdge w p q).num := by
  rw [mkEdge_num]
  by_cases hw : Even w.2
  · rw [mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw]
    exact Or.inl ⟨hw, hpq⟩
  · rw [mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw]
    exact Or.inr ⟨Int.not_even_iff_odd.1 hw, by rwa [neg_sub]⟩

/-- Changing an integer by one changes its parity. -/
private theorem even_add_ite_iff (n : ℤ) (c : Prop) [Decidable c] :
    Even (n + if c then 1 else -1) ↔ ¬ Even n := by
  split_ifs <;> simp [Int.even_add]

/-- A segment is the union of its two parts on either side of one of its points. -/
private theorem segment_eq_union_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {a b m : E}
    (hm : m ∈ segment ℝ a b) : segment ℝ a b = segment ℝ a m ∪ segment ℝ m b := by
  refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
  · rintro x hx
    rw [segment_eq_image_lineMap] at hm hx
    obtain ⟨s, hs, rfl⟩ := hm
    obtain ⟨t, ht, rfl⟩ := hx
    rcases le_total t s with hts | hst
    · left
      have h1 := image_segment ℝ (AffineMap.lineMap a b) (0 : ℝ) s
      rw [AffineMap.lineMap_apply_zero, segment_eq_Icc hs.1] at h1
      rw [← h1]
      exact Set.mem_image_of_mem _ ⟨ht.1, hts⟩
    · right
      have h1 := image_segment ℝ (AffineMap.lineMap a b) s (1 : ℝ)
      rw [AffineMap.lineMap_apply_one, segment_eq_Icc hs.2] at h1
      rw [← h1]
      exact Set.mem_image_of_mem _ ⟨hst, ht.2⟩
  · exact (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hm
  · exact (convex_segment a b).segment_subset hm (right_mem_segment ℝ a b)

/-- Six alternatives, grouped in pairs, in the order in which a cut zig-zag piece lists them. -/
private theorem or_or_or_iff_of_zig {a₁ a₂ b₁ b₂ c₁ c₂ : Prop} :
    (a₁ ∨ a₂) ∨ (b₁ ∨ b₂) ∨ (c₁ ∨ c₂) ↔ c₁ ∨ b₁ ∨ a₁ ∨ c₂ ∨ b₂ ∨ a₂ := by
  tauto

/-- Six alternatives, grouped in pairs, in the order in which a cut zag-zig piece lists them. -/
private theorem or_or_or_iff_of_zag {a₁ a₂ b₁ b₂ c₁ c₂ : Prop} :
    (a₁ ∨ a₂) ∨ (b₁ ∨ b₂) ∨ (c₁ ∨ c₂) ↔ a₁ ∨ b₁ ∨ c₁ ∨ a₂ ∨ b₂ ∨ c₂ := by
  tauto

/-- A map that separates three things identifies only equal members of their list. -/
private theorem eq_of_mem_of_apply_eq {α β : Type*} {f : α → β} {a b c : α} (hab : f a ≠ f b)
    (hac : f a ≠ f c) (hbc : f b ≠ f c) {e e' : α} (he : e ∈ [a, b, c]) (he' : e' ∈ [a, b, c])
    (h : f e = f e') : e = e' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd h hab
    | exact absurd h.symm hab
    | exact absurd h hac
    | exact absurd h.symm hac
    | exact absurd h hbc
    | exact absurd h.symm hbc

namespace Diagram

variable {S : Signature.{u}}

/-- The point of abscissa `c` on the straight line through `(x₀, a)` and `(x₁, b)` lies on the
segment between these two points when `c` lies between `x₀` and `x₁`. -/
private theorem hAt_mem_segment {x₀ x₁ c : ℝ} (h₀ : x₀ ≤ c) (h₁ : c ≤ x₁) (hx : x₀ < x₁)
    (a b : ℝ) : (c, hAt x₀ x₁ c a b) ∈ segment ℝ (x₀, a) (x₁, b) := by
  rw [mem_segment_iff_exists]
  have hpos : 0 < x₁ - x₀ := sub_pos.2 hx
  refine ⟨(c - x₀) / (x₁ - x₀), div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).2 (by linarith), ?_, ?_⟩
  · simp only
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  · simp only [hAt]
    ring

/-- The height of a line at the abscissa `c`, from its left end and its slope. -/
private theorem hAt_eq_add (x₀ x₁ c a b : ℝ) :
    hAt x₀ x₁ c a b = a + (b - a) / (x₁ - x₀) * (c - x₀) := by
  unfold hAt
  ring

/-- The height of a line at the abscissa `c`, from its right end and its slope. -/
private theorem hAt_eq_sub {x₀ x₁ : ℝ} (hx : x₀ < x₁) (c a b : ℝ) :
    hAt x₀ x₁ c a b = b - (b - a) / (x₁ - x₀) * (x₁ - c) := by
  unfold hAt
  have : x₁ - x₀ ≠ 0 := (sub_pos.2 hx).ne'
  field_simp
  ring

/-- Of two lines with the same left end, the one with the smaller slope is lower to the right
of that end. -/
private theorem hAt_lt_hAt_of_left {x₀ x₁ x₁' c a b b' : ℝ} (h₁ : x₀ < x₁) (h₁' : x₀ < x₁')
    (hc : x₀ < c) (hs : (b - a) * (x₁' - x₀) < (b' - a) * (x₁ - x₀)) :
    hAt x₀ x₁ c a b < hAt x₀ x₁' c a b' := by
  rw [hAt_eq_add, hAt_eq_add]
  have h2 : (b - a) / (x₁ - x₀) < (b' - a) / (x₁' - x₀) :=
    (div_lt_div_iff₀ (sub_pos.2 h₁) (sub_pos.2 h₁')).2 hs
  have h3 := mul_lt_mul_of_pos_right h2 (sub_pos.2 hc)
  linarith

/-- Of two lines with the same right end, the one with the larger slope is lower to the left
of that end. -/
private theorem hAt_lt_hAt_of_right {x₀ x₀' x₁ c a a' b : ℝ} (h₀ : x₀ < x₁) (h₀' : x₀' < x₁)
    (hc : c < x₁) (hs : (b - a') * (x₁ - x₀) < (b - a) * (x₁ - x₀')) :
    hAt x₀ x₁ c a b < hAt x₀' x₁ c a' b := by
  rw [hAt_eq_sub h₀, hAt_eq_sub h₀']
  have h2 : (b - a') / (x₁ - x₀') < (b - a) / (x₁ - x₀) :=
    (div_lt_div_iff₀ (sub_pos.2 h₀') (sub_pos.2 h₀)).2 hs
  have h3 := mul_lt_mul_of_pos_right h2 (sub_pos.2 hc)
  linarith

/-- A line that goes down stays below the height of its left end. -/
private theorem hAt_lt_left {x₀ x₁ c a b : ℝ} (hx : x₀ < x₁) (hc : x₀ < c) (hab : b < a) :
    hAt x₀ x₁ c a b < a := by
  rw [hAt_eq_add]
  have h2 : (b - a) / (x₁ - x₀) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.2 hx)
  have h3 := mul_neg_of_neg_of_pos h2 (sub_pos.2 hc)
  linarith

/-- A line that goes up stays above the height of its left end. -/
private theorem left_lt_hAt {x₀ x₁ c a b : ℝ} (hx : x₀ < x₁) (hc : x₀ < c) (hab : a < b) :
    a < hAt x₀ x₁ c a b := by
  rw [hAt_eq_add]
  have h2 : 0 < (b - a) / (x₁ - x₀) := div_pos (by linarith) (sub_pos.2 hx)
  have h3 := mul_pos h2 (sub_pos.2 hc)
  linarith

/-- A line that goes up stays below the height of its right end. -/
private theorem hAt_lt_right {x₀ x₁ c a b : ℝ} (hx : x₀ < x₁) (hc : c < x₁) (hab : a < b) :
    hAt x₀ x₁ c a b < b := by
  rw [hAt_eq_sub hx]
  have h2 : 0 < (b - a) / (x₁ - x₀) := div_pos (by linarith) (sub_pos.2 hx)
  have h3 := mul_pos h2 (sub_pos.2 hc)
  linarith

/-- A line that goes down stays above the height of its right end. -/
private theorem right_lt_hAt {x₀ x₁ c a b : ℝ} (hx : x₀ < x₁) (hc : c < x₁) (hab : b < a) :
    b < hAt x₀ x₁ c a b := by
  rw [hAt_eq_sub hx]
  have h2 : (b - a) / (x₁ - x₀) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.2 hx)
  have h3 := mul_neg_of_neg_of_pos h2 (sub_pos.2 hc)
  linarith

/-- The conditions on a zig-zag piece: the two points lie strictly between the sides, one of them
below the height `h` and the other above it. -/
def ZZOK (x₀ x₁ h : ℝ) (p q : ℝ × ℝ) : Prop :=
  x₀ < p.1 ∧ p.1 < x₁ ∧ x₀ < q.1 ∧ q.1 < x₁ ∧ ((p.2 < h ∧ h < q.2) ∨ (q.2 < h ∧ h < p.2))

/-- The middle edge of a zig-zag piece, between the points `p` and `q`.  When `q` is to the left
of `p`, or on the same vertical line below it, the edge runs against the wire and its winding
number is one more than that of the wire if `p` is below `q`, one less if `p` is above `q`. -/
noncomputable def zzMid (w : S.Obj × ℤ) (p q : ℝ × ℝ) : Edge S.Obj :=
  if q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2) then
    mkEdge (w.1, w.2 + (if p.2 < q.2 then 1 else -1)) q p
  else mkEdge w p q

/-- The end points of the middle edge of a zig-zag piece are its two points. -/
theorem zzMid_endsAt (w : S.Obj × ℤ) (p q r : ℝ × ℝ) :
    (zzMid w p q).EndsAt r ↔ p = r ∨ q = r := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB, mkEdge_endsAt_iff, or_comm]
  · rw [if_neg hB, mkEdge_endsAt_iff]

section Mid

variable (w : S.Obj × ℤ) (p q : ℝ × ℝ)

/-- The middle edge of a zig-zag piece carries the object variable of the wire. -/
theorem zzMid_obj : (zzMid w p q).obj = w.1 := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB, mkEdge_obj]
  · rw [if_neg hB, mkEdge_obj]

/-- The winding number of the middle edge of a zig-zag piece. -/
theorem zzMid_num :
    (zzMid w p q).num =
      if q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2) then w.2 + (if p.2 < q.2 then 1 else -1)
      else w.2 := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB, if_pos hB, mkEdge_num]
  · rw [if_neg hB, if_neg hB, mkEdge_num]

/-- The segment of the middle edge of a zig-zag piece is the segment between its two points. -/
theorem segment_zzMid : segment ℝ (zzMid w p q).src (zzMid w p q).tgt = segment ℝ p q := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB, segment_mkEdge, segment_symm]
  · rw [if_neg hB, segment_mkEdge]

variable {w}

/-- When the winding number of the wire is even, the middle edge starts at the first point. -/
theorem zzMid_src_of_even (hw : Even w.2) : (zzMid w p q).src = p := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    exact mkEdge_src_of_not_even _ _ _ (fun h => (even_add_ite_iff _ _).1 h hw)
  · rw [if_neg hB]
    exact mkEdge_src_of_even _ _ _ hw

/-- When the winding number of the wire is even, the middle edge ends at the second point. -/
theorem zzMid_tgt_of_even (hw : Even w.2) : (zzMid w p q).tgt = q := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    exact mkEdge_tgt_of_not_even _ _ _ (fun h => (even_add_ite_iff _ _).1 h hw)
  · rw [if_neg hB]
    exact mkEdge_tgt_of_even _ _ _ hw

/-- When the winding number of the wire is odd, the middle edge starts at the second point. -/
theorem zzMid_src_of_not_even (hw : ¬ Even w.2) : (zzMid w p q).src = q := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    exact mkEdge_src_of_even _ _ _ ((even_add_ite_iff _ _).2 hw)
  · rw [if_neg hB]
    exact mkEdge_src_of_not_even _ _ _ hw

/-- When the winding number of the wire is odd, the middle edge ends at the first point. -/
theorem zzMid_tgt_of_not_even (hw : ¬ Even w.2) : (zzMid w p q).tgt = p := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    exact mkEdge_tgt_of_even _ _ _ ((even_add_ite_iff _ _).2 hw)
  · rw [if_neg hB]
    exact mkEdge_tgt_of_not_even _ _ _ hw

variable (w) {p q}

/-- The two end points of the middle edge of a zig-zag piece are distinct. -/
theorem zzMid_src_ne_tgt (hpq : p ≠ q) : (zzMid w p q).src ≠ (zzMid w p q).tgt := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    exact mkEdge_src_ne_tgt _ _ _ hpq.symm
  · rw [if_neg hB]
    exact mkEdge_src_ne_tgt _ _ _ hpq

/-- The direction of the middle edge of a zig-zag piece agrees with its winding number. -/
theorem zzMid_runs (hpq : p.2 ≠ q.2) :
    Runs ((zzMid w p q).tgt - (zzMid w p q).src) (zzMid w p q).num := by
  unfold zzMid
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    apply mkEdge_runs_of_forward
    rcases hB with h | ⟨h1, h2⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨by simp [h1], by simpa using h2⟩
  · rw [if_neg hB]
    apply mkEdge_runs_of_forward
    obtain ⟨hB1, hB2⟩ := not_or.1 hB
    rcases lt_or_eq_of_le (not_lt.1 hB1) with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨by simp [h],
        by simpa using lt_of_le_of_ne (not_lt.1 fun h' => hB2 ⟨h.symm, h'⟩) hpq⟩

end Mid

section Laws

variable {x₀ x₁ h : ℝ} {p q : ℝ × ℝ}

/-- The two points of a zig-zag piece are at different heights. -/
theorem ZZOK.snd_ne (hz : ZZOK x₀ x₁ h p q) : p.2 ≠ q.2 := by
  rcases hz.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (h1.trans h2).ne
  · exact (h1.trans h2).ne'

/-- The two points of a zig-zag piece are distinct. -/
theorem ZZOK.ne (hz : ZZOK x₀ x₁ h p q) : p ≠ q := fun e => hz.snd_ne (congrArg Prod.snd e)

/-- The turn of a zig-zag piece at its first point, for a wire directed from left to right. -/
private theorem zz_turn_left_mid (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    Turn (p - (x₀, h)) w.2 (q - p) (zzMid w p q).num := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have e : cross (p - (x₀, h)) (q - p) = (p.1 - x₀) * (q.2 - h) + (h - p.2) * (q.1 - x₀) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [zzMid_num]
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    by_cases hs : p.2 < q.2
    · rw [if_pos hs]
      have h6 : p.2 < h ∧ h < q.2 := by
        rcases h5 with h5 | h5
        · exact h5
        · exact absurd (h5.1.trans h5.2) (not_lt.2 hs.le)
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [e]
      exact add_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h6.2))
        (mul_pos (sub_pos.2 h6.1) (sub_pos.2 h3))
    · rw [if_neg hs]
      have h6 : q.2 < h ∧ h < p.2 := by
        rcases h5 with h5 | h5
        · exact absurd (h5.1.trans h5.2) hs
        · exact h5
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [e]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 h6.1))
        (mul_neg_of_neg_of_pos (sub_neg.2 h6.2) (sub_pos.2 h3))
  · rw [if_neg hB]
    exact Or.inl rfl

/-- The turn of a zig-zag piece at its second point, for a wire directed from left to right. -/
private theorem zz_turn_mid_right (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    Turn (q - p) (zzMid w p q).num ((x₁, h) - q) w.2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have e : cross (q - p) ((x₁, h) - q) =
      -((x₁ - p.1) * (q.2 - h) + (x₁ - q.1) * (h - p.2)) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [zzMid_num]
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    by_cases hs : p.2 < q.2
    · rw [if_pos hs]
      have h6 : p.2 < h ∧ h < q.2 := by
        rcases h5 with h5 | h5
        · exact h5
        · exact absurd (h5.1.trans h5.2) (not_lt.2 hs.le)
      refine Or.inr (Or.inr ⟨by ring, ?_⟩)
      rw [e, neg_lt_zero]
      exact add_pos (mul_pos (sub_pos.2 h2) (sub_pos.2 h6.2))
        (mul_pos (sub_pos.2 h4) (sub_pos.2 h6.1))
    · rw [if_neg hs]
      have h6 : q.2 < h ∧ h < p.2 := by
        rcases h5 with h5 | h5
        · exact absurd (h5.1.trans h5.2) hs
        · exact h5
      refine Or.inr (Or.inl ⟨by ring, ?_⟩)
      rw [e, neg_pos]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.2 h2) (sub_neg.2 h6.1))
        (mul_neg_of_pos_of_neg (sub_pos.2 h4) (sub_neg.2 h6.2))
  · rw [if_neg hB]
    exact Or.inl rfl

/-- The turn of a zig-zag piece at its second point, for a wire directed from right to left. -/
private theorem zz_turn_right_mid (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    Turn (q - (x₁, h)) w.2 (p - q) (zzMid w p q).num := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have e : cross (q - (x₁, h)) (p - q) = (x₁ - q.1) * (h - p.2) + (q.2 - h) * (x₁ - p.1) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [zzMid_num]
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    by_cases hs : p.2 < q.2
    · rw [if_pos hs]
      have h6 : p.2 < h ∧ h < q.2 := by
        rcases h5 with h5 | h5
        · exact h5
        · exact absurd (h5.1.trans h5.2) (not_lt.2 hs.le)
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [e]
      exact add_pos (mul_pos (sub_pos.2 h4) (sub_pos.2 h6.1))
        (mul_pos (sub_pos.2 h6.2) (sub_pos.2 h2))
    · rw [if_neg hs]
      have h6 : q.2 < h ∧ h < p.2 := by
        rcases h5 with h5 | h5
        · exact absurd (h5.1.trans h5.2) hs
        · exact h5
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [e]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.2 h4) (sub_neg.2 h6.2))
        (mul_neg_of_neg_of_pos (sub_neg.2 h6.1) (sub_pos.2 h2))
  · rw [if_neg hB]
    exact Or.inl rfl

/-- The turn of a zig-zag piece at its first point, for a wire directed from right to left. -/
private theorem zz_turn_mid_left (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    Turn (p - q) (zzMid w p q).num ((x₀, h) - p) w.2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have e : cross (p - q) ((x₀, h) - p) =
      -((p.1 - x₀) * (q.2 - h) + (h - p.2) * (q.1 - x₀)) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [zzMid_num]
  by_cases hB : q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)
  · rw [if_pos hB]
    by_cases hs : p.2 < q.2
    · rw [if_pos hs]
      have h6 : p.2 < h ∧ h < q.2 := by
        rcases h5 with h5 | h5
        · exact h5
        · exact absurd (h5.1.trans h5.2) (not_lt.2 hs.le)
      refine Or.inr (Or.inr ⟨by ring, ?_⟩)
      rw [e, neg_lt_zero]
      exact add_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h6.2))
        (mul_pos (sub_pos.2 h6.1) (sub_pos.2 h3))
    · rw [if_neg hs]
      have h6 : q.2 < h ∧ h < p.2 := by
        rcases h5 with h5 | h5
        · exact absurd (h5.1.trans h5.2) hs
        · exact h5
      refine Or.inr (Or.inl ⟨by ring, ?_⟩)
      rw [e, neg_pos]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 h6.1))
        (mul_neg_of_neg_of_pos (sub_neg.2 h6.2) (sub_pos.2 h3))
  · rw [if_neg hB]
    exact Or.inl rfl

/-- The signed areas that make a zig-zag piece planar: the second point and the output lie on
one side of the first edge, and the output lies on the other side of the middle edge. -/
private theorem zz_orient (hz : ZZOK x₀ x₁ h p q) :
    (0 < orient (x₀, h) p q ∧ 0 < orient (x₀, h) p (x₁, h) ∧ orient p q (x₁, h) < 0) ∨
      (orient (x₀, h) p q < 0 ∧ orient (x₀, h) p (x₁, h) < 0 ∧ 0 < orient p q (x₁, h)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have e1 : orient (x₀, h) p q = (p.1 - x₀) * (q.2 - h) + (h - p.2) * (q.1 - x₀) := by
    simp only [orient]
    ring
  have e2 : orient (x₀, h) p (x₁, h) = (h - p.2) * (x₁ - x₀) := by
    simp only [orient]
    ring
  have e3 : orient p q (x₁, h) = -((x₁ - p.1) * (q.2 - h) + (x₁ - q.1) * (h - p.2)) := by
    simp only [orient]
    ring
  rw [e1, e2, e3]
  have hx : 0 < x₁ - x₀ := by linarith
  rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · refine Or.inl ⟨?_, mul_pos (sub_pos.2 h5) hx, ?_⟩
    · exact add_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h6)) (mul_pos (sub_pos.2 h5) (sub_pos.2 h3))
    · rw [neg_lt_zero]
      exact add_pos (mul_pos (sub_pos.2 h2) (sub_pos.2 h6)) (mul_pos (sub_pos.2 h4) (sub_pos.2 h5))
  · refine Or.inr ⟨?_, mul_neg_of_neg_of_pos (sub_neg.2 h6) hx, ?_⟩
    · exact add_neg (mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 h5))
        (mul_neg_of_neg_of_pos (sub_neg.2 h6) (sub_pos.2 h3))
    · rw [neg_pos]
      exact add_neg (mul_neg_of_pos_of_neg (sub_pos.2 h2) (sub_neg.2 h5))
        (mul_neg_of_pos_of_neg (sub_pos.2 h4) (sub_neg.2 h6))

/-- An end point of an edge of a zig-zag piece is the input, one of the two points, or the
output. -/
private theorem zz_endsAt (w : S.Obj × ℤ) {e : Edge S.Obj}
    (he : e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)]) {r : ℝ × ℝ}
    (hr : e.EndsAt r) : r = (x₀, h) ∨ r = p ∨ r = q ∨ r = (x₁, h) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases (mkEdge_endsAt_iff _ _ _).1 hr with hr | hr
    · exact Or.inl hr.symm
    · exact Or.inr (Or.inl hr.symm)
  · rcases (zzMid_endsAt _ _ _ _).1 hr with hr | hr
    · exact Or.inr (Or.inl hr.symm)
    · exact Or.inr (Or.inr (Or.inl hr.symm))
  · rcases (mkEdge_endsAt_iff _ _ _).1 hr with hr | hr
    · exact Or.inr (Or.inr (Or.inl hr.symm))
    · exact Or.inr (Or.inr (Or.inr hr.symm))

/-- The three edges of a zig-zag piece are distinct. -/
private theorem zz_nodup (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)].Nodup := by
  have hl : (mkEdge w (x₀, h) p).EndsAt (x₀, h) := (mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl)
  have hr : (mkEdge w q (x₁, h)).EndsAt (x₁, h) := (mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl)
  have hx := hz.1.trans hz.2.1
  have h12 : mkEdge w (x₀, h) p ≠ zzMid w p q := by
    intro e
    rw [e] at hl
    rcases (zzMid_endsAt _ _ _ _).1 hl with e' | e'
    · exact hz.1.ne' (congrArg Prod.fst e')
    · exact hz.2.2.1.ne' (congrArg Prod.fst e')
  have h13 : mkEdge w (x₀, h) p ≠ mkEdge w q (x₁, h) := by
    intro e
    rw [e] at hl
    rcases (mkEdge_endsAt_iff _ _ _).1 hl with e' | e'
    · exact hz.2.2.1.ne' (congrArg Prod.fst e')
    · exact hx.ne' (congrArg Prod.fst e')
  have h23 : zzMid w p q ≠ mkEdge w q (x₁, h) := by
    intro e
    rw [← e] at hr
    rcases (zzMid_endsAt _ _ _ _).1 hr with e' | e'
    · exact hz.2.1.ne (congrArg Prod.fst e')
    · exact hz.2.2.2.1.ne (congrArg Prod.fst e')
  simp [h12, h13, h23]

/-- The two end points of an edge of a zig-zag piece are distinct. -/
private theorem zz_edge_ne (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], e.src ≠ e.tgt := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact mkEdge_src_ne_tgt _ _ _ fun e => hz.1.ne (congrArg Prod.fst e)
  · exact zzMid_src_ne_tgt w hz.ne
  · exact mkEdge_src_ne_tgt _ _ _ fun e => hz.2.2.2.1.ne (congrArg Prod.fst e)

/-- The direction of every edge of a zig-zag piece agrees with its winding number. -/
private theorem zz_edge_runs (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)],
      Runs (e.tgt - e.src) e.num := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact mkEdge_runs _ _ _ hz.1
  · exact zzMid_runs w hz.snd_ne
  · exact mkEdge_runs _ _ _ hz.2.2.2.1

/-- The end points of the edges of a zig-zag piece lie in its rectangle. -/
private theorem zz_edge_mem (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], ∀ r, e.EndsAt r →
      x₀ ≤ r.1 ∧ r.1 ≤ x₁ ∧ min h (min p.2 q.2) - 1 < r.2 ∧ r.2 < max h (max p.2 q.2) + 1 := by
  intro e he r hr
  obtain ⟨h1, h2, h3, h4, -⟩ := hz
  have m1 := min_le_left h (min p.2 q.2)
  have m2 := (min_le_right h (min p.2 q.2)).trans (min_le_left p.2 q.2)
  have m3 := (min_le_right h (min p.2 q.2)).trans (min_le_right p.2 q.2)
  have M1 := le_max_left h (max p.2 q.2)
  have M2 := (le_max_left p.2 q.2).trans (le_max_right h (max p.2 q.2))
  have M3 := (le_max_right p.2 q.2).trans (le_max_right h (max p.2 q.2))
  rcases zz_endsAt w he hr with hr | hr | hr | hr <;> rw [hr]
  · exact ⟨le_refl _, (h1.trans h2).le, by simp only; linarith, by simp only; linarith⟩
  · exact ⟨h1.le, h2.le, by linarith, by linarith⟩
  · exact ⟨h3.le, h4.le, by linarith, by linarith⟩
  · exact ⟨(h1.trans h2).le, le_refl _, by simp only; linarith, by simp only; linarith⟩

/-- Distinct edges of a zig-zag piece meet only in common end points. -/
private theorem zz_planar (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)],
      ∀ e' ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], e ≠ e' →
        ∀ r ∈ segment ℝ e.src e.tgt, r ∈ segment ℝ e'.src e'.tgt → e.EndsAt r ∧ e'.EndsAt r := by
  intro e he e' he' hne r hr hr'
  have ho := zz_orient hz
  have ho1 : orient (x₀, h) p q ≠ 0 := by
    rcases ho with ho | ho
    · exact ho.1.ne'
    · exact ho.1.ne
  have ho2 : orient p q (x₁, h) ≠ 0 := by
    rcases ho with ho | ho
    · exact ho.2.2.ne
    · exact ho.2.2.ne'
  have ho3 : 0 < orient (x₀, h) p q * orient (x₀, h) p (x₁, h) := by
    rcases ho with ho | ho
    · exact mul_pos ho.1 ho.2.1
    · exact mul_pos_of_neg_of_neg ho.1 ho.2.1
  have key12 : ∀ r, r ∈ segment ℝ (x₀, h) p → r ∈ segment ℝ p q →
      ((x₀, h) = r ∨ p = r) ∧ (p = r ∨ q = r) := fun r hr hr' =>
    segments_meet_only_at_ends (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ho1⟩))) hr hr'
  have key23 : ∀ r, r ∈ segment ℝ p q → r ∈ segment ℝ q (x₁, h) →
      (p = r ∨ q = r) ∧ (q = r ∨ (x₁, h) = r) := fun r hr hr' =>
    segments_meet_only_at_ends (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ho2⟩))) hr hr'
  have key13 : ∀ r, r ∈ segment ℝ (x₀, h) p → r ∈ segment ℝ q (x₁, h) →
      ((x₀, h) = r ∨ p = r) ∧ (q = r ∨ (x₁, h) = r) := fun r hr hr' =>
    segments_meet_only_at_ends (Or.inl ho3) hr hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [segment_mkEdge] at hr
    rw [segment_zzMid] at hr'
    have := key12 r hr hr'
    exact ⟨(mkEdge_endsAt_iff _ _ _).2 this.1, (zzMid_endsAt _ _ _ _).2 this.2⟩
  · rw [segment_mkEdge] at hr hr'
    have := key13 r hr hr'
    exact ⟨(mkEdge_endsAt_iff _ _ _).2 this.1, (mkEdge_endsAt_iff _ _ _).2 this.2⟩
  · rw [segment_zzMid] at hr
    rw [segment_mkEdge] at hr'
    have := key12 r hr' hr
    exact ⟨(zzMid_endsAt _ _ _ _).2 this.2, (mkEdge_endsAt_iff _ _ _).2 this.1⟩
  · exact absurd rfl hne
  · rw [segment_zzMid] at hr
    rw [segment_mkEdge] at hr'
    have := key23 r hr hr'
    exact ⟨(zzMid_endsAt _ _ _ _).2 this.1, (mkEdge_endsAt_iff _ _ _).2 this.2⟩
  · rw [segment_mkEdge] at hr hr'
    have := key13 r hr' hr
    exact ⟨(mkEdge_endsAt_iff _ _ _).2 this.2, (mkEdge_endsAt_iff _ _ _).2 this.1⟩
  · rw [segment_mkEdge] at hr
    rw [segment_zzMid] at hr'
    have := key23 r hr' hr
    exact ⟨(mkEdge_endsAt_iff _ _ _).2 this.2, (zzMid_endsAt _ _ _ _).2 this.1⟩
  · exact absurd rfl hne

/-- At each of its two points a zig-zag piece continues with the next edge of the wire, and the
winding number changes as the turn requires. -/
private theorem zz_joint_tgt (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], x₀ < e.tgt.1 → e.tgt.1 < x₁ →
      ∃ e' ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)],
        e'.src = e.tgt ∧ e'.obj = e.obj ∧ Turn (e.tgt - e.src) e.num (e'.tgt - e'.src) e'.num := by
  intro e he h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  by_cases hw : Even w.2
  · rcases he with rfl | rfl | rfl
    · refine ⟨zzMid w p q, by simp, ?_, ?_, ?_⟩
      · rw [zzMid_src_of_even p q hw, mkEdge_tgt_of_even _ _ _ hw]
      · rw [zzMid_obj, mkEdge_obj]
      · rw [mkEdge_tgt_of_even _ _ _ hw, mkEdge_src_of_even _ _ _ hw, zzMid_tgt_of_even p q hw,
          zzMid_src_of_even p q hw, mkEdge_num]
        exact zz_turn_left_mid hz w
    · refine ⟨mkEdge w q (x₁, h), by simp, ?_, ?_, ?_⟩
      · rw [zzMid_tgt_of_even p q hw, mkEdge_src_of_even _ _ _ hw]
      · rw [zzMid_obj, mkEdge_obj]
      · rw [mkEdge_tgt_of_even _ _ _ hw, mkEdge_src_of_even _ _ _ hw, zzMid_tgt_of_even p q hw,
          zzMid_src_of_even p q hw, mkEdge_num]
        exact zz_turn_mid_right hz w
    · rw [mkEdge_tgt_of_even _ _ _ hw] at h2
      exact absurd h2 (lt_irrefl _)
  · rcases he with rfl | rfl | rfl
    · rw [mkEdge_tgt_of_not_even _ _ _ hw] at h1
      exact absurd h1 (lt_irrefl _)
    · refine ⟨mkEdge w (x₀, h) p, by simp, ?_, ?_, ?_⟩
      · rw [zzMid_tgt_of_not_even p q hw, mkEdge_src_of_not_even _ _ _ hw]
      · rw [zzMid_obj, mkEdge_obj]
      · rw [mkEdge_tgt_of_not_even _ _ _ hw, mkEdge_src_of_not_even _ _ _ hw,
          zzMid_tgt_of_not_even p q hw, zzMid_src_of_not_even p q hw, mkEdge_num]
        exact zz_turn_mid_left hz w
    · refine ⟨zzMid w p q, by simp, ?_, ?_, ?_⟩
      · rw [zzMid_src_of_not_even p q hw, mkEdge_tgt_of_not_even _ _ _ hw]
      · rw [zzMid_obj, mkEdge_obj]
      · rw [mkEdge_tgt_of_not_even _ _ _ hw, mkEdge_src_of_not_even _ _ _ hw,
          zzMid_tgt_of_not_even p q hw, zzMid_src_of_not_even p q hw, mkEdge_num]
        exact zz_turn_right_mid hz w

/-- At each of its two points a zig-zag piece has an edge arriving. -/
private theorem zz_joint_src (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], x₀ < e.src.1 → e.src.1 < x₁ →
      ∃ e' ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], e'.tgt = e.src := by
  intro e he h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  by_cases hw : Even w.2
  · rcases he with rfl | rfl | rfl
    · rw [mkEdge_src_of_even _ _ _ hw] at h1
      exact absurd h1 (lt_irrefl _)
    · exact ⟨mkEdge w (x₀, h) p, by simp,
        by rw [zzMid_src_of_even p q hw, mkEdge_tgt_of_even _ _ _ hw]⟩
    · exact ⟨zzMid w p q, by simp,
        by rw [zzMid_tgt_of_even p q hw, mkEdge_src_of_even _ _ _ hw]⟩
  · rcases he with rfl | rfl | rfl
    · exact ⟨zzMid w p q, by simp,
        by rw [zzMid_tgt_of_not_even p q hw, mkEdge_src_of_not_even _ _ _ hw]⟩
    · exact ⟨mkEdge w q (x₁, h), by simp,
        by rw [zzMid_src_of_not_even p q hw, mkEdge_tgt_of_not_even _ _ _ hw]⟩
    · rw [mkEdge_src_of_not_even _ _ _ hw] at h2
      exact absurd h2 (lt_irrefl _)

/-- Two edges of a zig-zag piece with the same target are equal. -/
private theorem zz_tgt_inj (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)],
      ∀ e' ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], e.tgt = e'.tgt → e = e' := by
  intro e he e' he' htt
  by_cases hw : Even w.2
  · refine eq_of_mem_of_apply_eq (f := Edge.tgt) ?_ ?_ ?_ he he' htt
    · rw [mkEdge_tgt_of_even _ _ _ hw, zzMid_tgt_of_even p q hw]
      exact hz.ne
    · rw [mkEdge_tgt_of_even _ _ _ hw, mkEdge_tgt_of_even _ _ _ hw]
      exact fun e => hz.2.1.ne (congrArg Prod.fst e)
    · rw [zzMid_tgt_of_even p q hw, mkEdge_tgt_of_even _ _ _ hw]
      exact fun e => hz.2.2.2.1.ne (congrArg Prod.fst e)
  · refine eq_of_mem_of_apply_eq (f := Edge.tgt) ?_ ?_ ?_ he he' htt
    · rw [mkEdge_tgt_of_not_even _ _ _ hw, zzMid_tgt_of_not_even p q hw]
      exact fun e => hz.1.ne (congrArg Prod.fst e)
    · rw [mkEdge_tgt_of_not_even _ _ _ hw, mkEdge_tgt_of_not_even _ _ _ hw]
      exact fun e => hz.2.2.1.ne (congrArg Prod.fst e)
    · rw [zzMid_tgt_of_not_even p q hw, mkEdge_tgt_of_not_even _ _ _ hw]
      exact hz.ne

/-- Two edges of a zig-zag piece with the same source are equal. -/
private theorem zz_src_inj (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)],
      ∀ e' ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], e.src = e'.src → e = e' := by
  intro e he e' he' hss
  by_cases hw : Even w.2
  · refine eq_of_mem_of_apply_eq (f := Edge.src) ?_ ?_ ?_ he he' hss
    · rw [mkEdge_src_of_even _ _ _ hw, zzMid_src_of_even p q hw]
      exact fun e => hz.1.ne (congrArg Prod.fst e)
    · rw [mkEdge_src_of_even _ _ _ hw, mkEdge_src_of_even _ _ _ hw]
      exact fun e => hz.2.2.1.ne (congrArg Prod.fst e)
    · rw [zzMid_src_of_even p q hw, mkEdge_src_of_even _ _ _ hw]
      exact hz.ne
  · refine eq_of_mem_of_apply_eq (f := Edge.src) ?_ ?_ ?_ he he' hss
    · rw [mkEdge_src_of_not_even _ _ _ hw, zzMid_src_of_not_even p q hw]
      exact hz.ne
    · rw [mkEdge_src_of_not_even _ _ _ hw, mkEdge_src_of_not_even _ _ _ hw]
      exact fun e => hz.2.1.ne (congrArg Prod.fst e)
    · rw [zzMid_src_of_not_even p q hw, mkEdge_src_of_not_even _ _ _ hw]
      exact fun e => hz.2.2.2.1.ne (congrArg Prod.fst e)

/-- Two consecutive edges of a zig-zag piece meet strictly between the sides. -/
private theorem zz_joint_mem (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)],
      ∀ e' ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], e.tgt = e'.src →
        x₀ < e.tgt.1 ∧ e.tgt.1 < x₁ := by
  intro e he e' he' h1
  have hx := hz.1.trans hz.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
  by_cases hw : Even w.2
  · rcases he with rfl | rfl | rfl
    · rw [mkEdge_tgt_of_even _ _ _ hw]
      exact ⟨hz.1, hz.2.1⟩
    · rw [zzMid_tgt_of_even p q hw]
      exact ⟨hz.2.2.1, hz.2.2.2.1⟩
    · exfalso
      rw [mkEdge_tgt_of_even _ _ _ hw] at h1
      rcases he' with rfl | rfl | rfl
      · rw [mkEdge_src_of_even _ _ _ hw] at h1
        exact hx.ne' (congrArg Prod.fst h1)
      · rw [zzMid_src_of_even p q hw] at h1
        exact hz.2.1.ne' (congrArg Prod.fst h1)
      · rw [mkEdge_src_of_even _ _ _ hw] at h1
        exact hz.2.2.2.1.ne' (congrArg Prod.fst h1)
  · rcases he with rfl | rfl | rfl
    · exfalso
      rw [mkEdge_tgt_of_not_even _ _ _ hw] at h1
      rcases he' with rfl | rfl | rfl
      · rw [mkEdge_src_of_not_even _ _ _ hw] at h1
        exact hz.1.ne (congrArg Prod.fst h1)
      · rw [zzMid_src_of_not_even p q hw] at h1
        exact hz.2.2.1.ne (congrArg Prod.fst h1)
      · rw [mkEdge_src_of_not_even _ _ _ hw] at h1
        exact hx.ne (congrArg Prod.fst h1)
    · rw [zzMid_tgt_of_not_even p q hw]
      exact ⟨hz.1, hz.2.1⟩
    · rw [mkEdge_tgt_of_not_even _ _ _ hw]
      exact ⟨hz.2.2.1, hz.2.2.2.1⟩

/-- An end point on the left side of an edge of a zig-zag piece is the input, and the edge is
not vertical. -/
private theorem zz_edge_ins (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], ∀ r, e.EndsAt r → r.1 = x₀ →
      (r.2, e.label) ∈ [(h, w)] ∧ e.src.1 ≠ e.tgt.1 := by
  intro e he r hr hr1
  have hx := hz.1.trans hz.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases (mkEdge_endsAt_iff _ _ _).1 hr with hr | hr
    · rw [← hr, mkEdge_label]
      exact ⟨List.mem_singleton_self _, mkEdge_src_fst_ne_tgt_fst _ _ _ hz.1.ne⟩
    · rw [← hr] at hr1
      exact absurd hr1 hz.1.ne'
  · rcases (zzMid_endsAt _ _ _ _).1 hr with hr | hr
    · rw [← hr] at hr1
      exact absurd hr1 hz.1.ne'
    · rw [← hr] at hr1
      exact absurd hr1 hz.2.2.1.ne'
  · rcases (mkEdge_endsAt_iff _ _ _).1 hr with hr | hr
    · rw [← hr] at hr1
      exact absurd hr1 hz.2.2.1.ne'
    · rw [← hr] at hr1
      exact absurd hr1 hx.ne'

/-- An end point on the right side of an edge of a zig-zag piece is the output, and the edge is
not vertical. -/
private theorem zz_edge_outs (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ) :
    ∀ e ∈ [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)], ∀ r, e.EndsAt r → r.1 = x₁ →
      (r.2, e.label) ∈ [(h, w)] ∧ e.src.1 ≠ e.tgt.1 := by
  intro e he r hr hr1
  have hx := hz.1.trans hz.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases (mkEdge_endsAt_iff _ _ _).1 hr with hr | hr
    · rw [← hr] at hr1
      exact absurd hr1 hx.ne
    · rw [← hr] at hr1
      exact absurd hr1 hz.2.1.ne
  · rcases (zzMid_endsAt _ _ _ _).1 hr with hr | hr
    · rw [← hr] at hr1
      exact absurd hr1 hz.2.1.ne
    · rw [← hr] at hr1
      exact absurd hr1 hz.2.2.2.1.ne
  · rcases (mkEdge_endsAt_iff _ _ _).1 hr with hr | hr
    · rw [← hr] at hr1
      exact absurd hr1 hz.2.2.2.1.ne
    · rw [← hr, mkEdge_label]
      exact ⟨List.mem_singleton_self _, mkEdge_src_fst_ne_tgt_fst _ _ _ hz.2.2.2.1.ne⟩

end Laws

/-- The zig-zag piece, when the conditions `ZZOK` hold: one wire with label `w` from the height
`h` on the left side through the points `p` and `q` to the height `h` on the right side. -/
noncomputable def zzD (x₀ x₁ : ℝ) (w : S.Obj × ℤ) (h : ℝ) (p q : ℝ × ℝ)
    (hz : ZZOK x₀ x₁ h p q) : Diagram S where
  left := x₀
  right := x₁
  bottom := min h (min p.2 q.2) - 1
  top := max h (max p.2 q.2) + 1
  edges := [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)]
  boxes := []
  ins := [(h, w)]
  outs := [(h, w)]
  left_lt_right := hz.1.trans hz.2.1
  bottom_lt_top := by
    have h1 := min_le_left h (min p.2 q.2)
    have h2 := le_max_left h (max p.2 q.2)
    linarith
  edges_nodup := zz_nodup hz w
  boxes_nodup := List.nodup_nil
  edge_ne := zz_edge_ne hz w
  edge_runs := zz_edge_runs hz w
  edge_mem := zz_edge_mem hz w
  box_mem := by simp
  planar := zz_planar hz w
  box_planar := by simp
  joint_tgt := fun e he h1 h2 _ => zz_joint_tgt hz w e he h1 h2
  joint_src := fun e he h1 h2 _ => zz_joint_src w e he h1 h2
  tgt_inj := fun e he e' he' h1 _ => zz_tgt_inj hz w e he e' he' h1
  src_inj := fun e he e' he' h1 _ => zz_src_inj hz w e he e' he' h1
  joint_mem := zz_joint_mem hz w
  ins_sorted := List.pairwise_singleton _ _
  outs_sorted := List.pairwise_singleton _ _
  ins_edge := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_cons_self, (mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl), mkEdge_label _ _ _⟩
  outs_edge := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨mkEdge w q (x₁, h), by simp, (mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl),
      mkEdge_label _ _ _⟩
  edge_ins := zz_edge_ins hz w
  edge_outs := zz_edge_outs hz w
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

open Classical in
/-- The zig-zag piece. -/
noncomputable def zz (x₀ x₁ : ℝ) (w : S.Obj × ℤ) (h : ℝ) (p q : ℝ × ℝ) : Diagram S :=
  if hz : ZZOK x₀ x₁ h p q then zzD x₀ x₁ w h p q hz else emptyD S 0 1 zero_lt_one

section Data

variable {x₀ x₁ h c : ℝ} {w : S.Obj × ℤ} {p q : ℝ × ℝ}

/-- The zig-zag piece is the explicit diagram when its conditions hold. -/
theorem zz_eq (hz : ZZOK x₀ x₁ h p q) :
    (zz x₀ x₁ w h p q : Diagram S) = zzD x₀ x₁ w h p q hz :=
  dif_pos hz

/-- The left side of a zig-zag piece. -/
theorem zz_left (hz : ZZOK x₀ x₁ h p q) : (zz x₀ x₁ w h p q : Diagram S).left = x₀ := by
  rw [zz_eq hz]
  rfl

/-- The right side of a zig-zag piece. -/
theorem zz_right (hz : ZZOK x₀ x₁ h p q) : (zz x₀ x₁ w h p q : Diagram S).right = x₁ := by
  rw [zz_eq hz]
  rfl

/-- The three edges of a zig-zag piece. -/
theorem zz_edges (hz : ZZOK x₀ x₁ h p q) :
    (zz x₀ x₁ w h p q : Diagram S).edges =
      [mkEdge w (x₀, h) p, zzMid w p q, mkEdge w q (x₁, h)] := by
  rw [zz_eq hz]
  rfl

/-- A zig-zag piece has no box. -/
theorem zz_boxes (hz : ZZOK x₀ x₁ h p q) : (zz x₀ x₁ w h p q : Diagram S).boxes = [] := by
  rw [zz_eq hz]
  rfl

/-- The input of a zig-zag piece. -/
theorem zz_ins (hz : ZZOK x₀ x₁ h p q) : (zz x₀ x₁ w h p q : Diagram S).ins = [(h, w)] := by
  rw [zz_eq hz]
  rfl

/-- The output of a zig-zag piece. -/
theorem zz_outs (hz : ZZOK x₀ x₁ h p q) : (zz x₀ x₁ w h p q : Diagram S).outs = [(h, w)] := by
  rw [zz_eq hz]
  rfl

/-- The heights at which the vertical line `x = c` between `q` and `p` meets the three edges of a
zig-zag piece that turns back twice, from top to bottom when `p` is below `q`. -/
noncomputable def zzCut (x₀ x₁ c h : ℝ) (p q : ℝ × ℝ) : ℕ → ℝ := fun i =>
  if i = 0 then hAt q.1 x₁ c q.2 h else if i = 1 then hAt q.1 p.1 c q.2 p.2
  else hAt x₀ p.1 c h p.2

/-- A zig-zag piece that turns back twice, first down at `p` and then up at `q`, cut between
the two turning points: a cup above a wire, followed by a wire above a cap. -/
theorem zz_cut_zig (hz : ZZOK x₀ x₁ h p q) (hp : p.2 < h) (hc₀ : q.1 < c) (hc₁ : c < p.1) :
    (zz x₀ x₁ w h p q : Diagram S).SamePicture
      ((tslab x₀ q.1 c [] (.gen (.cup w)) [w] (fun _ => h) (zzCut x₀ x₁ c h p q) q.2).comp
        (tslab c p.1 x₁ [w] (.gen (.cap w)) [] (zzCut x₀ x₁ c h p q) (fun _ => h) p.2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hz
  have hq : h < q.2 := by
    rcases h5 with h5 | h5
    · exact h5.2
    · exact absurd (h5.2.trans hp) (lt_irrefl _)
  have c0 : zzCut x₀ x₁ c h p q 0 = hAt q.1 x₁ c q.2 h := rfl
  have c1 : zzCut x₀ x₁ c h p q 1 = hAt q.1 p.1 c q.2 p.2 := rfl
  have c2 : zzCut x₀ x₁ c h p q 2 = hAt x₀ p.1 c h p.2 := rfl
  have hqp : q.1 < p.1 := hc₀.trans hc₁
  have h21 : zzCut x₀ x₁ c h p q 2 < zzCut x₀ x₁ c h p q 1 := by
    rw [c1, c2]
    refine hAt_lt_hAt_of_right h1 hqp hc₁ ?_
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 h3), mul_pos (sub_pos.2 hq) (sub_pos.2 h1)]
  have h10 : zzCut x₀ x₁ c h p q 1 < zzCut x₀ x₁ c h p q 0 := by
    rw [c0, c1]
    refine hAt_lt_hAt_of_left hqp h4 hc₀ ?_
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 h4), mul_pos (sub_pos.2 hq) (sub_pos.2 h2)]
  have h2h : zzCut x₀ x₁ c h p q 2 < h := by
    rw [c2]
    exact hAt_lt_left h1 (h3.trans hc₀) hp
  have hh0 : h < zzCut x₀ x₁ c h p q 0 := by
    rw [c0]
    exact right_lt_hAt h4 (hc₁.trans h2) hq
  have hA : TSlabOK x₀ q.1 c [] (.gen (.cup w) : Kind S) [w] (fun _ => h)
      (zzCut x₀ x₁ c h p q) q.2 := by
    refine ⟨h3, hc₀, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      have hj' : j < 1 := hj
      omega
    · intro i j hij hj
      have hj' : j < 3 := hj
      have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h10
      · exact h21.trans h10
      · exact h21
    · intro i hi
      exact absurd hi (by simp)
    · intro i hi
      have hi' : i = 0 := by simpa using hi
      subst hi'
      change h * (c - q.1) + zzCut x₀ x₁ c h p q 2 * (q.1 - x₀) < q.2 * (c - x₀)
      nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hc₀),
        mul_pos (sub_pos.2 (h2h.trans hq)) (sub_pos.2 h3)]
  have hB : TSlabOK c p.1 x₁ [w] (.gen (.cap w) : Kind S) [] (zzCut x₀ x₁ c h p q)
      (fun _ => h) p.2 := by
    refine ⟨hc₁, h2, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      have hj' : j < 3 := hj
      have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h10
      · exact h21.trans h10
      · exact h21
    · intro i j hij hj
      have hj' : j < 1 := hj
      omega
    · intro i hi
      have hi' : i = 0 := by simpa using hi
      subst hi'
      change p.2 * (x₁ - c) < zzCut x₀ x₁ c h p q 0 * (x₁ - p.1) + h * (p.1 - c)
      nlinarith [mul_pos (sub_pos.2 (hp.trans hh0)) (sub_pos.2 h2),
        mul_pos (sub_pos.2 hp) (sub_pos.2 hc₁)]
    · intro i hi
      exact absurd hi (by simp)
  have e1 := tslab_right hA
  have e2 := tslab_left hB
  have e3 : (tslab x₀ q.1 c [] (.gen (.cup w) : Kind S) [w] (fun _ => h)
      (zzCut x₀ x₁ c h p q) q.2).outs =
      (tslab c p.1 x₁ [w] (.gen (.cap w) : Kind S) [] (zzCut x₀ x₁ c h p q)
        (fun _ => h) p.2).ins := by
    rw [tslab_outs hA, tslab_ins hB]
    rfl
  rw [comp_eq _ _ (e1.trans e2.symm) e3]
  have hAe : (tslab x₀ q.1 c [] (.gen (.cup w) : Kind S) [w] (fun _ => h)
      (zzCut x₀ x₁ c h p q) q.2).edges =
      [mkEdge w q (c, zzCut x₀ x₁ c h p q 0), mkEdge (w.1, w.2 + 1) q (c, zzCut x₀ x₁ c h p q 1),
        mkEdge w (x₀, h) (c, zzCut x₀ x₁ c h p q 2)] := (tslab_edges hA).trans rfl
  have hBe : (tslab c p.1 x₁ [w] (.gen (.cap w) : Kind S) [] (zzCut x₀ x₁ c h p q)
      (fun _ => h) p.2).edges =
      [mkEdge w (c, zzCut x₀ x₁ c h p q 0) (x₁, h),
        mkEdge (w.1, w.2 + 1) (c, zzCut x₀ x₁ c h p q 1) p,
        mkEdge w (c, zzCut x₀ x₁ c h p q 2) p] := (tslab_edges hB).trans rfl
  have hmid : zzMid w p q = mkEdge (w.1, w.2 + 1) q p := by
    rw [zzMid, if_pos (Or.inl hqp), if_pos (hp.trans hq)]
  have m0 : (c, zzCut x₀ x₁ c h p q 0) ∈ segment ℝ q (x₁, h) :=
    hAt_mem_segment hc₀.le (hc₁.trans h2).le h4 q.2 h
  have m1 : (c, zzCut x₀ x₁ c h p q 1) ∈ segment ℝ q p :=
    hAt_mem_segment hc₀.le hc₁.le hqp q.2 p.2
  have m2 : (c, zzCut x₀ x₁ c h p q 2) ∈ segment ℝ (x₀, h) p :=
    hAt_mem_segment (h3.trans hc₀).le hc₁.le h1 h p.2
  refine ⟨(zz_left hz).trans (tslab_left hA).symm, (zz_right hz).trans (tslab_right hB).symm,
    (zz_ins hz).trans ((tslab_ins hA).trans rfl).symm,
    (zz_outs hz).trans ((tslab_outs hB).trans rfl).symm, fun b => ?_, fun r w' => ?_⟩
  · change b ∈ (zz x₀ x₁ w h p q : Diagram S).boxes ↔ b ∈ _ ++ _
    rw [zz_boxes hz, tslab_boxes hA, tslab_boxes hB]
    exact Iff.rfl
  · change (∃ e ∈ (zz x₀ x₁ w h p q : Diagram S).edges, _) ↔ ∃ e ∈ _ ++ _, _
    rw [zz_edges hz, hAe, hBe, hmid]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, mkEdge_label, segment_mkEdge]
    rw [segment_eq_union_of_mem m0, segment_eq_union_of_mem m1, segment_eq_union_of_mem m2]
    simp only [Set.mem_union, and_or_left]
    exact or_or_or_iff_of_zig

/-- The heights of the cut of a zig-zag piece that first turns up at `p`, from top to bottom. -/
noncomputable def zagCut (x₀ x₁ c h : ℝ) (p q : ℝ × ℝ) : ℕ → ℝ := fun i =>
  if i = 0 then hAt x₀ p.1 c h p.2 else if i = 1 then hAt q.1 p.1 c q.2 p.2
  else hAt q.1 x₁ c q.2 h

/-- A zig-zag piece that turns back twice, first up at `p` and then down at `q`, cut between the
two turning points: a wire above a cup, followed by a cap above a wire. -/
theorem zz_cut_zag (hz : ZZOK x₀ x₁ h p q) (hp : h < p.2) (hc₀ : q.1 < c) (hc₁ : c < p.1) :
    (zz x₀ x₁ w h p q : Diagram S).SamePicture
      ((tslab x₀ q.1 c [w] (.gen (.cup (w.1, w.2 - 1))) [] (fun _ => h) (zagCut x₀ x₁ c h p q)
          q.2).comp
        (tslab c p.1 x₁ [] (.gen (.cap (w.1, w.2 - 1))) [w] (zagCut x₀ x₁ c h p q) (fun _ => h)
          p.2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hz
  have hq : q.2 < h := by
    rcases h5 with h5 | h5
    · exact absurd (hp.trans h5.1) (lt_irrefl _)
    · exact h5.1
  have c0 : zagCut x₀ x₁ c h p q 0 = hAt x₀ p.1 c h p.2 := rfl
  have c1 : zagCut x₀ x₁ c h p q 1 = hAt q.1 p.1 c q.2 p.2 := rfl
  have c2 : zagCut x₀ x₁ c h p q 2 = hAt q.1 x₁ c q.2 h := rfl
  have hqp : q.1 < p.1 := hc₀.trans hc₁
  have h10 : zagCut x₀ x₁ c h p q 1 < zagCut x₀ x₁ c h p q 0 := by
    rw [c0, c1]
    refine hAt_lt_hAt_of_right hqp h1 hc₁ ?_
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 h3), mul_pos (sub_pos.2 hq) (sub_pos.2 h1)]
  have h21 : zagCut x₀ x₁ c h p q 2 < zagCut x₀ x₁ c h p q 1 := by
    rw [c1, c2]
    refine hAt_lt_hAt_of_left h4 hqp hc₀ ?_
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 h4), mul_pos (sub_pos.2 hq) (sub_pos.2 h2)]
  have hh0 : h < zagCut x₀ x₁ c h p q 0 := by
    rw [c0]
    exact left_lt_hAt h1 (h3.trans hc₀) hp
  have h2h : zagCut x₀ x₁ c h p q 2 < h := by
    rw [c2]
    exact hAt_lt_right h4 (hc₁.trans h2) hq
  have hA : TSlabOK x₀ q.1 c [w] (.gen (.cup (w.1, w.2 - 1)) : Kind S) [] (fun _ => h)
      (zagCut x₀ x₁ c h p q) q.2 := by
    refine ⟨h3, hc₀, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      have hj' : j < 1 := hj
      omega
    · intro i j hij hj
      have hj' : j < 3 := hj
      have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h10
      · exact h21.trans h10
      · exact h21
    · intro i hi
      have hi' : i = 0 := by simpa using hi
      subst hi'
      change q.2 * (c - x₀) < h * (c - q.1) + zagCut x₀ x₁ c h p q 0 * (q.1 - x₀)
      nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hc₀),
        mul_pos (sub_pos.2 (hq.trans hh0)) (sub_pos.2 h3)]
    · intro i hi
      exact absurd hi (by simp)
  have hB : TSlabOK c p.1 x₁ [] (.gen (.cap (w.1, w.2 - 1)) : Kind S) [w]
      (zagCut x₀ x₁ c h p q) (fun _ => h) p.2 := by
    refine ⟨hc₁, h2, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      have hj' : j < 3 := hj
      have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h10
      · exact h21.trans h10
      · exact h21
    · intro i j hij hj
      have hj' : j < 1 := hj
      omega
    · intro i hi
      exact absurd hi (by simp)
    · intro i hi
      have hi' : i = 0 := by simpa using hi
      subst hi'
      change zagCut x₀ x₁ c h p q 2 * (x₁ - p.1) + h * (p.1 - c) < p.2 * (x₁ - c)
      nlinarith [mul_pos (sub_pos.2 (h2h.trans hp)) (sub_pos.2 h2),
        mul_pos (sub_pos.2 hp) (sub_pos.2 hc₁)]
  have ew : ((w.1, w.2 - 1 + 1) : S.Obj × ℤ) = w := Prod.ext rfl (sub_add_cancel w.2 1)
  have e1 := tslab_right hA
  have e2 := tslab_left hB
  have e3 : (tslab x₀ q.1 c [w] (.gen (.cup (w.1, w.2 - 1)) : Kind S) [] (fun _ => h)
      (zagCut x₀ x₁ c h p q) q.2).outs =
      (tslab c p.1 x₁ [] (.gen (.cap (w.1, w.2 - 1)) : Kind S) [w] (zagCut x₀ x₁ c h p q)
        (fun _ => h) p.2).ins := by
    rw [tslab_outs hA, tslab_ins hB]
    change hts [w, (w.1, w.2 - 1), (w.1, w.2 - 1 + 1)] _ =
      hts [(w.1, w.2 - 1 + 1), (w.1, w.2 - 1), w] _
    rw [ew]
  rw [comp_eq _ _ (e1.trans e2.symm) e3]
  have hAe : (tslab x₀ q.1 c [w] (.gen (.cup (w.1, w.2 - 1)) : Kind S) [] (fun _ => h)
      (zagCut x₀ x₁ c h p q) q.2).edges =
      [mkEdge w (x₀, h) (c, zagCut x₀ x₁ c h p q 0),
        mkEdge (w.1, w.2 - 1) q (c, zagCut x₀ x₁ c h p q 1),
        mkEdge (w.1, w.2 - 1 + 1) q (c, zagCut x₀ x₁ c h p q 2)] := (tslab_edges hA).trans rfl
  have hBe : (tslab c p.1 x₁ [] (.gen (.cap (w.1, w.2 - 1)) : Kind S) [w]
      (zagCut x₀ x₁ c h p q) (fun _ => h) p.2).edges =
      [mkEdge (w.1, w.2 - 1 + 1) (c, zagCut x₀ x₁ c h p q 0) p,
        mkEdge (w.1, w.2 - 1) (c, zagCut x₀ x₁ c h p q 1) p,
        mkEdge w (c, zagCut x₀ x₁ c h p q 2) (x₁, h)] := (tslab_edges hB).trans rfl
  rw [ew] at hAe hBe
  have hmid : zzMid w p q = mkEdge (w.1, w.2 - 1) q p := by
    rw [zzMid, if_pos (Or.inl hqp), if_neg (not_lt.2 (hq.trans hp).le)]
    rfl
  have m0 : (c, zagCut x₀ x₁ c h p q 0) ∈ segment ℝ (x₀, h) p :=
    hAt_mem_segment (h3.trans hc₀).le hc₁.le h1 h p.2
  have m1 : (c, zagCut x₀ x₁ c h p q 1) ∈ segment ℝ q p :=
    hAt_mem_segment hc₀.le hc₁.le hqp q.2 p.2
  have m2 : (c, zagCut x₀ x₁ c h p q 2) ∈ segment ℝ q (x₁, h) :=
    hAt_mem_segment hc₀.le (hc₁.trans h2).le h4 q.2 h
  refine ⟨(zz_left hz).trans (tslab_left hA).symm, (zz_right hz).trans (tslab_right hB).symm,
    (zz_ins hz).trans ((tslab_ins hA).trans rfl).symm,
    (zz_outs hz).trans ((tslab_outs hB).trans rfl).symm, fun b => ?_, fun r w' => ?_⟩
  · change b ∈ (zz x₀ x₁ w h p q : Diagram S).boxes ↔ b ∈ _ ++ _
    rw [zz_boxes hz, tslab_boxes hA, tslab_boxes hB]
    exact Iff.rfl
  · change (∃ e ∈ (zz x₀ x₁ w h p q : Diagram S).edges, _) ↔ ∃ e ∈ _ ++ _, _
    rw [zz_edges hz, hAe, hBe, hmid]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, mkEdge_label, segment_mkEdge]
    rw [segment_eq_union_of_mem m0, segment_eq_union_of_mem m1, segment_eq_union_of_mem m2]
    simp only [Set.mem_union, and_or_left]
    exact or_or_or_iff_of_zag

end Data

section Family

variable {P : Type*} [TopologicalSpace P]

/-- The zig-zag piece depends continuously on its sides, on the height `h` and on the two
points. -/
theorem isContFamily_zz (w : S.Obj × ℤ) {x₀ x₁ h : P → ℝ} {p q : P → ℝ × ℝ}
    (hx₀ : Continuous x₀) (hx₁ : Continuous x₁) (hh : Continuous h) (hp : Continuous p)
    (hq : Continuous q) (hz : ∀ t, ZZOK (x₀ t) (x₁ t) (h t) (p t) (q t)) :
    IsContFamily fun t => (zz (x₀ t) (x₁ t) w (h t) (p t) (q t) : Diagram S) := by
  have e : ∀ t, (zz (x₀ t) (x₁ t) w (h t) (p t) (q t) : Diagram S) =
      zzD (x₀ t) (x₁ t) w (h t) (p t) (q t) (hz t) := fun t => zz_eq (hz t)
  simp only [e]
  refine ⟨hx₀, hx₁, (hh.min (hp.snd.min hq.snd)).sub continuous_const,
    (hh.max (hp.snd.max hq.snd)).add continuous_const, ?_, ContFam.nil,
    ContFam.singleton hh w, ContFam.singleton hh w⟩
  by_cases hw : Even w.2
  · have e' : ∀ t, (zzD (x₀ t) (x₁ t) w (h t) (p t) (q t) (hz t) : Diagram S).edges.map
        (fun e => ((e.src, e.tgt), e.obj)) =
        [(((x₀ t, h t), p t), w.1), ((p t, q t), w.1), ((q t, (x₁ t, h t)), w.1)] := by
      intro t
      simp only [zzD, List.map_cons, List.map_nil, mkEdge_src_of_even _ _ _ hw,
        mkEdge_tgt_of_even _ _ _ hw, zzMid_src_of_even _ _ hw, zzMid_tgt_of_even _ _ hw,
        mkEdge_obj, zzMid_obj]
    simp only [e']
    exact ContFam.cons (by fun_prop) _ (ContFam.cons (by fun_prop) _
      (ContFam.singleton (by fun_prop) _))
  · have e' : ∀ t, (zzD (x₀ t) (x₁ t) w (h t) (p t) (q t) (hz t) : Diagram S).edges.map
        (fun e => ((e.src, e.tgt), e.obj)) =
        [((p t, (x₀ t, h t)), w.1), ((q t, p t), w.1), (((x₁ t, h t), q t), w.1)] := by
      intro t
      simp only [zzD, List.map_cons, List.map_nil, mkEdge_src_of_not_even _ _ _ hw,
        mkEdge_tgt_of_not_even _ _ _ hw, zzMid_src_of_not_even _ _ hw,
        zzMid_tgt_of_not_even _ _ hw, mkEdge_obj, zzMid_obj]
    simp only [e']
    exact ContFam.cons (by fun_prop) _ (ContFam.cons (by fun_prop) _
      (ContFam.singleton (by fun_prop) _))

end Family

end Diagram

end Autonomous
