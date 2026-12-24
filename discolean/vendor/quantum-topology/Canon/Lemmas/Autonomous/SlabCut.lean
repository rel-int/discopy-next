/-
Cutting strips and slabs along a vertical line, and regrouping stacked pieces.
-/
import Canon.Lemmas.Autonomous.SlabLemmas
import Canon.Lemmas.Autonomous.Cut

/-!
# Cutting strips and slabs

A strip or a slab cut along a vertical line shows the same picture as the two parts drawn side
by side; a slab with wires above or below it shows the same picture as a larger slab; a slab
whose node is a bend lying on the straight line between its two neighbours shows the same
picture as a strip.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- The labelled points on the edges of two lists put together are those of the two lists. -/
theorem exists_mem_append_iff {α : Type u} {es es' : List (Edge α)} {P : Edge α → Prop} :
    (∃ e ∈ es ++ es', P e) ↔ (∃ e ∈ es, P e) ∨ ∃ e ∈ es', P e := by
  simp only [List.mem_append, or_and_right, exists_or]

section HAt

variable {x₀ x₁ ξ c a b a' b' η : ℝ}

/-- The line through `(x₀, a)` and `(x₁, b)` has the height `a` at the abscissa `x₀`. -/
theorem hAt_left (x₀ x₁ a b : ℝ) : hAt x₀ x₁ x₀ a b = a := by
  simp [hAt]

/-- The line through `(x₀, a)` and `(x₁, b)` has the height `b` at the abscissa `x₁`. -/
theorem hAt_right (h : x₀ ≠ x₁) (a b : ℝ) : hAt x₀ x₁ x₁ a b = b := by
  have h' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h.symm
  unfold hAt
  field_simp
  ring

/-- The height of a line at an abscissa, cleared of its denominator. -/
theorem hAt_mul (h : x₀ ≠ x₁) (c a b : ℝ) :
    hAt x₀ x₁ c a b * (x₁ - x₀) = a * (x₁ - c) + b * (c - x₀) := by
  have h' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h.symm
  unfold hAt
  field_simp
  ring

/-- A height lies below the line through `(x₀, a)` and `(x₁, b)` at the abscissa `c`. -/
theorem lt_hAt_iff (h : x₀ < x₁) :
    η < hAt x₀ x₁ c a b ↔ η * (x₁ - x₀) < a * (x₁ - c) + b * (c - x₀) := by
  rw [← hAt_mul h.ne c a b]
  exact (mul_lt_mul_iff_left₀ (sub_pos.2 h)).symm

/-- A height lies above the line through `(x₀, a)` and `(x₁, b)` at the abscissa `c`. -/
theorem hAt_lt_iff (h : x₀ < x₁) :
    hAt x₀ x₁ c a b < η ↔ a * (x₁ - c) + b * (c - x₀) < η * (x₁ - x₀) := by
  rw [← hAt_mul h.ne c a b]
  exact (mul_lt_mul_iff_left₀ (sub_pos.2 h)).symm

/-- A line that starts lower and does not end higher is lower before its end. -/
theorem hAt_lt_hAt_left (h₀ : x₀ ≤ c) (h₁ : c < x₁) (ha : a < a') (hb : b ≤ b') :
    hAt x₀ x₁ c a b < hAt x₀ x₁ c a' b' := by
  have h : x₀ < x₁ := lt_of_le_of_lt h₀ h₁
  rw [lt_hAt_iff h, hAt_mul h.ne]
  nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 ha), mul_nonneg (sub_nonneg.2 h₀) (sub_nonneg.2 hb)]

/-- A line that ends lower and does not start higher is lower after its start. -/
theorem hAt_lt_hAt_right (h₀ : x₀ < c) (h₁ : c ≤ x₁) (ha : a ≤ a') (hb : b < b') :
    hAt x₀ x₁ c a b < hAt x₀ x₁ c a' b' := by
  have h : x₀ < x₁ := lt_of_lt_of_le h₀ h₁
  rw [lt_hAt_iff h, hAt_mul h.ne]
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 ha), mul_pos (sub_pos.2 h₀) (sub_pos.2 hb)]

/-- The part of a line to the left of the abscissa `ξ` is a line. -/
theorem hAt_hAt_left (h : x₀ ≠ x₁) (hξ : x₀ ≠ ξ) (c a b : ℝ) :
    hAt x₀ ξ c a (hAt x₀ x₁ ξ a b) = hAt x₀ x₁ c a b := by
  have h' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h.symm
  have hξ' : ξ - x₀ ≠ 0 := sub_ne_zero.2 hξ.symm
  unfold hAt
  field_simp
  ring

/-- The part of a line to the right of the abscissa `ξ` is a line. -/
theorem hAt_hAt_right (h : x₀ ≠ x₁) (hξ : ξ ≠ x₁) (c a b : ℝ) :
    hAt ξ x₁ c (hAt x₀ x₁ ξ a b) b = hAt x₀ x₁ c a b := by
  have h' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h.symm
  have hξ' : x₁ - ξ ≠ 0 := sub_ne_zero.2 hξ.symm
  unfold hAt
  field_simp
  ring

/-- Moving both ends of a line down by `ε` moves the line down by `ε`. -/
theorem hAt_sub_sub (x₀ x₁ c a b ε : ℝ) : hAt x₀ x₁ c (a - ε) (b - ε) = hAt x₀ x₁ c a b - ε := by
  unfold hAt
  ring

/-- Moving both ends of a line up by `ε` moves the line up by `ε`. -/
theorem hAt_add_add (x₀ x₁ c a b ε : ℝ) : hAt x₀ x₁ c (a + ε) (b + ε) = hAt x₀ x₁ c a b + ε := by
  unfold hAt
  ring

/-- The point of a line at an abscissa between its ends lies on the segment between them. -/
theorem prod_hAt_mem_segment (h₀ : x₀ ≤ c) (h₁ : c ≤ x₁) (h : x₀ < x₁) (a b : ℝ) :
    (c, hAt x₀ x₁ c a b) ∈ segment ℝ (x₀, a) (x₁, b) := by
  have h' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h.ne'
  rw [mem_segment_iff_exists]
  refine ⟨(c - x₀) / (x₁ - x₀), div_nonneg (sub_nonneg.2 h₀) (sub_pos.2 h).le,
    (div_le_one (sub_pos.2 h)).2 (by linarith), ?_, ?_⟩
  · simp only
    field_simp
    ring
  · simp only [hAt]
    ring

/-- A segment cut along a vertical line between its ends is the union of its two parts. -/
theorem mem_segment_cut_iff (h₀ : x₀ ≤ c) (h₁ : c ≤ x₁) (h : x₀ < x₁) (a b : ℝ) {p : ℝ × ℝ} :
    p ∈ segment ℝ (x₀, a) (x₁, b) ↔
      p ∈ segment ℝ (x₀, a) (c, hAt x₀ x₁ c a b) ∨ p ∈ segment ℝ (c, hAt x₀ x₁ c a b) (x₁, b) := by
  have hm := prod_hAt_mem_segment h₀ h₁ h a b
  refine ⟨fun hp => mem_segment_union hm hp, fun hp => ?_⟩
  rcases hp with hp | hp
  · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hm hp
  · exact (convex_segment _ _).segment_subset hm (right_mem_segment ℝ _ _) hp

end HAt

section Points

variable {x₀ x₁ c : ℝ} {X Y : List (S.Obj × ℤ)} {a b m : ℕ → ℝ} {p : ℝ × ℝ} {w : S.Obj × ℤ}

/-- The labelled points on straight wires. -/
theorem exists_mem_wires_iff :
    (∃ e ∈ wires x₀ x₁ X a b, e.label = w ∧ p ∈ segment ℝ e.src e.tgt) ↔
      ∃ i, ∃ hi : i < X.length, X[i] = w ∧ p ∈ segment ℝ (x₀, a i) (x₁, b i) := by
  constructor
  · rintro ⟨e, he, hw, hp⟩
    obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
    rw [mkEdge_label] at hw
    rw [segment_mkEdge] at hp
    exact ⟨i, hi, hw, hp⟩
  · rintro ⟨i, hi, hw, hp⟩
    refine ⟨_, mem_wires.2 ⟨i, hi, rfl⟩, ?_, ?_⟩
    · rw [mkEdge_label, hw]
    · rw [segment_mkEdge]
      exact hp

/-- The labelled points on the legs of a node. -/
theorem exists_mem_nodeEdges_legs_iff {v : ℝ × ℝ} :
    (∃ e ∈ nodeEdges x₀ x₁ v (legs X a) (legs Y b), e.label = w ∧ p ∈ segment ℝ e.src e.tgt) ↔
      (∃ i, ∃ hi : i < X.length, X[i] = w ∧ p ∈ segment ℝ (x₀, a i) v) ∨
        ∃ i, ∃ hi : i < Y.length, Y[i] = w ∧ p ∈ segment ℝ v (x₁, b i) := by
  constructor
  · rintro ⟨e, he, hw, hp⟩
    rcases mem_nodeEdges.1 he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hx
      rw [mkEdge_label] at hw
      rw [segment_mkEdge] at hp
      exact Or.inl ⟨i, hi, hw, hp⟩
    · obtain ⟨i, hi, rfl⟩ := mem_legs.1 hx
      rw [mkEdge_label] at hw
      rw [segment_mkEdge] at hp
      exact Or.inr ⟨i, hi, hw, hp⟩
  · rintro (⟨i, hi, hw, hp⟩ | ⟨i, hi, hw, hp⟩)
    · refine ⟨_, mem_nodeEdges.2 (Or.inl ⟨_, mem_legs.2 ⟨i, hi, rfl⟩, rfl⟩), ?_, ?_⟩
      · rw [mkEdge_label, hw]
      · rw [segment_mkEdge]
        exact hp
    · refine ⟨_, mem_nodeEdges.2 (Or.inr ⟨_, mem_legs.2 ⟨i, hi, rfl⟩, rfl⟩), ?_, ?_⟩
      · rw [mkEdge_label, hw]
      · rw [segment_mkEdge]
        exact hp

/-- Straight wires cut along a vertical line: their labelled points are those of their parts to
the left and to the right of the line. -/
theorem exists_wires_cut_iff (h₀ : x₀ ≤ c) (h₁ : c ≤ x₁) (h : x₀ < x₁)
    (hm : ∀ i, i < X.length → m i = hAt x₀ x₁ c (a i) (b i)) :
    (∃ i, ∃ hi : i < X.length, X[i] = w ∧ p ∈ segment ℝ (x₀, a i) (x₁, b i)) ↔
      (∃ i, ∃ hi : i < X.length, X[i] = w ∧ p ∈ segment ℝ (x₀, a i) (c, m i)) ∨
        ∃ i, ∃ hi : i < X.length, X[i] = w ∧ p ∈ segment ℝ (c, m i) (x₁, b i) := by
  constructor
  · rintro ⟨i, hi, hw, hp⟩
    rw [mem_segment_cut_iff h₀ h₁ h, ← hm i hi] at hp
    exact hp.imp (fun hp => ⟨i, hi, hw, hp⟩) fun hp => ⟨i, hi, hw, hp⟩
  · rintro (⟨i, hi, hw, hp⟩ | ⟨i, hi, hw, hp⟩)
    · exact ⟨i, hi, hw, (mem_segment_cut_iff h₀ h₁ h _ _).2 (Or.inl (hm i hi ▸ hp))⟩
    · exact ⟨i, hi, hw, (mem_segment_cut_iff h₀ h₁ h _ _).2 (Or.inr (hm i hi ▸ hp))⟩

end Points

section Stack

variable {D D' E E' D₁ D₂ E₁ E₂ : Diagram S} {α β : ℝ}

/-- Being separated by a line depends only on the pictures. -/
theorem Separated.of_samePicture (h : D.SamePicture D') (k : E.SamePicture E')
    (hs : Separated D E α β) : Separated D' E' α β := by
  refine ⟨fun e he p hp => ?_, fun b hb => hs.2.1 b ((h.2.2.2.2.1 b).2 hb), fun e he p hp => ?_,
    fun b hb => hs.2.2.2 b ((k.2.2.2.2.1 b).2 hb)⟩
  · obtain ⟨e₀, he₀, -, hp₀⟩ := (h.2.2.2.2.2 p e.label).2 ⟨e, he, rfl, hp.mem_segment⟩
    exact hs.lt_of_mem_segment he₀ hp₀
  · obtain ⟨e₀, he₀, -, hp₀⟩ := (k.2.2.2.2.2 p e.label).2 ⟨e, he, rfl, hp.mem_segment⟩
    exact hs.lt_of_mem_segment' he₀ hp₀

/-- Stacking respects showing the same picture. -/
theorem SamePicture.stack (h : D.SamePicture D') (k : E.SamePicture E') (h₁ : D.left = E.left)
    (h₂ : D.right = E.right) (h₃ : ∃ α β : ℝ, Separated D E α β) :
    (D.stack E).SamePicture (D'.stack E') := by
  have h₁' : D'.left = E'.left := by rw [← h.1, h₁, k.1]
  have h₂' : D'.right = E'.right := by rw [← h.2.1, h₂, k.2.1]
  have h₃' : ∃ α β : ℝ, Separated D' E' α β := by
    obtain ⟨α, β, hs⟩ := h₃
    exact ⟨α, β, hs.of_samePicture h k⟩
  rw [stack_eq D E h₁ h₂ h₃, stack_eq D' E' h₁' h₂' h₃']
  refine ⟨h.1, h.2.1, ?_, ?_, fun b => ?_, fun p w => ?_⟩
  · change D.ins ++ E.ins = D'.ins ++ E'.ins
    rw [h.2.2.1, k.2.2.1]
  · change D.outs ++ E.outs = D'.outs ++ E'.outs
    rw [h.2.2.2.1, k.2.2.2.1]
  · change b ∈ D.boxes ++ E.boxes ↔ b ∈ D'.boxes ++ E'.boxes
    rw [List.mem_append, List.mem_append, h.2.2.2.2.1 b, k.2.2.2.2.1 b]
  · change (∃ e ∈ D.edges ++ E.edges, _) ↔ (∃ e ∈ D'.edges ++ E'.edges, _)
    rw [exists_mem_append_iff, exists_mem_append_iff, h.2.2.2.2.2 p w, k.2.2.2.2.2 p w]

/-- Two composites stacked show the same picture as the composite of the two stacks. -/
theorem stack_comp_samePicture (h₁ : D₁.right = D₂.left) (h₂ : D₁.outs = D₂.ins)
    (h₃ : E₁.right = E₂.left) (h₄ : E₁.outs = E₂.ins) (h₅ : D₁.left = E₁.left)
    (h₆ : D₂.right = E₂.right) (h₇ : ∃ α β : ℝ, Separated (D₁.comp D₂) (E₁.comp E₂) α β)
    (h₈ : D₁.right = E₁.right) :
    ((D₁.comp D₂).stack (E₁.comp E₂)).SamePicture ((D₁.stack E₁).comp (D₂.stack E₂)) := by
  rw [comp_eq D₁ D₂ h₁ h₂, comp_eq E₁ E₂ h₃ h₄] at h₇ ⊢
  obtain ⟨α, β, hs⟩ := h₇
  have hs₁ : Separated D₁ E₁ α β :=
    ⟨fun e he => hs.1 e (List.mem_append_left _ he),
      fun b hb => hs.2.1 b (List.mem_append_left _ hb),
      fun e he => hs.2.2.1 e (List.mem_append_left _ he),
      fun b hb => hs.2.2.2 b (List.mem_append_left _ hb)⟩
  have hs₂ : Separated D₂ E₂ α β :=
    ⟨fun e he => hs.1 e (List.mem_append_right _ he),
      fun b hb => hs.2.1 b (List.mem_append_right _ hb),
      fun e he => hs.2.2.1 e (List.mem_append_right _ he),
      fun b hb => hs.2.2.2 b (List.mem_append_right _ hb)⟩
  have h₉ : D₂.left = E₂.left := by rw [← h₁, h₈, h₃]
  rw [stack_eq (D₁.hcomp D₂ h₁ h₂) (E₁.hcomp E₂ h₃ h₄) h₅ h₆ ⟨α, β, hs⟩,
    stack_eq D₁ E₁ h₅ h₈ ⟨α, β, hs₁⟩, stack_eq D₂ E₂ h₉ h₆ ⟨α, β, hs₂⟩]
  have h₁₀ : (D₁.vcomp E₁ h₅ h₈ ⟨α, β, hs₁⟩).right = (D₂.vcomp E₂ h₉ h₆ ⟨α, β, hs₂⟩).left := h₁
  have h₁₁ : (D₁.vcomp E₁ h₅ h₈ ⟨α, β, hs₁⟩).outs = (D₂.vcomp E₂ h₉ h₆ ⟨α, β, hs₂⟩).ins := by
    change D₁.outs ++ E₁.outs = D₂.ins ++ E₂.ins
    rw [h₂, h₄]
  rw [comp_eq _ _ h₁₀ h₁₁]
  refine SamePicture.of_mem_iff rfl rfl rfl rfl (fun b => ?_) (fun e => ?_)
  · change b ∈ (D₁.boxes ++ D₂.boxes) ++ (E₁.boxes ++ E₂.boxes) ↔
      b ∈ (D₁.boxes ++ E₁.boxes) ++ (D₂.boxes ++ E₂.boxes)
    simp only [List.mem_append]
    tauto
  · change e ∈ (D₁.edges ++ D₂.edges) ++ (E₁.edges ++ E₂.edges) ↔
      e ∈ (D₁.edges ++ E₁.edges) ++ (D₂.edges ++ E₂.edges)
    simp only [List.mem_append]
    tauto

end Stack

section Room

variable {x₀ x₁ ξ η : ℝ} {a b : ℕ → ℝ}

/-- Among decreasing heights, there is room below the first `n` of them and above the others. -/
theorem exists_room_below {n N : ℕ} (hn : 0 < n)
    (h : ∀ i j, i < j → j < N → a j < a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, n ≤ j → j < N → a j < a (n - 1) - δ := by
  by_cases hN : n < N
  · refine ⟨(a (n - 1) - a n) / 2, by linarith [h (n - 1) n (by omega) hN], fun j hj hjN => ?_⟩
    have h1 : a j ≤ a n := by
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact le_rfl
      · exact (h n j hj' hjN).le
    linarith [h (n - 1) n (by omega) hN]
  · exact ⟨1, one_pos, fun j hj hjN => absurd (lt_of_le_of_lt hj hjN) hN⟩

/-- Among decreasing heights, there is room above the one of index `n` and below the earlier
ones. -/
theorem exists_room_above {n N : ℕ} (hn : n < N)
    (h : ∀ i j, i < j → j < N → a j < a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, j < n → a n + δ < a j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · refine ⟨(a (n - 1) - a n) / 2, by linarith [h (n - 1) n (by omega) hn], fun j hj => ?_⟩
    have h1 : a (n - 1) ≤ a j := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with hj' | hj'
      · rw [hj']
      · exact (h j (n - 1) hj' (by omega)).le
    linarith [h (n - 1) n (by omega) hn]

/-- A line that passes below the first `n` wires of two decreasing lists of heights, above the
other wires and above a point lying below the first `n` wires. -/
theorem exists_line_below {n Na Nb : ℕ} (ha : ∀ i j, i < j → j < Na → a j < a i)
    (hb : ∀ i j, i < j → j < Nb → b j < b i) (hna : n ≤ Na) (hnb : n ≤ Nb)
    (hη : ∀ i, i < n → η < hAt x₀ x₁ ξ (a i) (b i)) :
    ∃ A B : ℝ, (∀ i, i < n → A < a i) ∧ (∀ i, i < n → B < b i) ∧
      (∀ j, n ≤ j → j < Na → a j < A) ∧ (∀ j, n ≤ j → j < Nb → b j < B) ∧
        η < hAt x₀ x₁ ξ A B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨max (max (a 0) (b 0)) η + 1, max (max (a 0) (b 0)) η + 1,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
      fun j _ hj => ?_, fun j _ hj => ?_, ?_⟩
    · have h1 : a j ≤ a 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact le_rfl
        · exact (ha 0 j hj0 hj).le
      linarith [le_max_left (max (a 0) (b 0)) η, le_max_left (a 0) (b 0)]
    · have h1 : b j ≤ b 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact le_rfl
        · exact (hb 0 j hj0 hj).le
      linarith [le_max_left (max (a 0) (b 0)) η, le_max_right (a 0) (b 0)]
    · have h1 : hAt x₀ x₁ ξ (max (max (a 0) (b 0)) η + 1) (max (max (a 0) (b 0)) η + 1) =
          max (max (a 0) (b 0)) η + 1 := by
        simp [hAt]
      rw [h1]
      linarith [le_max_right (max (a 0) (b 0)) η]
  · obtain ⟨δa, hδa, Ha⟩ := exists_room_below hn ha
    obtain ⟨δb, hδb, Hb⟩ := exists_room_below hn hb
    have hgap := hη (n - 1) (by omega)
    set ε : ℝ := min (min δa δb) ((hAt x₀ x₁ ξ (a (n - 1)) (b (n - 1)) - η) / 2) with hε
    have hε0 : 0 < ε := lt_min (lt_min hδa hδb) (by linarith)
    have hεa : ε ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
    have hεb : ε ≤ δb := (min_le_left _ _).trans (min_le_right _ _)
    have hεg : ε ≤ (hAt x₀ x₁ ξ (a (n - 1)) (b (n - 1)) - η) / 2 := min_le_right _ _
    refine ⟨a (n - 1) - ε, b (n - 1) - ε, fun i hi => ?_, fun i hi => ?_, fun j hj hjN => ?_,
      fun j hj hjN => ?_, ?_⟩
    · have h1 : a (n - 1) ≤ a i := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hi' | hi'
        · rw [hi']
        · exact (ha i (n - 1) hi' (by omega)).le
      linarith
    · have h1 : b (n - 1) ≤ b i := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hi' | hi'
        · rw [hi']
        · exact (hb i (n - 1) hi' (by omega)).le
      linarith
    · linarith [Ha j hj hjN]
    · linarith [Hb j hj hjN]
    · rw [hAt_sub_sub]
      linarith

/-- A line that passes above the wires from the indices `na` and `nb` on of two decreasing lists
of heights, below the earlier wires and below a point lying above the wires from these indices
on. -/
theorem exists_line_above {na nb m : ℕ} (ha : ∀ i j, i < j → j < na + m → a j < a i)
    (hb : ∀ i j, i < j → j < nb + m → b j < b i)
    (hη : ∀ j, j < m → hAt x₀ x₁ ξ (a (j + na)) (b (j + nb)) < η) :
    ∃ A B : ℝ, (∀ i, i < na → A < a i) ∧ (∀ i, i < nb → B < b i) ∧
      (∀ j, j < m → a (j + na) < A) ∧ (∀ j, j < m → b (j + nb) < B) ∧
        hAt x₀ x₁ ξ A B < η := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨min (min (a (na - 1)) (b (nb - 1))) η - 1, min (min (a (na - 1)) (b (nb - 1))) η - 1,
      fun i hi => ?_, fun i hi => ?_, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    · have h1 : a (na - 1) ≤ a i := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hi' | hi'
        · rw [hi']
        · exact (ha i (na - 1) hi' (by omega)).le
      linarith [min_le_left (min (a (na - 1)) (b (nb - 1))) η,
        min_le_left (a (na - 1)) (b (nb - 1))]
    · have h1 : b (nb - 1) ≤ b i := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hi' | hi'
        · rw [hi']
        · exact (hb i (nb - 1) hi' (by omega)).le
      linarith [min_le_left (min (a (na - 1)) (b (nb - 1))) η,
        min_le_right (a (na - 1)) (b (nb - 1))]
    · have h1 : hAt x₀ x₁ ξ (min (min (a (na - 1)) (b (nb - 1))) η - 1)
          (min (min (a (na - 1)) (b (nb - 1))) η - 1) =
          min (min (a (na - 1)) (b (nb - 1))) η - 1 := by
        simp [hAt]
      rw [h1]
      linarith [min_le_right (min (a (na - 1)) (b (nb - 1))) η]
  · obtain ⟨δa, hδa, Ha⟩ := exists_room_above (n := na) (N := na + m) (by omega) ha
    obtain ⟨δb, hδb, Hb⟩ := exists_room_above (n := nb) (N := nb + m) (by omega) hb
    have hgap := hη 0 hm
    rw [Nat.zero_add, Nat.zero_add] at hgap
    set ε : ℝ := min (min δa δb) ((η - hAt x₀ x₁ ξ (a na) (b nb)) / 2) with hε
    have hε0 : 0 < ε := lt_min (lt_min hδa hδb) (by linarith)
    have hεa : ε ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
    have hεb : ε ≤ δb := (min_le_left _ _).trans (min_le_right _ _)
    have hεg : ε ≤ (η - hAt x₀ x₁ ξ (a na) (b nb)) / 2 := min_le_right _ _
    refine ⟨a na + ε, b nb + ε, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_,
      fun j hj => ?_, ?_⟩
    · linarith [Ha i hi]
    · linarith [Hb i hi]
    · have h1 : a (j + na) ≤ a na := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [Nat.zero_add]
        · exact (ha na (j + na) (by omega) (by omega)).le
      linarith
    · have h1 : b (j + nb) ≤ b nb := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [Nat.zero_add]
        · exact (hb nb (j + nb) (by omega) (by omega)).le
      linarith
    · rw [hAt_add_add]
      linarith

/-- Diagrams whose end points of edges and boxes lie above, respectively below, the line through
`(x₀, A)` and `(x₁, B)` are separated by a line. -/
theorem exists_separated_of_hAt {D E : Diagram S} (x₀ x₁ A B : ℝ)
    (hD : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → hAt x₀ x₁ p.1 A B < p.2)
    (hDb : ∀ bx ∈ D.boxes, hAt x₀ x₁ bx.1.1 A B < bx.1.2)
    (hE : ∀ e ∈ E.edges, ∀ p, e.EndsAt p → p.2 < hAt x₀ x₁ p.1 A B)
    (hEb : ∀ bx ∈ E.boxes, bx.1.2 < hAt x₀ x₁ bx.1.1 A B) :
    ∃ α β : ℝ, Separated D E α β := by
  have key : ∀ ξ : ℝ, (B - A) / (x₁ - x₀) * ξ + (A - (B - A) / (x₁ - x₀) * x₀) =
      hAt x₀ x₁ ξ A B := by
    intro ξ
    unfold hAt
    ring
  refine ⟨(B - A) / (x₁ - x₀), A - (B - A) / (x₁ - x₀) * x₀, fun e he p hp => ?_,
    fun bx hbx => ?_, fun e he p hp => ?_, fun bx hbx => ?_⟩
  · rw [key]
    exact hD e he p hp
  · rw [key]
    exact hDb bx hbx
  · rw [key]
    exact hE e he p hp
  · rw [key]
    exact hEb bx hbx

end Room

section Above

variable {x₀ ξ x₁ : ℝ} {X : List (S.Obj × ℤ)} {l : List (S.Obj × ℤ)} {k : Kind S}
  {r : List (S.Obj × ℤ)} {a b : ℕ → ℝ} {η A B : ℝ}

/-- The end points of the edges of a strip lie above a line that passes below its wires on the
two sides. -/
theorem strip_endsAt_above (h : StripOK x₀ x₁ X.length a b) (hA : ∀ i, i < X.length → A < a i)
    (hB : ∀ i, i < X.length → B < b i) {e : Edge S.Obj}
    (he : e ∈ (strip x₀ x₁ X a b : Diagram S).edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    hAt x₀ x₁ p.1 A B < p.2 := by
  obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt h he hp
  · rw [hAt_left]
    exact hA i hi
  · rw [hAt_right h.1.ne]
    exact hB i hi

/-- The end points of the edges of a strip lie below a line that passes above its wires on the
two sides. -/
theorem strip_endsAt_below (h : StripOK x₀ x₁ X.length a b) (hA : ∀ i, i < X.length → a i < A)
    (hB : ∀ i, i < X.length → b i < B) {e : Edge S.Obj}
    (he : e ∈ (strip x₀ x₁ X a b : Diagram S).edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    p.2 < hAt x₀ x₁ p.1 A B := by
  obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt h he hp
  · rw [hAt_left]
    exact hA i hi
  · rw [hAt_right h.1.ne]
    exact hB i hi

/-- The end points of the edges of a slab lie above a line that passes below its inputs, its
outputs and its node. -/
theorem tslab_endsAt_above (h : TSlabOK x₀ ξ x₁ l k r a b η)
    (hA : ∀ i, i < l.length + k.dom.length + r.length → A < a i)
    (hB : ∀ i, i < l.length + k.cod.length + r.length → B < b i) (hη : hAt x₀ x₁ ξ A B < η)
    {e : Edge S.Obj} (he : e ∈ (tslab x₀ ξ x₁ l k r a b η).edges) {p : ℝ × ℝ}
    (hp : e.EndsAt p) : hAt x₀ x₁ p.1 A B < p.2 := by
  rcases tslab_endsAt h he hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact hη
  · rw [hAt_left]
    exact hA i hi
  · rw [hAt_right (h.1.trans h.2.1).ne]
    exact hB i hi

/-- The end points of the edges of a slab lie below a line that passes above its inputs, its
outputs and its node. -/
theorem tslab_endsAt_below (h : TSlabOK x₀ ξ x₁ l k r a b η)
    (hA : ∀ i, i < l.length + k.dom.length + r.length → a i < A)
    (hB : ∀ i, i < l.length + k.cod.length + r.length → b i < B) (hη : η < hAt x₀ x₁ ξ A B)
    {e : Edge S.Obj} (he : e ∈ (tslab x₀ ξ x₁ l k r a b η).edges) {p : ℝ × ℝ}
    (hp : e.EndsAt p) : p.2 < hAt x₀ x₁ p.1 A B := by
  rcases tslab_endsAt h he hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact hη
  · rw [hAt_left]
    exact hA i hi
  · rw [hAt_right (h.1.trans h.2.1).ne]
    exact hB i hi

end Above

section Cut

variable {x₀ ξ x₁ c : ℝ} {X Y : List (S.Obj × ℤ)} {l l' : List (S.Obj × ℤ)} {k : Kind S}
  {r r' : List (S.Obj × ℤ)} {a b : ℕ → ℝ} {η : ℝ}

/-- A strip cut along the vertical line `x = c`. -/
theorem strip_cut (h : StripOK x₀ x₁ X.length a b) (hc₀ : x₀ < c) (hc₁ : c < x₁) :
    (strip x₀ x₁ X a b : Diagram S).SamePicture
      ((strip x₀ c X a fun i => hAt x₀ x₁ c (a i) (b i)).comp
        (strip c x₁ X (fun i => hAt x₀ x₁ c (a i) (b i)) b)) := by
  have hm : ∀ i j, i < j → j < X.length →
      hAt x₀ x₁ c (a j) (b j) < hAt x₀ x₁ c (a i) (b i) := fun i j hij hj =>
    hAt_lt_hAt_left hc₀.le hc₁ (h.2.1 i j hij hj) (h.2.2 i j hij hj).le
  have hL : StripOK x₀ c X.length a fun i => hAt x₀ x₁ c (a i) (b i) := ⟨hc₀, h.2.1, hm⟩
  have hR : StripOK c x₁ X.length (fun i => hAt x₀ x₁ c (a i) (b i)) b := ⟨hc₁, hm, h.2.2⟩
  have h1 : (strip x₀ c X a fun i => hAt x₀ x₁ c (a i) (b i) : Diagram S).right =
      (strip c x₁ X (fun i => hAt x₀ x₁ c (a i) (b i)) b : Diagram S).left :=
    (strip_right hc₀).trans (strip_left hc₁).symm
  have h2 : (strip x₀ c X a fun i => hAt x₀ x₁ c (a i) (b i) : Diagram S).outs =
      (strip c x₁ X (fun i => hAt x₀ x₁ c (a i) (b i)) b : Diagram S).ins :=
    (strip_outs hL).trans (strip_ins hR).symm
  rw [comp_eq _ _ h1 h2]
  refine ⟨(strip_left h.1).trans (strip_left hc₀).symm,
    (strip_right h.1).trans (strip_right hc₁).symm, (strip_ins h).trans (strip_ins hL).symm,
    (strip_outs h).trans (strip_outs hR).symm, fun bx => ?_, fun p w => ?_⟩
  · change bx ∈ (strip x₀ x₁ X a b : Diagram S).boxes ↔
      bx ∈ (strip x₀ c X a fun i => hAt x₀ x₁ c (a i) (b i) : Diagram S).boxes ++
        (strip c x₁ X (fun i => hAt x₀ x₁ c (a i) (b i)) b : Diagram S).boxes
    rw [strip_boxes, strip_boxes, strip_boxes, List.append_nil]
  · change (∃ e ∈ (strip x₀ x₁ X a b : Diagram S).edges, _) ↔
      ∃ e ∈ (strip x₀ c X a fun i => hAt x₀ x₁ c (a i) (b i) : Diagram S).edges ++
        (strip c x₁ X (fun i => hAt x₀ x₁ c (a i) (b i)) b : Diagram S).edges, _
    rw [strip_edges h, strip_edges hL, strip_edges hR, exists_mem_append_iff,
      exists_mem_wires_iff, exists_mem_wires_iff, exists_mem_wires_iff]
    exact exists_wires_cut_iff hc₀.le hc₁.le h.1 fun i _ => rfl

end Cut

section CutHeights

variable {x₀ ξ x₁ c η : ℝ} {nl nd nc i : ℕ} {a b : ℕ → ℝ}

/-- The cut height of a wire above the node, to the left of the node. -/
theorem cutL_of_lt (hi : i < nl) :
    cutL x₀ ξ x₁ c nl nd nc a b η i = hAt x₀ x₁ c (a i) (b i) :=
  if_pos hi

/-- The cut height of a left leg of the node. -/
theorem cutL_of_mid (h₁ : nl ≤ i) (h₂ : i < nl + nd) :
    cutL x₀ ξ x₁ c nl nd nc a b η i = hAt x₀ ξ c (a i) η := by
  unfold cutL
  rw [if_neg (not_lt.2 h₁), if_pos h₂]

/-- The cut height of a wire below the node, to the left of the node. -/
theorem cutL_of_ge (h : nl + nd ≤ i) :
    cutL x₀ ξ x₁ c nl nd nc a b η i = hAt x₀ x₁ c (a i) (b (i - nd + nc)) := by
  unfold cutL
  rw [if_neg (not_lt.2 ((Nat.le_add_right _ _).trans h)), if_neg (not_lt.2 h)]

/-- The cut height of a wire above the node, to the right of the node. -/
theorem cutR_of_lt (hi : i < nl) :
    cutR x₀ ξ x₁ c nl nd nc a b η i = hAt x₀ x₁ c (a i) (b i) :=
  if_pos hi

/-- The cut height of a right leg of the node. -/
theorem cutR_of_mid (h₁ : nl ≤ i) (h₂ : i < nl + nc) :
    cutR x₀ ξ x₁ c nl nd nc a b η i = hAt ξ x₁ c η (b i) := by
  unfold cutR
  rw [if_neg (not_lt.2 h₁), if_pos h₂]

/-- The cut height of a wire below the node, to the right of the node. -/
theorem cutR_of_ge (h : nl + nc ≤ i) :
    cutR x₀ ξ x₁ c nl nd nc a b η i = hAt x₀ x₁ c (a (i - nc + nd)) (b i) := by
  unfold cutR
  rw [if_neg (not_lt.2 ((Nat.le_add_right _ _).trans h)), if_neg (not_lt.2 h)]

end CutHeights

section Cut

variable {x₀ ξ x₁ c : ℝ} {X Y : List (S.Obj × ℤ)} {l l' : List (S.Obj × ℤ)} {k : Kind S}
  {r r' : List (S.Obj × ℤ)} {a b : ℕ → ℝ} {η : ℝ}

/-- The node of a slab lies below the wires above it. -/
theorem TSlabOK.lt_hAt (h : TSlabOK x₀ ξ x₁ l k r a b η) {i : ℕ} (hi : i < l.length) :
    η < hAt x₀ x₁ ξ (a i) (b i) :=
  (lt_hAt_iff (h.1.trans h.2.1)).2 (h.2.2.2.2.1 i hi)

/-- The node of a slab lies above the wires below it. -/
theorem TSlabOK.hAt_lt (h : TSlabOK x₀ ξ x₁ l k r a b η) {i : ℕ} (hi : i < r.length) :
    hAt x₀ x₁ ξ (a (i + (l.length + k.dom.length))) (b (i + (l.length + k.cod.length))) < η :=
  (hAt_lt_iff (h.1.trans h.2.1)).2 (h.2.2.2.2.2 i hi)

/-- To the left of the node of a slab, the cut heights decrease. -/
theorem TSlabOK.cutL_lt (h : TSlabOK x₀ ξ x₁ l k r a b η) (hc₀ : x₀ < c) (hc₁ : c < ξ) {i j : ℕ}
    (hij : i < j) (hj : j < l.length + k.dom.length + r.length) :
    cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η j <
      cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η i := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hc : c < x₁ := hc₁.trans h.2.1
  have ha := h.2.2.1 i j hij hj
  rcases lt_or_ge j l.length with hjl | hjl
  · rw [cutL_of_lt hjl, cutL_of_lt (hij.trans hjl)]
    exact hAt_lt_hAt_left hc₀.le hc ha (h.2.2.2.1 i j hij (by omega)).le
  rcases lt_or_ge j (l.length + k.dom.length) with hjd | hjd
  · rw [cutL_of_mid hjl hjd]
    rcases lt_or_ge i l.length with hil | hil
    · rw [cutL_of_lt hil, ← hAt_hAt_left hx.ne h.1.ne]
      exact hAt_lt_hAt_left hc₀.le hc₁ ha (h.lt_hAt hil).le
    · rw [cutL_of_mid hil (hij.trans hjd)]
      exact hAt_lt_hAt_left hc₀.le hc₁ ha le_rfl
  · rw [cutL_of_ge hjd]
    rcases lt_or_ge i l.length with hil | hil
    · rw [cutL_of_lt hil]
      exact hAt_lt_hAt_left hc₀.le hc ha (h.2.2.2.1 i (j - k.dom.length + k.cod.length)
        (by omega) (by omega)).le
    rcases lt_or_ge i (l.length + k.dom.length) with hid | hid
    · rw [cutL_of_mid hil hid, ← hAt_hAt_left hx.ne h.1.ne]
      have h6 := h.hAt_lt (i := j - (l.length + k.dom.length)) (by omega)
      rw [show j - (l.length + k.dom.length) + (l.length + k.dom.length) = j by omega,
        show j - (l.length + k.dom.length) + (l.length + k.cod.length) =
          j - k.dom.length + k.cod.length by omega] at h6
      exact hAt_lt_hAt_left hc₀.le hc₁ ha h6.le
    · rw [cutL_of_ge hid]
      exact hAt_lt_hAt_left hc₀.le hc ha (h.2.2.2.1 (i - k.dom.length + k.cod.length)
        (j - k.dom.length + k.cod.length) (by omega) (by omega)).le

/-- The parts of a slab cut to the left of its node satisfy the conditions. -/
theorem TSlabOK.cutL (h : TSlabOK x₀ ξ x₁ l k r a b η) (hc₀ : x₀ < c) (hc₁ : c < ξ) :
    StripOK x₀ c (l.length + k.dom.length + r.length) a
        (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) ∧
      TSlabOK c ξ x₁ l k r (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b η := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hc : c < x₁ := hc₁.trans h.2.1
  refine ⟨⟨hc₀, h.2.2.1, fun i j hij hj => h.cutL_lt hc₀ hc₁ hij hj⟩, hc₁, h.2.1,
    fun i j hij hj => h.cutL_lt hc₀ hc₁ hij hj, h.2.2.2.1, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← lt_hAt_iff hc, cutL_of_lt hi, hAt_hAt_right hx.ne hc.ne]
    exact h.lt_hAt hi
  · rw [← hAt_lt_iff hc, cutL_of_ge (Nat.le_add_left _ _),
      show i + (l.length + k.dom.length) - k.dom.length + k.cod.length =
        i + (l.length + k.cod.length) by omega, hAt_hAt_right hx.ne hc.ne]
    exact h.hAt_lt hi

/-- To the right of the node of a slab, the cut heights decrease. -/
theorem TSlabOK.cutR_lt (h : TSlabOK x₀ ξ x₁ l k r a b η) (hc₀ : ξ < c) (hc₁ : c < x₁) {i j : ℕ}
    (hij : i < j) (hj : j < l.length + k.cod.length + r.length) :
    cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η j <
      cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η i := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hc : x₀ < c := h.1.trans hc₀
  have hb := h.2.2.2.1 i j hij hj
  rcases lt_or_ge j l.length with hjl | hjl
  · rw [cutR_of_lt hjl, cutR_of_lt (hij.trans hjl)]
    exact hAt_lt_hAt_right hc hc₁.le (h.2.2.1 i j hij (by omega)).le hb
  rcases lt_or_ge j (l.length + k.cod.length) with hjd | hjd
  · rw [cutR_of_mid hjl hjd]
    rcases lt_or_ge i l.length with hil | hil
    · rw [cutR_of_lt hil, ← hAt_hAt_right hx.ne h.2.1.ne]
      exact hAt_lt_hAt_right hc₀ hc₁.le (h.lt_hAt hil).le hb
    · rw [cutR_of_mid hil (hij.trans hjd)]
      exact hAt_lt_hAt_right hc₀ hc₁.le le_rfl hb
  · rw [cutR_of_ge hjd]
    rcases lt_or_ge i l.length with hil | hil
    · rw [cutR_of_lt hil]
      exact hAt_lt_hAt_right hc hc₁.le (h.2.2.1 i (j - k.cod.length + k.dom.length)
        (by omega) (by omega)).le hb
    rcases lt_or_ge i (l.length + k.cod.length) with hid | hid
    · rw [cutR_of_mid hil hid, ← hAt_hAt_right hx.ne h.2.1.ne]
      have h6 := h.hAt_lt (i := j - (l.length + k.cod.length)) (by omega)
      rw [show j - (l.length + k.cod.length) + (l.length + k.cod.length) = j by omega,
        show j - (l.length + k.cod.length) + (l.length + k.dom.length) =
          j - k.cod.length + k.dom.length by omega] at h6
      exact hAt_lt_hAt_right hc₀ hc₁.le h6.le hb
    · rw [cutR_of_ge hid]
      exact hAt_lt_hAt_right hc hc₁.le (h.2.2.1 (i - k.cod.length + k.dom.length)
        (j - k.cod.length + k.dom.length) (by omega) (by omega)).le hb

/-- The parts of a slab cut to the right of its node satisfy the conditions. -/
theorem TSlabOK.cutR (h : TSlabOK x₀ ξ x₁ l k r a b η) (hc₀ : ξ < c) (hc₁ : c < x₁) :
    TSlabOK x₀ ξ c l k r a (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) η ∧
      StripOK c x₁ (l.length + k.cod.length + r.length)
        (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hc : x₀ < c := h.1.trans hc₀
  refine ⟨⟨h.1, hc₀, h.2.2.1, fun i j hij hj => h.cutR_lt hc₀ hc₁ hij hj, fun i hi => ?_,
    fun i hi => ?_⟩, hc₁, fun i j hij hj => h.cutR_lt hc₀ hc₁ hij hj, h.2.2.2.1⟩
  · rw [← lt_hAt_iff hc, cutR_of_lt hi, hAt_hAt_left hx.ne hc.ne]
    exact h.lt_hAt hi
  · rw [← hAt_lt_iff hc, cutR_of_ge (Nat.le_add_left _ _),
      show i + (l.length + k.cod.length) - k.cod.length + k.dom.length =
        i + (l.length + k.dom.length) by omega, hAt_hAt_left hx.ne hc.ne]
    exact h.hAt_lt hi

/-- A slab cut along a vertical line to the left of its node: a strip followed by a slab. -/
theorem tslab_cut_left (h : TSlabOK x₀ ξ x₁ l k r a b η) (hc₀ : x₀ < c) (hc₁ : c < ξ) :
    (tslab x₀ ξ x₁ l k r a b η).SamePicture
      ((strip x₀ c (l ++ (k.dom ++ r)) a
          (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η)).comp
        (tslab c ξ x₁ l k r (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b η)) := by
  obtain ⟨hS, hT⟩ := h.cutL hc₀ hc₁
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hS' : StripOK x₀ c (l ++ (k.dom ++ r)).length a
      (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) := by
    rw [List.length_append, List.length_append, ← Nat.add_assoc]
    exact hS
  have h1 : (strip x₀ c (l ++ (k.dom ++ r)) a
      (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) : Diagram S).right =
      (tslab c ξ x₁ l k r (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b η).left :=
    (strip_right hc₀).trans (tslab_left hT).symm
  have h2 : (strip x₀ c (l ++ (k.dom ++ r)) a
      (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) : Diagram S).outs =
      (tslab c ξ x₁ l k r (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b η).ins :=
    (strip_outs hS').trans (tslab_ins hT).symm
  rw [comp_eq _ _ h1 h2]
  refine ⟨(tslab_left h).trans (strip_left hc₀).symm, (tslab_right h).trans (tslab_right hT).symm,
    (tslab_ins h).trans (strip_ins hS').symm, (tslab_outs h).trans (tslab_outs hT).symm,
    fun bx => ?_, fun p w => ?_⟩
  · change bx ∈ (tslab x₀ ξ x₁ l k r a b η).boxes ↔
      bx ∈ (strip x₀ c (l ++ (k.dom ++ r)) a
        (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) : Diagram S).boxes ++
        (tslab c ξ x₁ l k r (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b η).boxes
    rw [tslab_boxes h, tslab_boxes hT, strip_boxes, List.nil_append]
  · change (∃ e ∈ (tslab x₀ ξ x₁ l k r a b η).edges, _) ↔
      ∃ e ∈ (strip x₀ c (l ++ (k.dom ++ r)) a
        (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) : Diagram S).edges ++
        (tslab c ξ x₁ l k r (cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b η).edges, _
    rw [tslab_edges h, tslab_edges hT, strip_edges hS', wires_append, wires_append]
    simp only [exists_mem_append_iff, exists_mem_wires_iff, exists_mem_nodeEdges_legs_iff,
      Nat.add_assoc, Nat.add_comm k.dom.length l.length]
    have e₁ := exists_wires_cut_iff (X := l) (a := a) (b := b)
      (m := cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) (p := p) (w := w)
      hc₀.le (hc₁.trans h.2.1).le hx fun i hi => cutL_of_lt hi
    have e₂ := exists_wires_cut_iff (X := k.dom) (a := fun i => a (i + l.length))
      (b := fun _ => η)
      (m := fun i => cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η (i + l.length))
      (p := p) (w := w) hc₀.le hc₁.le h.1
      fun i hi => cutL_of_mid (Nat.le_add_left _ _) (by omega)
    have e₃ := exists_wires_cut_iff (X := r) (a := fun i => a (i + (l.length + k.dom.length)))
      (b := fun i => b (i + (l.length + k.cod.length)))
      (m := fun i => cutL x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η
        (i + (l.length + k.dom.length)))
      (p := p) (w := w) hc₀.le (hc₁.trans h.2.1).le hx fun i hi => by
        rw [cutL_of_ge (Nat.le_add_left _ _),
          show i + (l.length + k.dom.length) - k.dom.length + k.cod.length =
            i + (l.length + k.cod.length) by omega]
    beta_reduce at e₂ e₃
    rw [e₁, e₂, e₃]
    exact iff_of_eq (by ac_rfl)

/-- A slab cut along a vertical line to the right of its node: a slab followed by a strip. -/
theorem tslab_cut_right (h : TSlabOK x₀ ξ x₁ l k r a b η) (hc₀ : ξ < c) (hc₁ : c < x₁) :
    (tslab x₀ ξ x₁ l k r a b η).SamePicture
      ((tslab x₀ ξ c l k r a (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) η).comp
        (strip c x₁ (l ++ (k.cod ++ r))
          (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b)) := by
  obtain ⟨hT, hS⟩ := h.cutR hc₀ hc₁
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hS' : StripOK c x₁ (l ++ (k.cod ++ r)).length
      (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b := by
    rw [List.length_append, List.length_append, ← Nat.add_assoc]
    exact hS
  have h1 : (tslab x₀ ξ c l k r a
      (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) η).right =
      (strip c x₁ (l ++ (k.cod ++ r))
        (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b : Diagram S).left :=
    (tslab_right hT).trans (strip_left hc₁).symm
  have h2 : (tslab x₀ ξ c l k r a
      (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) η).outs =
      (strip c x₁ (l ++ (k.cod ++ r))
        (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b : Diagram S).ins :=
    (tslab_outs hT).trans (strip_ins hS').symm
  rw [comp_eq _ _ h1 h2]
  refine ⟨(tslab_left h).trans (tslab_left hT).symm, (tslab_right h).trans (strip_right hc₁).symm,
    (tslab_ins h).trans (tslab_ins hT).symm, (tslab_outs h).trans (strip_outs hS').symm,
    fun bx => ?_, fun p w => ?_⟩
  · change bx ∈ (tslab x₀ ξ x₁ l k r a b η).boxes ↔
      bx ∈ (tslab x₀ ξ c l k r a
        (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) η).boxes ++
        (strip c x₁ (l ++ (k.cod ++ r))
          (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b : Diagram S).boxes
    rw [tslab_boxes h, tslab_boxes hT, strip_boxes, List.append_nil]
  · change (∃ e ∈ (tslab x₀ ξ x₁ l k r a b η).edges, _) ↔
      ∃ e ∈ (tslab x₀ ξ c l k r a
        (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) η).edges ++
        (strip c x₁ (l ++ (k.cod ++ r))
          (cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) b : Diagram S).edges, _
    rw [tslab_edges h, tslab_edges hT, strip_edges hS', wires_append, wires_append]
    simp only [exists_mem_append_iff, exists_mem_wires_iff, exists_mem_nodeEdges_legs_iff,
      Nat.add_assoc, Nat.add_comm k.cod.length l.length]
    have e₁ := exists_wires_cut_iff (X := l) (a := a) (b := b)
      (m := cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η) (p := p) (w := w)
      (h.1.trans hc₀).le hc₁.le hx fun i hi => cutR_of_lt hi
    have e₂ := exists_wires_cut_iff (X := k.cod) (a := fun _ => η)
      (b := fun i => b (i + l.length))
      (m := fun i => cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η (i + l.length))
      (p := p) (w := w) hc₀.le hc₁.le h.2.1
      fun i hi => cutR_of_mid (Nat.le_add_left _ _) (by omega)
    have e₃ := exists_wires_cut_iff (X := r) (a := fun i => a (i + (l.length + k.dom.length)))
      (b := fun i => b (i + (l.length + k.cod.length)))
      (m := fun i => cutR x₀ ξ x₁ c l.length k.dom.length k.cod.length a b η
        (i + (l.length + k.cod.length)))
      (p := p) (w := w) (h.1.trans hc₀).le hc₁.le hx fun i hi => by
        rw [cutR_of_ge (Nat.le_add_left _ _),
          show i + (l.length + k.cod.length) - k.cod.length + k.dom.length =
            i + (l.length + k.dom.length) by omega]
    beta_reduce at e₂ e₃
    rw [e₁, e₂, e₃]
    exact iff_of_eq (by ac_rfl)

/-- A slab with more wires above its node is a strip above a slab. -/
theorem tslab_append_left (h : TSlabOK x₀ ξ x₁ (l' ++ l) k r a b η) :
    (tslab x₀ ξ x₁ (l' ++ l) k r a b η).SamePicture
      ((strip x₀ x₁ l' a b).stack
        (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η)) := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hlen : (l' ++ l).length = l'.length + l.length := List.length_append
  have hS : StripOK x₀ x₁ l'.length a b :=
    ⟨hx, fun i j hij hj => h.2.2.1 i j hij (by omega),
      fun i j hij hj => h.2.2.2.1 i j hij (by omega)⟩
  have hT : TSlabOK x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η := by
    refine ⟨h.1, h.2.1, fun i j hij hj => h.2.2.1 (i + l'.length) (j + l'.length) (by omega)
      (by omega), fun i j hij hj => h.2.2.2.1 (i + l'.length) (j + l'.length) (by omega)
      (by omega), fun i hi => h.2.2.2.2.1 (i + l'.length) (by omega), fun i hi => ?_⟩
    have h6 := h.2.2.2.2.2 i hi
    rw [show i + ((l' ++ l).length + k.dom.length) = i + (l.length + k.dom.length) + l'.length by
        omega, show i + ((l' ++ l).length + k.cod.length) =
        i + (l.length + k.cod.length) + l'.length by omega] at h6
    exact h6
  have hl : (strip x₀ x₁ l' a b : Diagram S).left =
      (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).left :=
    (strip_left hx).trans (tslab_left hT).symm
  have hr : (strip x₀ x₁ l' a b : Diagram S).right =
      (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).right :=
    (strip_right hx).trans (tslab_right hT).symm
  have hsep : ∃ α β : ℝ, Separated (strip x₀ x₁ l' a b : Diagram S)
      (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η) α β := by
    obtain ⟨A, B, hA, hB, hA', hB', hη⟩ := exists_line_below (x₀ := x₀) (x₁ := x₁) (ξ := ξ)
      (η := η) (n := l'.length) h.2.2.1 h.2.2.2.1 (by omega) (by omega)
      (fun i hi => h.lt_hAt (by omega))
    refine exists_separated_of_hAt x₀ x₁ A B
      (fun e he p hp => strip_endsAt_above hS hA hB he hp) (fun bx hbx => ?_)
      (fun e he p hp => tslab_endsAt_below hT
        (fun i hi => hA' (i + l'.length) (Nat.le_add_left _ _) (by omega))
        (fun i hi => hB' (i + l'.length) (Nat.le_add_left _ _) (by omega)) hη he hp)
      (fun bx hbx => ?_)
    · rw [strip_boxes] at hbx
      exact absurd hbx List.not_mem_nil
    · rw [tslab_box hT hbx]
      exact hη
  rw [stack_eq _ _ hl hr hsep]
  refine SamePicture.of_mem_iff ((tslab_left h).trans (strip_left hx).symm)
    ((tslab_right h).trans (strip_right hx).symm) ?_ ?_ (fun bx => ?_) (fun e => ?_)
  · change (tslab x₀ ξ x₁ (l' ++ l) k r a b η).ins = (strip x₀ x₁ l' a b : Diagram S).ins ++
      (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).ins
    rw [tslab_ins h, tslab_ins hT, strip_ins hS, List.append_assoc, hts_append]
  · change (tslab x₀ ξ x₁ (l' ++ l) k r a b η).outs = (strip x₀ x₁ l' a b : Diagram S).outs ++
      (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).outs
    rw [tslab_outs h, tslab_outs hT, strip_outs hS, List.append_assoc, hts_append]
  · change bx ∈ (tslab x₀ ξ x₁ (l' ++ l) k r a b η).boxes ↔
      bx ∈ (strip x₀ x₁ l' a b : Diagram S).boxes ++
        (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).boxes
    rw [tslab_boxes h, tslab_boxes hT, strip_boxes, List.nil_append]
  · change e ∈ (tslab x₀ ξ x₁ (l' ++ l) k r a b η).edges ↔
      e ∈ (strip x₀ x₁ l' a b : Diagram S).edges ++
        (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).edges
    rw [tslab_edges h, tslab_edges hT, strip_edges hS, wires_append, List.append_assoc]
    simp only [hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A slab with more wires below its node is a slab above a strip. -/
theorem tslab_append_right (h : TSlabOK x₀ ξ x₁ l k (r ++ r') a b η) :
    (tslab x₀ ξ x₁ l k (r ++ r') a b η).SamePicture
      ((tslab x₀ ξ x₁ l k r a b η).stack
        (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
          fun i => b (i + (l.length + k.cod.length + r.length)))) := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hlen : (r ++ r').length = r.length + r'.length := List.length_append
  have hT : TSlabOK x₀ ξ x₁ l k r a b η :=
    ⟨h.1, h.2.1, fun i j hij hj => h.2.2.1 i j hij (by omega),
      fun i j hij hj => h.2.2.2.1 i j hij (by omega), h.2.2.2.2.1,
      fun i hi => h.2.2.2.2.2 i (by omega)⟩
  have hS : StripOK x₀ x₁ r'.length (fun i => a (i + (l.length + k.dom.length + r.length)))
      fun i => b (i + (l.length + k.cod.length + r.length)) :=
    ⟨hx, fun i j hij hj => h.2.2.1 _ _ (by omega) (by omega),
      fun i j hij hj => h.2.2.2.1 _ _ (by omega) (by omega)⟩
  have hl : (tslab x₀ ξ x₁ l k r a b η).left =
      (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
        fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S).left :=
    (tslab_left hT).trans (strip_left hx).symm
  have hr : (tslab x₀ ξ x₁ l k r a b η).right =
      (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
        fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S).right :=
    (tslab_right hT).trans (strip_right hx).symm
  have hsep : ∃ α β : ℝ, Separated (tslab x₀ ξ x₁ l k r a b η)
      (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
        fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S) α β := by
    obtain ⟨A, B, hA, hB, hA', hB', hη⟩ := exists_line_above (x₀ := x₀) (x₁ := x₁) (ξ := ξ)
      (η := η) (a := a) (b := b) (na := l.length + k.dom.length + r.length)
      (nb := l.length + k.cod.length + r.length) (m := r'.length)
      (fun i j hij hj => h.2.2.1 i j hij (by omega))
      (fun i j hij hj => h.2.2.2.1 i j hij (by omega))
      (fun j hj => by
        have h6 := h.hAt_lt (i := r.length + j) (by omega)
        rw [show r.length + j + (l.length + k.dom.length) =
            j + (l.length + k.dom.length + r.length) by omega,
          show r.length + j + (l.length + k.cod.length) =
            j + (l.length + k.cod.length + r.length) by omega] at h6
        exact h6)
    refine exists_separated_of_hAt x₀ x₁ A B
      (fun e he p hp => tslab_endsAt_above hT hA hB hη he hp) (fun bx hbx => ?_)
      (fun e he p hp => strip_endsAt_below hS hA' hB' he hp) (fun bx hbx => ?_)
    · rw [tslab_box hT hbx]
      exact hη
    · rw [strip_boxes] at hbx
      exact absurd hbx List.not_mem_nil
  rw [stack_eq _ _ hl hr hsep]
  refine SamePicture.of_mem_iff ((tslab_left h).trans (tslab_left hT).symm)
    ((tslab_right h).trans (tslab_right hT).symm) ?_ ?_ (fun bx => ?_) (fun e => ?_)
  · change (tslab x₀ ξ x₁ l k (r ++ r') a b η).ins = (tslab x₀ ξ x₁ l k r a b η).ins ++
      (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
        fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S).ins
    rw [tslab_ins h, tslab_ins hT, strip_ins hS, ← List.append_assoc k.dom, ← List.append_assoc l,
      hts_append]
    simp only [List.length_append, Nat.add_assoc]
  · change (tslab x₀ ξ x₁ l k (r ++ r') a b η).outs = (tslab x₀ ξ x₁ l k r a b η).outs ++
      (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
        fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S).outs
    rw [tslab_outs h, tslab_outs hT, strip_outs hS, ← List.append_assoc k.cod,
      ← List.append_assoc l, hts_append]
    simp only [List.length_append, Nat.add_assoc]
  · change bx ∈ (tslab x₀ ξ x₁ l k (r ++ r') a b η).boxes ↔
      bx ∈ (tslab x₀ ξ x₁ l k r a b η).boxes ++
        (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
          fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S).boxes
    rw [tslab_boxes h, tslab_boxes hT, strip_boxes, List.append_nil]
  · change e ∈ (tslab x₀ ξ x₁ l k (r ++ r') a b η).edges ↔
      e ∈ (tslab x₀ ξ x₁ l k r a b η).edges ++
        (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length)))
          fun i => b (i + (l.length + k.cod.length + r.length)) : Diagram S).edges
    rw [tslab_edges h, tslab_edges hT, strip_edges hS, wires_append]
    simp only [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A slab whose node is a bend on the straight line between its neighbours is a strip. -/
theorem tslab_bend {w : S.Obj × ℤ} (h : TSlabOK x₀ ξ x₁ l (.bend w) r a b η)
    (hη : η = hAt x₀ x₁ ξ (a l.length) (b l.length)) :
    (tslab x₀ ξ x₁ l (.bend w) r a b η).SamePicture (strip x₀ x₁ (l ++ (w :: r)) a b) := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hS : StripOK x₀ x₁ (l ++ ([w] ++ r)).length a b := by
    rw [List.length_append, List.length_append, ← Nat.add_assoc]
    exact ⟨hx, h.2.2.1, h.2.2.2.1⟩
  change (tslab x₀ ξ x₁ l (.bend w) r a b η).SamePicture (strip x₀ x₁ (l ++ ([w] ++ r)) a b)
  refine ⟨(tslab_left h).trans (strip_left hx).symm, (tslab_right h).trans (strip_right hx).symm,
    (tslab_ins h).trans (strip_ins hS).symm, (tslab_outs h).trans (strip_outs hS).symm,
    fun bx => ?_, fun p w' => ?_⟩
  · rw [tslab_boxes h, strip_boxes]
    rfl
  · rw [tslab_edges h, strip_edges hS, wires_append, wires_append]
    change (∃ e ∈ wires x₀ x₁ l a b ++
        (nodeEdges x₀ x₁ (ξ, η) (legs [w] fun i => a (i + l.length))
            (legs [w] fun i => b (i + l.length)) ++
          wires x₀ x₁ r (fun i => a (i + (l.length + [w].length)))
            fun i => b (i + (l.length + [w].length))), _) ↔ _
    simp only [exists_mem_append_iff, exists_mem_wires_iff, exists_mem_nodeEdges_legs_iff,
      Nat.add_assoc, Nat.add_comm [w].length l.length]
    have e₂ := exists_wires_cut_iff (X := [w]) (a := fun i => a (i + l.length))
      (b := fun i => b (i + l.length)) (m := fun _ => η) (p := p) (w := w') h.1.le h.2.1.le hx
      fun i hi => by
        obtain rfl : i = 0 := by simpa using hi
        rw [Nat.zero_add]
        exact hη
    beta_reduce at e₂
    rw [e₂]

end Cut


end Diagram

end Autonomous
