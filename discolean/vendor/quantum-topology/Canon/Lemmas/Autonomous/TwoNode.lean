/-
Two nodes, one above the other, and the motion of the two nodes past each other.
-/
import Canon.Lemmas.Autonomous.Chain

/-!
# Two nodes, one above the other

`twoNode x x₂ y₀ l m r g g' ξ ξ'` is the diagram between the sides `x < x₂` with the node of the
generator `g` at the abscissa `ξ` and, below it, the node of the generator `g'` at the abscissa
`ξ'`; the wires `l` pass above the first node, the wires `m` between the two nodes and the wires
`r` below the second node.  Inputs and outputs are at the standard heights below `y₀`.  The two
abscissas are independent, so the two nodes can be moved past each other.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

/-- The upper part of `twoNode`: the wires `l`, the node of `g` at the abscissa `ξ`, the
wires `m`. -/
noncomputable def twoNodeU (x x₂ y₀ : ℝ) (l m : List S.wordSig.Label) (g : Gen S.wordSig) (ξ : ℝ) :
    Diagram S :=
  tslab x ξ x₂ l (.gen g) m (canon y₀) (canon y₀) (y₀ - l.length - 1 / 4)

/-- The lower part of `twoNode`: the node of `g'` at the abscissa `ξ'` and the wires `r`; its
inputs are at the standard heights from the `nin`-th on and its outputs from the `nout`-th on.
The node lies a quarter below the line through `(x, y₀ - nin - 1/2)` and
`(x₂, y₀ - nout - 1/2)`, which separates the two parts. -/
noncomputable def twoNodeL (x x₂ y₀ : ℝ) (nin nout : ℕ) (g' : Gen S.wordSig)
    (r : List S.wordSig.Label) (ξ' : ℝ) : Diagram S :=
  tslab x ξ' x₂ [] (.gen g') r (fun i => canon y₀ (i + nin)) (fun i => canon y₀ (i + nout))
    (hAt x x₂ ξ' (y₀ - nin - 3 / 4) (y₀ - nout - 3 / 4))

/-- Two nodes, the node of `g` at the abscissa `ξ` above the node of `g'` at the abscissa
`ξ'`. -/
noncomputable def twoNode (x x₂ y₀ : ℝ) (l m r : List S.wordSig.Label) (g g' : Gen S.wordSig)
    (ξ ξ' : ℝ) : Diagram S :=
  (twoNodeU x x₂ y₀ l m g ξ).stack
    (twoNodeL x x₂ y₀ (l.length + g.dom.length + m.length) (l.length + g.cod.length + m.length)
      g' r ξ')

variable {x x₂ y₀ ξ ξ' ζ ζ' : ℝ} {l m r : List S.wordSig.Label} {g g' : Gen S.wordSig}

/-- The upper part satisfies the conditions on a slab. -/
theorem twoNodeU_ok (h₀ : x < ξ) (h₁ : ξ < x₂) (y₀ : ℝ) (l m : List S.wordSig.Label)
    (g : Gen S.wordSig) :
    TSlabOK x ξ x₂ l (.gen g) m (canon y₀) (canon y₀) (y₀ - l.length - 1 / 4) := by
  have e : ∀ η : ℝ, η * (x₂ - x) = η * (x₂ - ξ) + η * (ξ - x) := fun η => by ring
  refine ⟨h₀, h₁, canon_decr y₀ _, canon_decr y₀ _, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : (i : ℝ) + 1 ≤ l.length := by exact_mod_cast hi
    have hlt : y₀ - l.length - 1 / 4 < canon y₀ i := by
      simp only [canon]
      linarith
    rw [e]
    exact add_lt_add (mul_lt_mul_of_pos_right hlt (sub_pos.2 h₁))
      (mul_lt_mul_of_pos_right hlt (sub_pos.2 h₀))
  · have hlt : ∀ n : ℕ, canon y₀ (i + (l.length + n)) < y₀ - l.length - 1 / 4 := by
      intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      simp only [canon]
      push_cast
      linarith
    rw [e]
    exact add_lt_add (mul_lt_mul_of_pos_right (hlt _) (sub_pos.2 h₁))
      (mul_lt_mul_of_pos_right (hlt _) (sub_pos.2 h₀))

/-- The lower part satisfies the conditions on a slab. -/
theorem twoNodeL_ok (h₀ : x < ξ') (h₁ : ξ' < x₂) (y₀ : ℝ) (nin nout : ℕ) (g' : Gen S.wordSig)
    (r : List S.wordSig.Label) :
    TSlabOK x ξ' x₂ [] (.gen g') r (fun i => canon y₀ (i + nin)) (fun i => canon y₀ (i + nout))
      (hAt x x₂ ξ' (y₀ - nin - 3 / 4) (y₀ - nout - 3 / 4)) := by
  have hlt : x < x₂ := h₀.trans h₁
  have hdecr : ∀ n : ℕ, ∀ i j : ℕ, i < j → canon y₀ (j + n) < canon y₀ (i + n) := by
    intro n i j hij
    have : (i : ℝ) < j := by exact_mod_cast hij
    simp only [canon]
    push_cast
    linarith
  have hbelow : ∀ i k n : ℕ, canon y₀ (i + (0 + k) + n) < y₀ - n - 3 / 4 := by
    intro i k n
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    simp only [canon]
    push_cast
    linarith
  refine ⟨h₀, h₁, fun i j hij _ => hdecr nin i j hij, fun i j hij _ => hdecr nout i j hij,
    fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => ?_⟩
  rw [hAt_mul hlt.ne]
  exact add_lt_add (mul_lt_mul_of_pos_right (hbelow i _ nin) (sub_pos.2 h₁))
    (mul_lt_mul_of_pos_right (hbelow i _ nout) (sub_pos.2 h₀))

/-- The two parts are separated by the line through `(x, y₀ - nin - 1/2)` and
`(x₂, y₀ - nout - 1/2)`. -/
theorem twoNode_separated (h₀ : x < ξ) (h₁ : ξ < x₂) (h₀' : x < ξ') (h₁' : ξ' < x₂) (y₀ : ℝ)
    (l m r : List S.wordSig.Label) (g g' : Gen S.wordSig) :
    ∃ α β : ℝ, (α * x + β = y₀ - (l.length + g.dom.length + m.length : ℕ) - 1 / 2 ∧
      α * x₂ + β = y₀ - (l.length + g.cod.length + m.length : ℕ) - 1 / 2) ∧
      Separated (twoNodeU x x₂ y₀ l m g ξ)
        (twoNodeL x x₂ y₀ (l.length + g.dom.length + m.length)
          (l.length + g.cod.length + m.length) g' r ξ') α β := by
  have hlt : x < x₂ := h₀.trans h₁
  have hpos : 0 < x₂ - x := sub_pos.2 hlt
  have hU := twoNodeU_ok h₀ h₁ y₀ l m g
  have hL := twoNodeL_ok h₀' h₁' y₀ (l.length + g.dom.length + m.length)
    (l.length + g.cod.length + m.length) g' r
  obtain ⟨α, β, hA, hB, hline⟩ := exists_line_through_height hlt
    (y₀ - (l.length + g.dom.length + m.length : ℕ) - 1 / 2)
    (y₀ - (l.length + g.cod.length + m.length : ℕ) - 1 / 2)
  -- the upper node lies above the line
  have hnodeU : α * ξ + β < y₀ - l.length - 1 / 4 := by
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    have e : (y₀ - l.length - 1 / 4) * (x₂ - x) =
        (y₀ - l.length - 1 / 4) * (x₂ - ξ) + (y₀ - l.length - 1 / 4) * (ξ - x) := by ring
    have hd : (0 : ℝ) ≤ (g.dom.length : ℝ) := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ (g.cod.length : ℝ) := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ (m.length : ℝ) := Nat.cast_nonneg _
    rw [hline, e]
    refine add_lt_add (mul_lt_mul_of_pos_right ?_ (sub_pos.2 h₁))
      (mul_lt_mul_of_pos_right ?_ (sub_pos.2 h₀))
    · push_cast
      linarith
    · push_cast
      linarith
  -- the lower node lies below the line
  have hnodeL : hAt x x₂ ξ' (y₀ - (l.length + g.dom.length + m.length : ℕ) - 3 / 4)
      (y₀ - (l.length + g.cod.length + m.length : ℕ) - 3 / 4) < α * ξ' + β := by
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    rw [hline, hAt_mul hlt.ne]
    refine add_lt_add (mul_lt_mul_of_pos_right ?_ (sub_pos.2 h₁'))
      (mul_lt_mul_of_pos_right ?_ (sub_pos.2 h₀'))
    · linarith
    · linarith
  refine ⟨α, β, ⟨hA, hB⟩, ?_, ?_, ?_, ?_⟩
  · intro e he p hp
    rcases tslab_endsAt hU he hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hnodeU
    · have hi' : ((i + 1 : ℕ) : ℝ) ≤ ((l.length + g.dom.length + m.length : ℕ) : ℝ) :=
        Nat.cast_le.2 hi
      show α * x + β < canon y₀ i
      rw [hA]
      simp only [canon]
      push_cast at hi' ⊢
      linarith
    · have hi' : ((i + 1 : ℕ) : ℝ) ≤ ((l.length + g.cod.length + m.length : ℕ) : ℝ) :=
        Nat.cast_le.2 hi
      show α * x₂ + β < canon y₀ i
      rw [hB]
      simp only [canon]
      push_cast at hi' ⊢
      linarith
  · intro b hb
    rw [tslab_box hU hb]
    exact hnodeU
  · intro e he p hp
    rcases tslab_endsAt hL he hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hnodeL
    · have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      show canon y₀ (i + (l.length + g.dom.length + m.length)) < α * x + β
      rw [hA]
      simp only [canon]
      push_cast
      linarith
    · have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      show canon y₀ (i + (l.length + g.cod.length + m.length)) < α * x₂ + β
      rw [hB]
      simp only [canon]
      push_cast
      linarith
  · intro b hb
    rw [tslab_box hL hb]
    exact hnodeL

/-- The sides, inputs and outputs of `twoNode`. -/
theorem twoNode_frame (h₀ : x < ξ) (h₁ : ξ < x₂) (h₀' : x < ξ') (h₁' : ξ' < x₂) (y₀ : ℝ)
    (l m r : List S.wordSig.Label) (g g' : Gen S.wordSig) :
    (twoNode x x₂ y₀ l m r g g' ξ ξ').left = x ∧ (twoNode x x₂ y₀ l m r g g' ξ ξ').right = x₂ ∧
      (twoNode x x₂ y₀ l m r g g' ξ ξ').ins =
        hts (l ++ (g.dom ++ (m ++ (g'.dom ++ r)))) (canon y₀) ∧
      (twoNode x x₂ y₀ l m r g g' ξ ξ').outs =
        hts (l ++ (g.cod ++ (m ++ (g'.cod ++ r)))) (canon y₀) := by
  have hU := twoNodeU_ok h₀ h₁ y₀ l m g
  have hL := twoNodeL_ok h₀' h₁' y₀ (l.length + g.dom.length + m.length)
    (l.length + g.cod.length + m.length) g' r
  obtain ⟨α, β, -, hsep⟩ := twoNode_separated h₀ h₁ h₀' h₁' y₀ l m r g g'
  obtain ⟨d1, d2, -, -, d5, d6⟩ := stack_data ((tslab_left hU).trans (tslab_left hL).symm)
    ((tslab_right hU).trans (tslab_right hL).symm) ⟨α, β, hsep⟩
  refine ⟨d1.trans (tslab_left hU), d2.trans (tslab_right hU), ?_, ?_⟩
  · refine d5.trans ?_
    rw [← List.append_assoc g.dom m, ← List.append_assoc l (g.dom ++ m)]
    refine Eq.trans ?_ (hts_append (l ++ (g.dom ++ m)) (g'.dom ++ r) (canon y₀)).symm
    refine congrArg₂ (· ++ ·) (tslab_ins hU) ((tslab_ins hL).trans ?_)
    refine hts_eq_hts_iff.2 fun i _ => ?_
    show canon y₀ (i + (l.length + g.dom.length + m.length)) =
      canon y₀ (i + (l ++ (g.dom ++ m)).length)
    simp only [List.length_append, Nat.add_assoc]
  · refine d6.trans ?_
    rw [← List.append_assoc g.cod m, ← List.append_assoc l (g.cod ++ m)]
    refine Eq.trans ?_ (hts_append (l ++ (g.cod ++ m)) (g'.cod ++ r) (canon y₀)).symm
    refine congrArg₂ (· ++ ·) (tslab_outs hU) ((tslab_outs hL).trans ?_)
    refine hts_eq_hts_iff.2 fun i _ => ?_
    show canon y₀ (i + (l.length + g.cod.length + m.length)) =
      canon y₀ (i + (l ++ (g.cod ++ m)).length)
    simp only [List.length_append, Nat.add_assoc]

/-- The two nodes may be moved to any other abscissas, independently, the sides being kept
fixed. -/
theorem twoNode_movesRel (h₀ : x < ξ) (h₁ : ξ < x₂) (h₀' : x < ξ') (h₁' : ξ' < x₂)
    (k₀ : x < ζ) (k₁ : ζ < x₂) (k₀' : x < ζ') (k₁' : ζ' < x₂) (y₀ : ℝ)
    (l m r : List S.wordSig.Label) (g g' : Gen S.wordSig) :
    (twoNode x x₂ y₀ l m r g g' ξ ξ').MovesRel (twoNode x x₂ y₀ l m r g g' ζ ζ') := by
  -- the abscissas of the two nodes stay between the sides at every time
  have lo : ∀ {u v : ℝ}, x < u → x < v → ∀ t, x < (1 - clamp01 t) * u + clamp01 t * v := by
    intro u v hu hv t
    have := lerp_pos (clamp01_nonneg t) (clamp01_le_one t) (sub_pos.2 hu) (sub_pos.2 hv)
    linarith
  have hi : ∀ {u v : ℝ}, u < x₂ → v < x₂ → ∀ t, (1 - clamp01 t) * u + clamp01 t * v < x₂ := by
    intro u v hu hv t
    have := lerp_pos (clamp01_nonneg t) (clamp01_le_one t) (sub_pos.2 hu) (sub_pos.2 hv)
    linarith
  have hcont : ∀ A B : ℝ, Continuous fun c => hAt x x₂ c A B := by
    intro A B
    unfold hAt
    fun_prop
  have hU : IsContFamily fun t : ℝ =>
      twoNodeU (S := S) x x₂ y₀ l m g ((1 - clamp01 t) * ξ + clamp01 t * ζ) :=
    isContFamily_tslab l (.gen g) m (x₀ := fun _ => x) (x₁ := fun _ => x₂)
      (η := fun _ => y₀ - l.length - 1 / 4) (a := fun _ => canon y₀) (b := fun _ => canon y₀)
      continuous_const (continuous_lerp ξ ζ) continuous_const continuous_const
      (fun _ => continuous_const) (fun _ => continuous_const)
      fun t => twoNodeU_ok (lo h₀ k₀ t) (hi h₁ k₁ t) y₀ l m g
  have hL : IsContFamily fun t : ℝ =>
      twoNodeL (S := S) x x₂ y₀ (l.length + g.dom.length + m.length)
        (l.length + g.cod.length + m.length) g' r ((1 - clamp01 t) * ξ' + clamp01 t * ζ') :=
    isContFamily_tslab [] (.gen g') r (x₀ := fun _ => x) (x₁ := fun _ => x₂)
      (a := fun _ i => canon y₀ (i + (l.length + g.dom.length + m.length)))
      (b := fun _ i => canon y₀ (i + (l.length + g.cod.length + m.length)))
      continuous_const (continuous_lerp ξ' ζ') continuous_const
      ((hcont _ _).comp (continuous_lerp ξ' ζ')) (fun _ => continuous_const)
      (fun _ => continuous_const) fun t => twoNodeL_ok (lo h₀' k₀' t) (hi h₁' k₁' t) y₀ _ _ g' r
  have hF : IsContFamily fun t : ℝ => twoNode x x₂ y₀ l m r g g'
      ((1 - clamp01 t) * ξ + clamp01 t * ζ) ((1 - clamp01 t) * ξ' + clamp01 t * ζ') :=
    hU.stack hL
      (fun t => (tslab_left (twoNodeU_ok (lo h₀ k₀ t) (hi h₁ k₁ t) y₀ l m g)).trans
        (tslab_left (twoNodeL_ok (lo h₀' k₀' t) (hi h₁' k₁' t) y₀ _ _ g' r)).symm)
      (fun t => (tslab_right (twoNodeU_ok (lo h₀ k₀ t) (hi h₁ k₁ t) y₀ l m g)).trans
        (tslab_right (twoNodeL_ok (lo h₀' k₀' t) (hi h₁' k₁' t) y₀ _ _ g' r)).symm)
      fun t => by
        obtain ⟨α, β, -, h⟩ := twoNode_separated (lo h₀ k₀ t) (hi h₁ k₁ t) (lo h₀' k₀' t)
          (hi h₁' k₁' t) y₀ l m r g g'
        exact ⟨α, β, h⟩
  have hmove := movesRel_of_isContFamily hF fun t => by
    obtain ⟨a1, a2, a3, a4⟩ := twoNode_frame (lo h₀ k₀ t) (hi h₁ k₁ t) (lo h₀' k₀' t)
      (hi h₁' k₁' t) y₀ l m r g g'
    obtain ⟨c1, c2, c3, c4⟩ := twoNode_frame (lo h₀ k₀ 0) (hi h₁ k₁ 0) (lo h₀' k₀' 0)
      (hi h₁' k₁' 0) y₀ l m r g g'
    exact ⟨a1.trans c1.symm, a2.trans c2.symm, a3.trans c3.symm, a4.trans c4.symm⟩
  simpa using hmove

end Diagram

end Autonomous
