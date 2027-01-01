/-
The upper node on the right of the lower node.
-/
import Canon.Lemmas.Autonomous.TwoNode

/-!
# Two nodes: the lower node first

Two standard slabs side by side, the generator of the first acting below the generator of the
second, are isotopic to the diagram `twoNode` with the upper node on the right of the lower one:
the two parts of `twoNode` are cut along the vertical line between the two nodes, the pieces
are regrouped into two slabs, and the heights on the cutting line are moved to the standard
ones.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

section Heights

variable {x ξ c x₂ η A B : ℝ} {nl nd nc nm i : ℕ} {a b : ℕ → ℝ}

/-- The line through two points at the same height is horizontal. -/
private theorem hAt_self (x₀ x₁ c a : ℝ) : hAt x₀ x₁ c a a = a := by
  simp [hAt]

/-- A slab above the line through `(x, A)` and `(x₂, B)`: to the left of its node, the heights
at which a vertical line meets it are above the line. -/
private theorem lt_cutL_of_lt (h₀ : x < c) (h₁ : c < ξ) (h₂ : ξ < x₂)
    (hA : ∀ j, j < nl + nd + nm → A < a j) (hB : ∀ j, j < nl + nc + nm → B < b j)
    (hη : hAt x x₂ ξ A B < η) (hi : i < nl + nd + nm) :
    hAt x x₂ c A B < cutL x ξ x₂ c nl nd nc a b η i := by
  have hc : c < x₂ := h₁.trans h₂
  rcases lt_or_ge i nl with hl | hl
  · rw [cutL_of_lt hl]
    exact hAt_lt_hAt h₀ hc (hA i hi) (hB i (by omega))
  rcases lt_or_ge i (nl + nd) with hd | hd
  · rw [cutL_of_mid hl hd, ← hAt_hAt_left (h₀.trans hc).ne (h₀.trans h₁).ne c]
    exact hAt_lt_hAt h₀ h₁ (hA i hi) hη
  · rw [cutL_of_ge hd]
    exact hAt_lt_hAt h₀ hc (hA i hi) (hB _ (by omega))

/-- A slab below the line through `(x, A)` and `(x₂, B)`: to the right of its node, the heights
at which a vertical line meets it are below the line. -/
private theorem cutR_lt_of_lt (h₀ : x < ξ) (h₁ : ξ < c) (h₂ : c < x₂)
    (hA : ∀ j, j < nl + nd + nm → a j < A) (hB : ∀ j, j < nl + nc + nm → b j < B)
    (hη : η < hAt x x₂ ξ A B) (hi : i < nl + nc + nm) :
    cutR x ξ x₂ c nl nd nc a b η i < hAt x x₂ c A B := by
  have hc : x < c := h₀.trans h₁
  rcases lt_or_ge i nl with hl | hl
  · rw [cutR_of_lt hl]
    exact hAt_lt_hAt hc h₂ (hA i (by omega)) (hB i hi)
  rcases lt_or_ge i (nl + nc) with hd | hd
  · rw [cutR_of_mid hl hd, ← hAt_hAt_right (hc.trans h₂).ne (h₁.trans h₂).ne c]
    exact hAt_lt_hAt h₁ h₂ hη (hB i hi)
  · rw [cutR_of_ge hd]
    exact hAt_lt_hAt hc h₂ (hA _ (by omega)) (hB i hi)

end Heights

section Regroup

variable {x ξ₁ c ξ₂ x₂ : ℝ} {l m r : List (S.Obj × ℤ)} {k k' : Kind S} {a b : ℕ → ℝ}
  {ηU ηL A B : ℝ} {nin nout : ℕ}

/-- A slab above a slab, separated by the line through `(x, A)` and `(x₂, B)`, the node of the
lower slab to the left of the node of the upper one: cut along a vertical line between the two
nodes, the two slabs show the same picture as two slabs side by side, the first with the lower
node and the second with the upper node. -/
private theorem exists_tslab_comp_tslab_samePicture_stack
    (hnin : nin = l.length + k.dom.length + m.length)
    (hnout : nout = l.length + k.cod.length + m.length)
    (hU : TSlabOK x ξ₂ x₂ l k m a b ηU)
    (hL : TSlabOK x ξ₁ x₂ [] k' r (fun i => a (i + nin)) (fun i => b (i + nout)) ηL)
    (h₁ : ξ₁ < c) (h₂ : c < ξ₂)
    (hAU : ∀ i, i < nin → A < a i) (hBU : ∀ i, i < nout → B < b i)
    (hηU : hAt x x₂ ξ₂ A B < ηU)
    (hAL : ∀ i, i < k'.dom.length + r.length → a (i + nin) < A)
    (hBL : ∀ i, i < k'.cod.length + r.length → b (i + nout) < B)
    (hηL : ηL < hAt x x₂ ξ₁ A B) :
    ∃ b₁ : ℕ → ℝ, TSlabOK x ξ₁ c (l ++ (k.dom ++ m)) k' r a b₁ ηL ∧
      TSlabOK c ξ₂ x₂ l k (m ++ (k'.cod ++ r)) b₁ b ηU ∧
      ((tslab x ξ₁ c (l ++ (k.dom ++ m)) k' r a b₁ ηL).comp
          (tslab c ξ₂ x₂ l k (m ++ (k'.cod ++ r)) b₁ b ηU)).SamePicture
        ((tslab x ξ₂ x₂ l k m a b ηU).stack
          (tslab x ξ₁ x₂ [] k' r (fun i => a (i + nin)) (fun i => b (i + nout)) ηL)) := by
  have hxξ₁ : x < ξ₁ := hL.1
  have hξ₂x : ξ₂ < x₂ := hU.2.1
  have hxc : x < c := hxξ₁.trans h₁
  have hcx : c < x₂ := h₂.trans hξ₂x
  have hxx : x < x₂ := hxc.trans hcx
  have hUc := hU.cutL hxc h₂
  have hLc := hL.cutR h₁ hcx
  have eU := tslab_cut_left hU hxc h₂
  have eL := tslab_cut_right hL h₁ hcx
  -- the heights on the cutting line: above the separating line for the upper slab, below it
  -- for the lower slab
  have F1 : ∀ i, i < nin → hAt x x₂ c A B <
      cutL x ξ₂ x₂ c l.length k.dom.length k.cod.length a b ηU i := fun i hi =>
    lt_cutL_of_lt (nm := m.length) hxc h₂ hξ₂x (fun j hj => hAU j (by omega))
      (fun j hj => hBU j (by omega)) hηU (by omega)
  have F2 : ∀ i, i < k'.cod.length + r.length →
      cutR x ξ₁ x₂ c ([] : List (S.Obj × ℤ)).length k'.dom.length k'.cod.length
        (fun i => a (i + nin)) (fun i => b (i + nout)) ηL i < hAt x x₂ c A B := fun i hi =>
    cutR_lt_of_lt (nm := r.length) hxξ₁ h₁ hcx
      (fun j hj => hAL j (by simpa using hj)) (fun j hj => hBL j (by simpa using hj)) hηL
      (by simpa using hi)
  set cU := cutL x ξ₂ x₂ c l.length k.dom.length k.cod.length a b ηU
  set cL := cutR x ξ₁ x₂ c ([] : List (S.Obj × ℤ)).length k'.dom.length k'.cod.length
    (fun i => a (i + nin)) (fun i => b (i + nout)) ηL
  obtain ⟨b₁, hb₁, hb₁'⟩ :
      ∃ b₁ : ℕ → ℝ, (∀ i, i < nin → b₁ i = cU i) ∧ ∀ i, b₁ (i + nin) = cL i :=
    ⟨fun i => if i < nin then cU i else cL (i - nin), fun i hi => if_pos hi, fun i => by simp⟩
  have hb₁d : ∀ i j, i < j → j < nin + k'.cod.length + r.length → b₁ j < b₁ i := by
    intro i j hij hj
    rcases lt_or_ge j nin with hjn | hjn
    · rw [hb₁ j hjn, hb₁ i (hij.trans hjn)]
      exact hU.cutL_lt hxc h₂ hij (by omega)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + nin := ⟨j - nin, by omega⟩
      rw [hb₁']
      rcases lt_or_ge i nin with hin | hin
      · rw [hb₁ i hin]
        exact (F2 j' (by omega)).trans (F1 i hin)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + nin := ⟨i - nin, by omega⟩
        rw [hb₁']
        exact hL.cutR_lt h₁ hcx (by omega) (by simp only [List.length_nil]; omega)
  have had : ∀ i j, i < j → j < nin + k'.dom.length + r.length → a j < a i := by
    intro i j hij hj
    rcases lt_or_ge j nin with hjn | hjn
    · exact hU.2.2.1 i j hij (by omega)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + nin := ⟨j - nin, by omega⟩
      rcases lt_or_ge i nin with hin | hin
      · exact (hAL j' (by omega)).trans (hAU i hin)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + nin := ⟨i - nin, by omega⟩
        exact hL.2.2.1 i' j' (by omega) (by simp only [List.length_nil]; omega)
  have hbd : ∀ i j, i < j → j < nout + k'.cod.length + r.length → b j < b i := by
    intro i j hij hj
    rcases lt_or_ge j nout with hjn | hjn
    · exact hU.2.2.2.1 i j hij (by omega)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + nout := ⟨j - nout, by omega⟩
      rcases lt_or_ge i nout with hin | hin
      · exact (hBL j' (by omega)).trans (hBU i hin)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + nout := ⟨i - nout, by omega⟩
        exact hL.2.2.2.1 i' j' (by omega) (by simp only [List.length_nil]; omega)
  have hlen : (l ++ (k.dom ++ m)).length = nin := by rw [length_src, hnin]
  have hlen' : (m ++ (k'.cod ++ r)).length = m.length + k'.cod.length + r.length := by
    simp only [List.length_append, add_assoc]
  -- the two slabs side by side
  have hT₁ : TSlabOK x ξ₁ c (l ++ (k.dom ++ m)) k' r a b₁ ηL := by
    refine ⟨hxξ₁, h₁, ?_, ?_, ?_, ?_⟩
    · rw [hlen]
      exact had
    · rw [hlen]
      exact hb₁d
    · rw [hlen]
      intro i hi
      rw [← lt_hAt_iff hxc, hb₁ i hi]
      calc ηL < hAt x x₂ ξ₁ A B := hηL
        _ = hAt x c ξ₁ A (hAt x x₂ c A B) := (hAt_hAt_left hxx.ne hxc.ne ξ₁ A B).symm
        _ < hAt x c ξ₁ (a i) (cU i) := hAt_lt_hAt hxξ₁ h₁ (hAU i hi) (F1 i hi)
    · rw [hlen]
      intro i hi
      have := hLc.1.2.2.2.2.2 i hi
      have e1 : i + (nin + k'.dom.length) = i + k'.dom.length + nin := by omega
      have e2 : i + (nin + k'.cod.length) = i + k'.cod.length + nin := by omega
      rw [e1, e2, hb₁']
      simpa using this
  have hT₂ : TSlabOK c ξ₂ x₂ l k (m ++ (k'.cod ++ r)) b₁ b ηU := by
    refine ⟨h₂, hξ₂x, ?_, ?_, ?_, ?_⟩
    · rw [hlen']
      intro i j hij hj
      exact hb₁d i j hij (by omega)
    · rw [hlen']
      intro i j hij hj
      exact hbd i j hij (by omega)
    · intro i hi
      rw [hb₁ i (by omega)]
      exact hUc.2.2.2.2.2.1 i hi
    · rw [hlen']
      intro i hi
      rcases lt_or_ge i m.length with him | him
      · rw [hb₁ _ (by omega)]
        exact hUc.2.2.2.2.2.2 i him
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + m.length := ⟨i - m.length, by omega⟩
        have e1 : j + m.length + (l.length + k.dom.length) = j + nin := by omega
        have e2 : j + m.length + (l.length + k.cod.length) = j + nout := by omega
        rw [e1, e2, hb₁', ← hAt_lt_iff hcx]
        calc hAt c x₂ ξ₂ (cL j) (b (j + nout))
            < hAt c x₂ ξ₂ (hAt x x₂ c A B) B :=
              hAt_lt_hAt h₂ hξ₂x (F2 j (by omega)) (hBL j (by omega))
          _ = hAt x x₂ ξ₂ A B := hAt_hAt_right hxx.ne hcx.ne ξ₂ A B
          _ < ηU := hηU
  have hS₁ : StripOK x c (l ++ (k.dom ++ m)).length a cU := by
    rw [length_src]
    exact hUc.1
  have hS₂ : StripOK c x₂ ([] ++ (k'.cod ++ r)).length cL fun i => b (i + nout) := by
    rw [length_tgt]
    exact hLc.2
  -- the two slabs one above the other are separated by the line
  have hsep : ∃ α β : ℝ, Separated (tslab x ξ₂ x₂ l k m a b ηU)
      (tslab x ξ₁ x₂ [] k' r (fun i => a (i + nin)) (fun i => b (i + nout)) ηL) α β := by
    refine exists_separated_of_hAt x x₂ A B
      (fun e he p hp => tslab_endsAt_above hU (fun i hi => hAU i (by omega))
        (fun i hi => hBU i (by omega)) hηU he hp) (fun bx hbx => ?_)
      (fun e he p hp => tslab_endsAt_below hL (fun i hi => hAL i (by simpa using hi))
        (fun i hi => hBL i (by simpa using hi)) hηL he hp) (fun bx hbx => ?_)
    · rw [tslab_box hU hbx]
      exact hηU
    · rw [tslab_box hL hbx]
      exact hηL
  -- cut both slabs, then regroup the four pieces
  have eA := SamePicture.stack eU eL ((tslab_left hU).trans (tslab_left hL).symm)
    ((tslab_right hU).trans (tslab_right hL).symm) hsep
  have eB := stack_comp_samePicture (D₁ := strip x c (l ++ (k.dom ++ m)) a cU)
    (D₂ := tslab c ξ₂ x₂ l k m cU b ηU)
    (E₁ := tslab x ξ₁ c [] k' r (fun i => a (i + nin)) cL ηL)
    (E₂ := strip c x₂ ([] ++ (k'.cod ++ r)) cL fun i => b (i + nout))
    ((strip_right hxc).trans (tslab_left hUc.2).symm)
    ((strip_outs hS₁).trans (tslab_ins hUc.2).symm)
    ((tslab_right hLc.1).trans (strip_left hcx).symm)
    ((tslab_outs hLc.1).trans (strip_ins hS₂).symm)
    ((strip_left hxc).trans (tslab_left hLc.1).symm)
    ((tslab_right hUc.2).trans (strip_right hcx).symm)
    (by
      obtain ⟨α, β, hs⟩ := hsep
      exact ⟨α, β, hs.of_samePicture eU eL⟩)
    ((strip_right hxc).trans (tslab_right hLc.1).symm)
  have eC := tslab_append_left (l' := l ++ (k.dom ++ m)) (l := []) (k := k') (r := r) (a := a)
    (b := b₁) (η := ηL) (x₀ := x) (ξ := ξ₁) (x₁ := c) (by rwa [List.append_nil])
  rw [List.append_nil] at eC
  have eC1 : (strip x c (l ++ (k.dom ++ m)) a b₁ : Diagram S) =
      strip x c (l ++ (k.dom ++ m)) a cU :=
    strip_congr fun i hi => ⟨rfl, hb₁ i (hlen ▸ hi)⟩
  have eC2 : tslab x ξ₁ c [] k' r (fun i => a (i + (l ++ (k.dom ++ m)).length))
      (fun i => b₁ (i + (l ++ (k.dom ++ m)).length)) ηL =
      tslab x ξ₁ c [] k' r (fun i => a (i + nin)) cL ηL := by
    rw [hlen]
    exact tslab_congr (fun i _ => rfl) fun i _ => hb₁' i
  rw [eC1, eC2] at eC
  have eD := tslab_append_right (l := l) (k := k) (r := m) (r' := k'.cod ++ r) (a := b₁) (b := b)
    (η := ηU) (x₀ := c) (ξ := ξ₂) (x₁ := x₂) hT₂
  have eD1 : tslab c ξ₂ x₂ l k m b₁ b ηU = tslab c ξ₂ x₂ l k m cU b ηU :=
    tslab_congr (fun i hi => hb₁ i (by omega)) fun i _ => rfl
  have eD2 : (strip c x₂ (k'.cod ++ r)
      (fun i => b₁ (i + (l.length + k.dom.length + m.length)))
      (fun i => b (i + (l.length + k.cod.length + m.length))) : Diagram S) =
      strip c x₂ ([] ++ (k'.cod ++ r)) cL fun i => b (i + nout) := by
    rw [← hnin, ← hnout]
    exact strip_congr fun i _ => ⟨hb₁' i, rfl⟩
  rw [eD1, eD2] at eD
  refine ⟨b₁, hT₁, hT₂, ?_⟩
  have hio : (tslab x ξ₁ c (l ++ (k.dom ++ m)) k' r a b₁ ηL).outs =
      (tslab c ξ₂ x₂ l k (m ++ (k'.cod ++ r)) b₁ b ηU).ins := by
    rw [tslab_outs hT₁, tslab_ins hT₂, List.append_assoc, List.append_assoc]
  exact ((eC.comp eD ((tslab_right hT₁).trans (tslab_left hT₂).symm) hio).trans eB.symm).trans
    eA.symm

end Regroup

/-- Two standard slabs side by side, the generator `g'` of the first acting below the generator
`g` of the second, are isotopic, with the sides kept fixed, to the two nodes one above the other
with the upper node on the right. -/
theorem cslab_comp_cslab_isoRel_twoNode' {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁)
    (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l m r : List S.wordSig.Label)
    (g g' : Gen S.wordSig) :
    ((cslab x ξ₁ x₁ y₀ ⟨l ++ (g.dom ++ m), g', r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l, g, m ++ (g'.cod ++ r)⟩)).IsoRel
      (twoNode x x₂ y₀ l m r g g' ξ₂ ξ₁) := by
  have hxc : x < x₁ := h₀.trans h₁
  have hcx : x₁ < x₂ := h₂.trans h₃
  have hU := twoNodeU_ok (S := S) (hxc.trans h₂) h₃ y₀ l m g
  have hL := twoNodeL_ok (S := S) h₀ (h₁.trans hcx) y₀ (l.length + g.dom.length + m.length)
    (l.length + g.cod.length + m.length) g' r
  -- the heights of the separating line at the two sides
  have hcanon : ∀ n i : ℕ, i < n → y₀ - (n : ℝ) - 1 / 2 < canon y₀ i := by
    intro n i hi
    have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    simp only [canon]
    push_cast at this
    linarith
  have hcanon' : ∀ n i : ℕ, canon y₀ (i + n) < y₀ - (n : ℝ) - 1 / 2 := by
    intro n i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [canon]
    push_cast
    linarith
  have hηU : hAt x x₂ ξ₂ (y₀ - ((l.length + g.dom.length + m.length : ℕ) : ℝ) - 1 / 2)
      (y₀ - ((l.length + g.cod.length + m.length : ℕ) : ℝ) - 1 / 2) <
      y₀ - l.length - 1 / 4 := by
    have := hAt_lt_hAt (hxc.trans h₂) h₃ (a := y₀ - l.length - 1 / 4)
      (a' := y₀ - ((l.length + g.dom.length + m.length : ℕ) : ℝ) - 1 / 2)
      (b := y₀ - l.length - 1 / 4)
      (b' := y₀ - ((l.length + g.cod.length + m.length : ℕ) : ℝ) - 1 / 2)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) g.dom.length,
        Nat.cast_nonneg (α := ℝ) m.length])
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) g.cod.length,
        Nat.cast_nonneg (α := ℝ) m.length])
    rwa [hAt_self] at this
  obtain ⟨b₁, hT₁, hT₂, e⟩ := exists_tslab_comp_tslab_samePicture_stack (c := x₁)
    (nin := l.length + g.dom.length + m.length) (nout := l.length + g.cod.length + m.length)
    rfl rfl hU hL
    h₁ h₂ (hcanon _) (hcanon _) hηU (fun i _ => hcanon' _ i) (fun i _ => hcanon' _ i)
    (hAt_lt_hAt h₀ (h₁.trans hcx) (by linarith) (by linarith))
  -- move the heights on the cutting line and the two nodes to the standard ones
  have mv := tslab_comp_tslab_movesRel hT₁ hT₂
    (tslabOK_cslab h₀ h₁ y₀ ⟨l ++ (g.dom ++ m), g', r⟩)
    (tslabOK_cslab h₂ h₃ y₀ ⟨l, g, m ++ (g'.cod ++ r)⟩)
    ((List.append_assoc l (g.dom ++ m) (g'.cod ++ r)).trans
      (congrArg (l ++ ·) (List.append_assoc g.dom m (g'.cod ++ r))))
  exact mv.isoRel.symm.trans e.isoRel

end Diagram

end Autonomous
