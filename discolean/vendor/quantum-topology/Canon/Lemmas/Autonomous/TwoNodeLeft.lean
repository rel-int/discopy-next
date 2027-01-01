/-
The upper node on the left of the lower node.
-/
import Canon.Lemmas.Autonomous.TwoNode

/-!
# Two nodes: the upper node first

Two standard slabs side by side, the first acting above the second, are isotopic with the sides
kept fixed to the diagram with the two nodes one above the other, the upper node on the left.
The diagram with the two nodes is cut along the vertical line between the two slabs; the
heights at which this line meets the wires are the function `seamL` of this file.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

section Heights

variable {x ξ₁ c ξ₂ x₂ : ℝ}

/-- A line with both ends at the same height has that height everywhere. -/
private theorem hAt_const (x₀ x₁ c a : ℝ) : hAt x₀ x₁ c a a = a := by
  simp [hAt]

/-- The standard height of a strand before the `n`-th lies above the level half a unit below
the `n`-th gap. -/
private theorem lt_canon_of_lt {y₀ : ℝ} {i n : ℕ} (h : i < n) :
    y₀ - n - 1 / 2 < canon y₀ i := by
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
  simp only [canon]
  linarith

/-- The standard height of a strand from the `n`-th on lies below the level half a unit below
the `n`-th gap. -/
private theorem canon_lt_of_le {y₀ : ℝ} {i n : ℕ} (h : n ≤ i) :
    canon y₀ i < y₀ - n - 1 / 2 := by
  have : (n : ℝ) ≤ i := by exact_mod_cast h
  simp only [canon]
  linarith

/-- The heights at which the vertical line `x = c` meets the diagram with two nodes, the upper
node at an abscissa to the left of `c` and the lower node to the right of `c`: `nl` wires
above the upper node, which has `nd` left legs and `nc` right legs, `nm` wires between the two
nodes, then the left legs of the lower node, which has `nd'` left legs and `nc'` right legs,
and the wires below it. -/
private noncomputable def seamL (x ξ₁ c ξ₂ x₂ y₀ : ℝ) (nl nd nc nm nd' nc' : ℕ) : ℕ → ℝ :=
  fun i =>
    if i < nl + nc + nm then
      cutR x ξ₁ x₂ c nl nd nc (canon y₀) (canon y₀) (y₀ - nl - 1 / 4) i
    else
      cutL x ξ₂ x₂ c 0 nd' nc' (fun i => canon y₀ (i + (nl + nd + nm)))
        (fun i => canon y₀ (i + (nl + nc + nm)))
        (hAt x x₂ ξ₂ (y₀ - (nl + nd + nm : ℕ) - 3 / 4) (y₀ - (nl + nc + nm : ℕ) - 3 / 4))
        (i - (nl + nc + nm))

variable (y₀ : ℝ) (nl nd nc nm nd' nc' : ℕ)

/-- The first `nl + nc + nm` heights of `seamL` are those of the cut to the right of the upper node.
-/
private theorem seamL_of_lt {i : ℕ} (h : i < nl + nc + nm) :
    seamL x ξ₁ c ξ₂ x₂ y₀ nl nd nc nm nd' nc' i =
      cutR x ξ₁ x₂ c nl nd nc (canon y₀) (canon y₀) (y₀ - nl - 1 / 4) i :=
  if_pos h

/-- From the index `nl + nc + nm` on, the heights of `seamL` are those of the cut to the left of the
lower node. -/
private theorem seamL_add (i : ℕ) :
    seamL x ξ₁ c ξ₂ x₂ y₀ nl nd nc nm nd' nc' (i + (nl + nc + nm)) =
      cutL x ξ₂ x₂ c 0 nd' nc' (fun i => canon y₀ (i + (nl + nd + nm)))
        (fun i => canon y₀ (i + (nl + nc + nm)))
        (hAt x x₂ ξ₂ (y₀ - (nl + nd + nm : ℕ) - 3 / 4) (y₀ - (nl + nc + nm : ℕ) - 3 / 4)) i := by
  unfold seamL
  rw [if_neg (by omega), Nat.add_sub_cancel]

/-- The upper node lies above the separating line. -/
private theorem sep_lt_upper_node (h₀ : x < ξ₁) (h₁ : ξ₁ < x₂) :
    hAt x x₂ ξ₁ (y₀ - (nl + nd + nm : ℕ) - 1 / 2) (y₀ - (nl + nc + nm : ℕ) - 1 / 2) <
      y₀ - nl - 1 / 4 := by
  have e := hAt_lt_hAt (a' := y₀ - (nl + nd + nm : ℕ) - 1 / 2)
    (b' := y₀ - (nl + nc + nm : ℕ) - 1 / 2) (a := y₀ - nl - 1 / 4) (b := y₀ - nl - 1 / 4) h₀ h₁
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) nd, Nat.cast_nonneg (α := ℝ) nm])
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) nc, Nat.cast_nonneg (α := ℝ) nm])
  rwa [hAt_const] at e

/-- The lower node lies below the separating line. -/
private theorem lower_node_lt_sep (h₀ : x < ξ₂) (h₁ : ξ₂ < x₂) :
    hAt x x₂ ξ₂ (y₀ - (nl + nd + nm : ℕ) - 3 / 4) (y₀ - (nl + nc + nm : ℕ) - 3 / 4) <
      hAt x x₂ ξ₂ (y₀ - (nl + nd + nm : ℕ) - 1 / 2) (y₀ - (nl + nc + nm : ℕ) - 1 / 2) :=
  hAt_lt_hAt h₀ h₁ (by linarith) (by linarith)

/-- On the line `x = c` the wires and right legs of the upper part lie above the separating
line. -/
private theorem sep_lt_seamL (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < x₂) {i : ℕ}
    (hi : i < nl + nc + nm) :
    hAt x x₂ c (y₀ - (nl + nd + nm : ℕ) - 1 / 2) (y₀ - (nl + nc + nm : ℕ) - 1 / 2) <
      seamL x ξ₁ c ξ₂ x₂ y₀ nl nd nc nm nd' nc' i := by
  rw [seamL_of_lt _ _ _ _ _ _ _ hi]
  rcases lt_or_ge i nl with h | h
  · rw [cutR_of_lt h]
    exact hAt_lt_hAt (h₀.trans h₁) h₂ (lt_canon_of_lt (by omega)) (lt_canon_of_lt (by omega))
  rcases lt_or_ge i (nl + nc) with h' | h'
  · rw [cutR_of_mid h h', ← hAt_hAt_right (ξ := ξ₁) (h₀.trans (h₁.trans h₂)).ne (h₁.trans h₂).ne c]
    exact hAt_lt_hAt h₁ h₂ (sep_lt_upper_node y₀ nl nd nc nm h₀ (h₁.trans h₂))
      (lt_canon_of_lt (by omega))
  · rw [cutR_of_ge h']
    exact hAt_lt_hAt (h₀.trans h₁) h₂ (lt_canon_of_lt (by omega)) (lt_canon_of_lt (by omega))

/-- On the line `x = c` the left legs of the lower node and the wires below it lie below the
separating line. -/
private theorem seamL_lt_sep (h₀ : x < c) (h₁ : c < ξ₂) (h₂ : ξ₂ < x₂) (i : ℕ) :
    seamL x ξ₁ c ξ₂ x₂ y₀ nl nd nc nm nd' nc' (i + (nl + nc + nm)) <
      hAt x x₂ c (y₀ - (nl + nd + nm : ℕ) - 1 / 2) (y₀ - (nl + nc + nm : ℕ) - 1 / 2) := by
  rw [seamL_add]
  rcases lt_or_ge i (0 + nd') with h | h
  · rw [cutL_of_mid (Nat.zero_le i) h,
      ← hAt_hAt_left (ξ := ξ₂) (h₀.trans (h₁.trans h₂)).ne (h₀.trans h₁).ne c]
    exact hAt_lt_hAt h₀ h₁ (canon_lt_of_le (by omega))
      (lower_node_lt_sep y₀ nl nd nc nm (h₀.trans h₁) h₂)
  · rw [cutL_of_ge h]
    exact hAt_lt_hAt h₀ (h₁.trans h₂) (canon_lt_of_le (by omega)) (canon_lt_of_le (by omega))

end Heights

section Regroup

variable {x ξ₁ c ξ₂ x₂ : ℝ} {l m r : List (S.Obj × ℤ)} {k k' : Kind S}
  {a b a' b' A B s : ℕ → ℝ} {η θ α β : ℝ}

/-- A slab above a slab, the upper node to the left of the lower node, cut along a vertical
line between the two nodes and regrouped: a slab with the upper node and all the wires below
it, followed by a slab with the lower node and all the wires above it. -/
private theorem stack_samePicture_comp_of_lt (hU : TSlabOK x ξ₁ x₂ l k m a b η)
    (hL : TSlabOK x ξ₂ x₂ [] k' r a' b' θ) (h₁ : ξ₁ < c) (h₂ : c < ξ₂)
    (hsep : Separated (tslab x ξ₁ x₂ l k m a b η) (tslab x ξ₂ x₂ [] k' r a' b' θ) α β)
    (hT₁ : TSlabOK x ξ₁ c l k (m ++ (k'.dom ++ r)) A s η)
    (hT₂ : TSlabOK c ξ₂ x₂ (l ++ (k.cod ++ m)) k' r s B θ)
    (hA : ∀ i, i < l.length + k.dom.length + m.length → A i = a i)
    (hA' : ∀ i, i < k'.dom.length + r.length →
      A (i + (l.length + k.dom.length + m.length)) = a' i)
    (hs : ∀ i, i < l.length + k.cod.length + m.length →
      s i = cutR x ξ₁ x₂ c l.length k.dom.length k.cod.length a b η i)
    (hs' : ∀ i, i < k'.dom.length + r.length →
      s (i + (l.length + k.cod.length + m.length)) =
        cutL x ξ₂ x₂ c 0 k'.dom.length k'.cod.length a' b' θ i)
    (hB : ∀ i, i < l.length + k.cod.length + m.length → B i = b i)
    (hB' : ∀ i, i < k'.cod.length + r.length →
      B (i + (l.length + k.cod.length + m.length)) = b' i) :
    ((tslab x ξ₁ x₂ l k m a b η).stack (tslab x ξ₂ x₂ [] k' r a' b' θ)).SamePicture
      ((tslab x ξ₁ c l k (m ++ (k'.dom ++ r)) A s η).comp
        (tslab c ξ₂ x₂ (l ++ (k.cod ++ m)) k' r s B θ)) := by
  have hc₂ : c < x₂ := h₂.trans hL.2.1
  have hc₀ : x < c := hU.1.trans h₁
  have hUc := hU.cutR h₁ hc₂
  have hLc := hL.cutL hc₀ h₂
  have eU := tslab_cut_right hU h₁ hc₂
  have eL := tslab_cut_left hL hc₀ h₂
  have hUs : StripOK c x₂ (l ++ (k.cod ++ m)).length
      (cutR x ξ₁ x₂ c l.length k.dom.length k.cod.length a b η) b := by
    rw [length_tgt]
    exact hUc.2
  have hLs : StripOK x c (([] : List (S.Obj × ℤ)) ++ (k'.dom ++ r)).length a'
      (cutL x ξ₂ x₂ c ([] : List (S.Obj × ℤ)).length k'.dom.length k'.cod.length a' b' θ) := by
    rw [length_src]
    exact hLc.1
  -- the two nodes, cut along the line `x = c`
  have e1 := SamePicture.stack eU eL ((tslab_left hU).trans (tslab_left hL).symm)
    ((tslab_right hU).trans (tslab_right hL).symm) ⟨α, β, hsep⟩
  -- the two composites stacked, as the composite of the two stacks
  have e2 := stack_comp_samePicture
    ((tslab_right hUc.1).trans (strip_left hUs.1).symm)
    ((tslab_outs hUc.1).trans (strip_ins hUs).symm)
    ((strip_right hLs.1).trans (tslab_left hLc.2).symm)
    ((strip_outs hLs).trans (tslab_ins hLc.2).symm)
    ((tslab_left hUc.1).trans (strip_left hLs.1).symm)
    ((strip_right hUs.1).trans (tslab_right hLc.2).symm)
    ⟨α, β, hsep.of_samePicture eU eL⟩
    ((tslab_right hUc.1).trans (strip_right hLs.1).symm)
  -- the first stack is the first large slab
  have c1 := tslab_append_right hT₁
  rw [tslab_congr (a' := a)
      (b' := cutR x ξ₁ x₂ c l.length k.dom.length k.cod.length a b η) hA hs,
    strip_congr (a' := a')
      (b' := cutL x ξ₂ x₂ c ([] : List (S.Obj × ℤ)).length k'.dom.length k'.cod.length a' b' θ)
      (fun i hi => ⟨hA' i (by simpa using hi), hs' i (by simpa using hi)⟩)] at c1
  -- the second stack is the second large slab
  have hT₂' : TSlabOK c ξ₂ x₂ ((l ++ (k.cod ++ m)) ++ []) k' r s B θ := by
    rw [List.append_nil]
    exact hT₂
  have c2 := tslab_append_left hT₂'
  rw [List.append_nil, strip_congr
      (a' := cutR x ξ₁ x₂ c l.length k.dom.length k.cod.length a b η) (b' := b)
      (fun i hi => ⟨hs i (by rwa [length_tgt] at hi), hB i (by rwa [length_tgt] at hi)⟩),
    tslab_congr (l := ([] : List (S.Obj × ℤ)))
      (a' := cutL x ξ₂ x₂ c ([] : List (S.Obj × ℤ)).length k'.dom.length k'.cod.length a' b' θ)
      (b' := b')
      (fun i hi => by
        rw [length_tgt]
        exact hs' i (by simpa using hi))
      (fun i hi => by
        rw [length_tgt]
        exact hB' i (by simpa using hi))] at c2
  have c12 := c1.comp c2 ((tslab_right hT₁).trans (tslab_left hT₂).symm)
    ((tslab_outs hT₁).trans ((tslab_ins hT₂).trans (by simp [List.append_assoc])).symm)
  exact e1.trans (e2.trans c12.symm)

end Regroup

section TwoNodes

variable {x ξ₁ c ξ₂ x₂ y₀ : ℝ} {l m r : List (S.Obj × ℤ)} {k k' : Kind S}

/-- The heights on the line between the two nodes decrease. -/
private theorem seamL_decr
    (hU : TSlabOK x ξ₁ x₂ l k m (canon y₀) (canon y₀) (y₀ - l.length - 1 / 4))
    (hL : TSlabOK x ξ₂ x₂ [] k' r (fun i => canon y₀ (i + (l.length + k.dom.length + m.length)))
      (fun i => canon y₀ (i + (l.length + k.cod.length + m.length)))
      (hAt x x₂ ξ₂ (y₀ - (l.length + k.dom.length + m.length : ℕ) - 3 / 4)
        (y₀ - (l.length + k.cod.length + m.length : ℕ) - 3 / 4)))
    (h₁ : ξ₁ < c) (h₂ : c < ξ₂) :
    ∀ i j, i < j → j < l.length + k.cod.length + m.length + k'.dom.length + r.length →
      seamL x ξ₁ c ξ₂ x₂ y₀ l.length k.dom.length k.cod.length m.length k'.dom.length
          k'.cod.length j <
        seamL x ξ₁ c ξ₂ x₂ y₀ l.length k.dom.length k.cod.length m.length k'.dom.length
          k'.cod.length i := by
  intro i j hij hj
  have h₀ := hU.1
  have h₃ := hL.2.1
  rcases lt_or_ge j (l.length + k.cod.length + m.length) with hj' | hj'
  · rw [seamL_of_lt _ _ _ _ _ _ _ hj', seamL_of_lt _ _ _ _ _ _ _ (hij.trans hj')]
    exact hU.cutR_lt h₁ (h₂.trans h₃) hij hj'
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + (l.length + k.cod.length + m.length) :=
    ⟨j - (l.length + k.cod.length + m.length), by omega⟩
  rcases lt_or_ge i (l.length + k.cod.length + m.length) with hi' | hi'
  · exact (seamL_lt_sep y₀ _ _ _ _ _ _ (h₀.trans h₁) h₂ h₃ j').trans
      (sep_lt_seamL y₀ _ _ _ _ _ _ h₀ h₁ (h₂.trans h₃) hi')
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + (l.length + k.cod.length + m.length) :=
      ⟨i - (l.length + k.cod.length + m.length), by omega⟩
    rw [seamL_add, seamL_add]
    exact hL.cutL_lt (h₀.trans h₁) h₂ (by omega : i' < j')
      (by simp only [List.length_nil]; omega)

/-- The upper node with all the wires below it, to the left of the line between the two
nodes, satisfies the conditions on a slab. -/
private theorem tslabOK_seamL_left
    (hU : TSlabOK x ξ₁ x₂ l k m (canon y₀) (canon y₀) (y₀ - l.length - 1 / 4))
    (hL : TSlabOK x ξ₂ x₂ [] k' r (fun i => canon y₀ (i + (l.length + k.dom.length + m.length)))
      (fun i => canon y₀ (i + (l.length + k.cod.length + m.length)))
      (hAt x x₂ ξ₂ (y₀ - (l.length + k.dom.length + m.length : ℕ) - 3 / 4)
        (y₀ - (l.length + k.cod.length + m.length : ℕ) - 3 / 4)))
    (h₁ : ξ₁ < c) (h₂ : c < ξ₂) :
    TSlabOK x ξ₁ c l k (m ++ (k'.dom ++ r)) (canon y₀)
      (seamL x ξ₁ c ξ₂ x₂ y₀ l.length k.dom.length k.cod.length m.length k'.dom.length
        k'.cod.length) (y₀ - l.length - 1 / 4) := by
  have h₀ := hU.1
  have h₃ := hL.2.1
  have hR := (hU.cutR h₁ (h₂.trans h₃)).1
  refine ⟨h₀, h₁, canon_decr y₀ _, fun i j hij hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine seamL_decr hU hL h₁ h₂ i j hij ?_
    simp only [List.length_append] at hj
    omega
  · rw [seamL_of_lt _ _ _ _ _ _ _ (by omega)]
    exact hR.2.2.2.2.1 i hi
  · rcases lt_or_ge i m.length with h | h
    · rw [seamL_of_lt _ _ _ _ _ _ _ (by omega)]
      exact hR.2.2.2.2.2 i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + m.length := ⟨i - m.length, by omega⟩
      have e1 : j + m.length + (l.length + k.dom.length) =
          j + (l.length + k.dom.length + m.length) := by omega
      have e2 : j + m.length + (l.length + k.cod.length) =
          j + (l.length + k.cod.length + m.length) := by omega
      rw [e1, e2, ← hAt_lt_iff (h₀.trans h₁)]
      have s1 := seamL_lt_sep (ξ₁ := ξ₁) y₀ l.length k.dom.length k.cod.length m.length
        k'.dom.length k'.cod.length (h₀.trans h₁) h₂ h₃ j
      have s2 : canon y₀ (j + (l.length + k.dom.length + m.length)) <
          y₀ - (l.length + k.dom.length + m.length : ℕ) - 1 / 2 := canon_lt_of_le (by omega)
      have s3 := hAt_lt_hAt h₀ h₁ s2 s1
      rw [hAt_hAt_left (h₀.trans (h₁.trans (h₂.trans h₃))).ne (h₀.trans h₁).ne] at s3
      exact s3.trans (sep_lt_upper_node y₀ _ _ _ _ h₀ (h₁.trans (h₂.trans h₃)))

/-- The lower node with all the wires above it, to the right of the line between the two
nodes, satisfies the conditions on a slab. -/
private theorem tslabOK_seamL_right
    (hU : TSlabOK x ξ₁ x₂ l k m (canon y₀) (canon y₀) (y₀ - l.length - 1 / 4))
    (hL : TSlabOK x ξ₂ x₂ [] k' r (fun i => canon y₀ (i + (l.length + k.dom.length + m.length)))
      (fun i => canon y₀ (i + (l.length + k.cod.length + m.length)))
      (hAt x x₂ ξ₂ (y₀ - (l.length + k.dom.length + m.length : ℕ) - 3 / 4)
        (y₀ - (l.length + k.cod.length + m.length : ℕ) - 3 / 4)))
    (h₁ : ξ₁ < c) (h₂ : c < ξ₂) :
    TSlabOK c ξ₂ x₂ (l ++ (k.cod ++ m)) k' r
      (seamL x ξ₁ c ξ₂ x₂ y₀ l.length k.dom.length k.cod.length m.length k'.dom.length
        k'.cod.length) (canon y₀)
      (hAt x x₂ ξ₂ (y₀ - (l.length + k.dom.length + m.length : ℕ) - 3 / 4)
        (y₀ - (l.length + k.cod.length + m.length : ℕ) - 3 / 4)) := by
  have h₀ := hU.1
  have h₃ := hL.2.1
  have hC := (hL.cutL (h₀.trans h₁) h₂).2
  have hlen : (l ++ (k.cod ++ m)).length = l.length + k.cod.length + m.length := length_tgt l k m
  refine ⟨h₂, h₃, fun i j hij hj => ?_, canon_decr y₀ _, fun i hi => ?_, fun i hi => ?_⟩
  · refine seamL_decr hU hL h₁ h₂ i j hij ?_
    rw [hlen] at hj
    exact hj
  · rw [hlen] at hi
    rw [← lt_hAt_iff (h₂.trans h₃)]
    have s1 := sep_lt_seamL (ξ₂ := ξ₂) y₀ l.length k.dom.length k.cod.length m.length
      k'.dom.length k'.cod.length h₀ h₁ (h₂.trans h₃) hi
    have s2 : y₀ - (l.length + k.cod.length + m.length : ℕ) - 1 / 2 < canon y₀ i :=
      lt_canon_of_lt hi
    have s3 := hAt_lt_hAt h₂ h₃ s1 s2
    rw [hAt_hAt_right (h₀.trans (h₁.trans (h₂.trans h₃))).ne (h₂.trans h₃).ne] at s3
    exact (lower_node_lt_sep y₀ _ _ _ _ ((h₀.trans h₁).trans h₂) h₃).trans s3
  · have e := hC.2.2.2.2.2 i hi
    have e1 : i + ((l ++ (k.cod ++ m)).length + k'.dom.length) =
        i + (0 + k'.dom.length) + (l.length + k.cod.length + m.length) := by
      rw [hlen]
      omega
    have e2 : i + ((l ++ (k.cod ++ m)).length + k'.cod.length) =
        i + (0 + k'.cod.length) + (l.length + k.cod.length + m.length) := by
      rw [hlen]
      omega
    rw [e1, e2, seamL_add]
    exact e

end TwoNodes

/-- Two standard slabs side by side, the generator `g` of the first acting above the generator
`g'` of the second, are isotopic, with the sides kept fixed, to the two nodes one above the
other with the upper node on the left. -/
theorem cslab_comp_cslab_isoRel_twoNode {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁)
    (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l m r : List S.wordSig.Label)
    (g g' : Gen S.wordSig) :
    ((cslab x ξ₁ x₁ y₀ ⟨l, g, m ++ (g'.dom ++ r)⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l ++ (g.cod ++ m), g', r⟩)).IsoRel
      (twoNode x x₂ y₀ l m r g g' ξ₁ ξ₂) := by
  have hU := twoNodeU_ok (S := S) h₀ (h₁.trans (h₂.trans h₃)) y₀ l m g
  have hL := twoNodeL_ok (S := S) ((h₀.trans h₁).trans h₂) h₃ y₀
    (l.length + g.dom.length + m.length) (l.length + g.cod.length + m.length) g' r
  obtain ⟨α, β, -, hsep⟩ := twoNode_separated (S := S) h₀ (h₁.trans (h₂.trans h₃))
    ((h₀.trans h₁).trans h₂) h₃ y₀ l m r g g'
  have hT₁ := tslabOK_seamL_left hU hL h₁ h₂
  have hT₂ := tslabOK_seamL_right hU hL h₁ h₂
  -- the two nodes one above the other, cut along the line between the two slabs
  have e1 := stack_samePicture_comp_of_lt hU hL h₁ h₂ hsep hT₁ hT₂ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun i hi => seamL_of_lt _ _ _ _ _ _ _ hi)
    (fun i _ => seamL_add _ _ _ _ _ _ _ i) (fun _ _ => rfl) (fun _ _ => rfl)
  -- the heights on that line and the heights of the two nodes are moved to the standard ones
  have e2 := tslab_comp_tslab_movesRel hT₁ hT₂
    (tslabOK_cslab h₀ h₁ y₀ ⟨l, g, m ++ (g'.dom ++ r)⟩)
    (tslabOK_cslab h₂ h₃ y₀ ⟨l ++ (g.cod ++ m), g', r⟩)
    ((List.append_assoc l (g.cod ++ m) (g'.dom ++ r)).trans
      (congrArg (l ++ ·) (List.append_assoc g.cod m (g'.dom ++ r)))).symm
  exact e2.isoRel.symm.trans e1.isoRel.symm

end Diagram

end Autonomous
