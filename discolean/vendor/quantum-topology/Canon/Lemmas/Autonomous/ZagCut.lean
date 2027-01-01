/-
A cup followed by a cap is a zig-zag piece, the other way.
-/
import Canon.Lemmas.Autonomous.ZigZagStack

/-!
# The zig-zag of a cup below a wire

A standard cup below a wire, followed by the standard cap of that wire and the upper leg of the
cup, is isotopic to the zig-zag piece between horizontal wires
(`Autonomous.Diagram.cslab_comp_cslab_isoRel_zzs_zag`).

The zig-zag piece is cut along the vertical line between its two turning points.  Each of its
three layers, the wires above, the zig-zag and the wires below, is thereby cut into two pieces,
and the two columns of pieces are the cup and the cap with their wires, drawn as slabs whose
heights on the cut line are those of the zig-zag.  Moving these heights to the standard ones
gives the two standard slabs.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

section Aux

variable {x₀ ξ x₁ : ℝ} {l l' : List (S.Obj × ℤ)} {k : Kind S} {r r' : List (S.Obj × ℤ)}
  {a b : ℕ → ℝ} {η : ℝ}

/-- The slab left when wires above the node are removed satisfies the conditions. -/
theorem TSlabOK.drop_left (h : TSlabOK x₀ ξ x₁ (l' ++ l) k r a b η) :
    TSlabOK x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η := by
  have hlen : (l' ++ l).length = l'.length + l.length := List.length_append
  refine ⟨h.1, h.2.1, fun i j hij hj => h.2.2.1 (i + l'.length) (j + l'.length) (by omega)
    (by omega), fun i j hij hj => h.2.2.2.1 (i + l'.length) (j + l'.length) (by omega)
    (by omega), fun i hi => h.2.2.2.2.1 (i + l'.length) (by omega), fun i hi => ?_⟩
  have h6 := h.2.2.2.2.2 i hi
  rw [show i + ((l' ++ l).length + k.dom.length) = i + (l.length + k.dom.length) + l'.length by
      omega, show i + ((l' ++ l).length + k.cod.length) =
      i + (l.length + k.cod.length) + l'.length by omega] at h6
  exact h6

/-- The conditions on a slab depend only on the heights of its inputs and outputs. -/
private theorem TSlabOK.congr {a' b' : ℕ → ℝ} (h : TSlabOK x₀ ξ x₁ l k r a b η)
    (ha : ∀ i, i < l.length + k.dom.length + r.length → a i = a' i)
    (hb : ∀ i, i < l.length + k.cod.length + r.length → b i = b' i) :
    TSlabOK x₀ ξ x₁ l k r a' b' η := by
  refine ⟨h.1, h.2.1, fun i j hij hj => ?_, fun i j hij hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← ha i (by omega), ← ha j hj]
    exact h.2.2.1 i j hij hj
  · rw [← hb i (by omega), ← hb j hj]
    exact h.2.2.2.1 i j hij hj
  · rw [← ha i (by omega), ← hb i (by omega)]
    exact h.2.2.2.2.1 i hi
  · rw [← ha _ (by omega), ← hb _ (by omega)]
    exact h.2.2.2.2.2 i hi

/-- The wires above the node of a slab are separated by a line from the rest of the slab. -/
private theorem TSlabOK.exists_separated_append_left (h : TSlabOK x₀ ξ x₁ (l' ++ l) k r a b η) :
    ∃ α β : ℝ, Separated (strip x₀ x₁ l' a b : Diagram S)
      (tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η) α β := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hlen : (l' ++ l).length = l'.length + l.length := List.length_append
  have hS : StripOK x₀ x₁ l'.length a b :=
    ⟨hx, fun i j hij hj => h.2.2.1 i j hij (by omega),
      fun i j hij hj => h.2.2.2.1 i j hij (by omega)⟩
  have hT := h.drop_left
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

/-- A slab is a strip above a slab above a strip. -/
private theorem tslab_append_both (h : TSlabOK x₀ ξ x₁ (l' ++ l) k (r ++ r') a b η) :
    (tslab x₀ ξ x₁ (l' ++ l) k (r ++ r') a b η).SamePicture
      ((strip x₀ x₁ l' a b).stack
        ((tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).stack
          (strip x₀ x₁ r' (fun i => a (i + (l.length + k.dom.length + r.length) + l'.length))
            fun i => b (i + (l.length + k.cod.length + r.length) + l'.length)))) := by
  have hT := h.drop_left
  have hx : x₀ < x₁ := h.1.trans h.2.1
  exact (tslab_append_left h).trans (SamePicture.stack (SamePicture.refl _)
    (tslab_append_right hT) ((strip_left hx).trans (tslab_left hT).symm)
    ((strip_right hx).trans (tslab_right hT).symm) h.exists_separated_append_left)

/-- The first pieces of two composites that are separated by a line are separated by it. -/
private theorem Separated.of_comp_left {D₁ D₂ E₁ E₂ : Diagram S} {α β : ℝ} (h₁ : D₁.right = D₂.left)
    (h₂ : D₁.outs = D₂.ins) (h₃ : E₁.right = E₂.left) (h₄ : E₁.outs = E₂.ins)
    (hs : Separated (D₁.comp D₂) (E₁.comp E₂) α β) : Separated D₁ E₁ α β := by
  rw [Separated, comp_edges _ _ h₁ h₂, comp_boxes _ _ h₁ h₂, comp_edges _ _ h₃ h₄,
    comp_boxes _ _ h₃ h₄] at hs
  exact ⟨fun e he => hs.1 e (List.mem_append_left _ he),
    fun b hb => hs.2.1 b (List.mem_append_left _ hb),
    fun e he => hs.2.2.1 e (List.mem_append_left _ he),
    fun b hb => hs.2.2.2 b (List.mem_append_left _ hb)⟩

/-- The second pieces of two composites that are separated by a line are separated by it. -/
private theorem Separated.of_comp_right {D₁ D₂ E₁ E₂ : Diagram S} {α β : ℝ}
    (h₁ : D₁.right = D₂.left) (h₂ : D₁.outs = D₂.ins) (h₃ : E₁.right = E₂.left)
    (h₄ : E₁.outs = E₂.ins)
    (hs : Separated (D₁.comp D₂) (E₁.comp E₂) α β) : Separated D₂ E₂ α β := by
  rw [Separated, comp_edges _ _ h₁ h₂, comp_boxes _ _ h₁ h₂, comp_edges _ _ h₃ h₄,
    comp_boxes _ _ h₃ h₄] at hs
  exact ⟨fun e he => hs.1 e (List.mem_append_right _ he),
    fun b hb => hs.2.1 b (List.mem_append_right _ hb),
    fun e he => hs.2.2.1 e (List.mem_append_right _ he),
    fun b hb => hs.2.2.2 b (List.mem_append_right _ hb)⟩

/-- Three diagrams stacked, each cut into two pieces side by side, show the same picture as the
two columns of pieces side by side. -/
private theorem stack_stack_comp_samePicture {L Z R L₁ L₂ T₁ T₂ R₁ R₂ : Diagram S}
    (hL : L.SamePicture (L₁.comp L₂)) (hZ : Z.SamePicture (T₁.comp T₂))
    (hR : R.SamePicture (R₁.comp R₂)) (hLr : L₁.right = L₂.left) (hLo : L₁.outs = L₂.ins)
    (hTr : T₁.right = T₂.left) (hTo : T₁.outs = T₂.ins) (hRr : R₁.right = R₂.left)
    (hRo : R₁.outs = R₂.ins) (hl₁ : L₁.left = T₁.left) (hl₂ : T₁.left = R₁.left)
    (hm₁ : L₁.right = T₁.right) (hm₂ : T₁.right = R₁.right) (hr₁ : L₂.right = T₂.right)
    (hr₂ : T₂.right = R₂.right) (sepZR : ∃ α β : ℝ, Separated Z R α β)
    (sepL : ∃ α β : ℝ, Separated L (Z.stack R) α β) :
    (L.stack (Z.stack R)).SamePicture
      ((L₁.stack (T₁.stack R₁)).comp (L₂.stack (T₂.stack R₂))) := by
  have Zl : Z.left = T₁.left := hZ.1.trans (comp_left _ _)
  have Zr : Z.right = T₂.right := hZ.2.1.trans (comp_right _ _ hTr hTo)
  have Rl : R.left = R₁.left := hR.1.trans (comp_left _ _)
  have Rr : R.right = R₂.right := hR.2.1.trans (comp_right _ _ hRr hRo)
  have Ll : L.left = L₁.left := hL.1.trans (comp_left _ _)
  have Lr : L.right = L₂.right := hL.2.1.trans (comp_right _ _ hLr hLo)
  have c := SamePicture.stack hZ hR (Zl.trans (hl₂.trans Rl.symm)) (Zr.trans (hr₂.trans Rr.symm))
    sepZR
  obtain ⟨α, β, s⟩ := sepZR
  have s' : Separated (T₁.comp T₂) (R₁.comp R₂) α β := Separated.of_samePicture hZ hR s
  have cd := c.trans (stack_comp_samePicture hTr hTo hRr hRo hl₂ hr₂ ⟨α, β, s'⟩ hm₂)
  obtain ⟨-, -, -, -, -, a6⟩ := stack_data hl₂ hm₂
    ⟨α, β, Separated.of_comp_left hTr hTo hRr hRo s'⟩
  obtain ⟨-, -, -, -, b5, -⟩ := stack_data (hTr.symm.trans (hm₂.trans hRr)) hr₂
    ⟨α, β, Separated.of_comp_right hTr hTo hRr hRo s'⟩
  have e := SamePicture.stack hL cd
    (Ll.trans (hl₁.trans (Zl.symm.trans (stack_left Z R).symm)))
    (Lr.trans (hr₁.trans (Zr.symm.trans (stack_right Z R).symm))) sepL
  obtain ⟨α', β', t⟩ := sepL
  have t' := Separated.of_samePicture hL cd t
  exact e.trans (stack_comp_samePicture hLr hLo
    ((stack_right _ _).trans (hTr.trans (stack_left _ _).symm))
    (by rw [a6, b5, hTo, hRo]) (hl₁.trans (stack_left _ _).symm)
    (hr₁.trans (stack_right _ _).symm) ⟨α', β', t'⟩ (hm₁.trans (stack_right _ _).symm))

end Aux

section Heights

variable {x ξ₁ x₁ ξ₂ x₂ : ℝ}

/-- The heights at which the line between the two nodes cuts a zig-zag that turns up at
`(ξ₂, h + 1 / 2)` and down at `(ξ₁, h - 1 / 2)`: they decrease, the first lies above the height
of the wire and the last below it, all within half a unit of it. -/
private theorem zagCut_bounds (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (h : ℝ) :
    h < zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 0 ∧
      zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 0 < h + 1 / 2 ∧
      zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 1 <
        zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 0 ∧
      zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 2 <
        zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 1 ∧
      h - 1 / 2 < zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 2 ∧
      zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 2 < h := by
  have c0 : zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 0 = hAt x ξ₂ x₁ h (h + 1 / 2) := rfl
  have c1 : zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 1 =
      hAt ξ₁ ξ₂ x₁ (h - 1 / 2) (h + 1 / 2) := rfl
  have c2 : zagCut x x₂ x₁ h (ξ₂, h + 1 / 2) (ξ₁, h - 1 / 2) 2 = hAt ξ₁ x₂ x₁ (h - 1 / 2) h := rfl
  have hx1 : x < x₁ := h₀.trans h₁
  have hxξ : x < ξ₂ := hx1.trans h₂
  have hξξ : ξ₁ < ξ₂ := h₁.trans h₂
  have hξx : ξ₁ < x₂ := hξξ.trans h₃
  have e0 : hAt ξ₁ ξ₂ x₁ (hAt x ξ₂ ξ₁ h (h + 1 / 2)) (h + 1 / 2) = hAt x ξ₂ x₁ h (h + 1 / 2) :=
    hAt_hAt_right hxξ.ne hξξ.ne _ _ _
  have e2 : hAt ξ₁ ξ₂ x₁ (h - 1 / 2) (hAt ξ₁ x₂ ξ₂ (h - 1 / 2) h) = hAt ξ₁ x₂ x₁ (h - 1 / 2) h :=
    hAt_hAt_left hξx.ne hξξ.ne _ _ _
  rw [c0, c1, c2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_hAt_iff hxξ]
    linarith
  · rw [hAt_lt_iff hxξ]
    linarith
  · rw [← e0]
    refine hAt_lt_hAt_left h₁.le h₂ ?_ le_rfl
    have : h < hAt x ξ₂ ξ₁ h (h + 1 / 2) := by
      rw [lt_hAt_iff hxξ]
      linarith
    linarith
  · rw [← e2]
    refine hAt_lt_hAt_right h₁ h₂.le le_rfl ?_
    have : hAt ξ₁ x₂ ξ₂ (h - 1 / 2) h < h := by
      rw [hAt_lt_iff hξx]
      linarith
    linarith
  · rw [lt_hAt_iff hξx]
    linarith
  · rw [hAt_lt_iff hξx]
    linarith

/-- The heights on the line between a cup below a wire and the cap that follows it, when the
two nodes are joined by a straight edge: standard for the `n` wires above, then the three
heights of the zig-zag, then the standard heights of the wires below, two places later. -/
private noncomputable def zagMid (x ξ₁ x₁ ξ₂ x₂ y₀ : ℝ) (n : ℕ) : ℕ → ℝ := fun i =>
  if i < n then canon y₀ i
  else if i < n + 3 then
    zagCut x x₂ x₁ (canon y₀ n) (ξ₂, canon y₀ n + 1 / 2) (ξ₁, canon y₀ n - 1 / 2) (i - n)
  else canon y₀ (i - 2)

/-- Above the zig-zag the heights `zagMid` are the standard heights. -/
private theorem zagMid_of_lt {y₀ : ℝ} {n i : ℕ} (hi : i < n) :
    zagMid x ξ₁ x₁ ξ₂ x₂ y₀ n i = canon y₀ i := if_pos hi

/-- The three heights of `zagMid` at the zig-zag are those of its cut. -/
private theorem zagMid_add {y₀ : ℝ} {n j : ℕ} (hj : j < 3) :
    zagMid x ξ₁ x₁ ξ₂ x₂ y₀ n (j + n) =
      zagCut x x₂ x₁ (canon y₀ n) (ξ₂, canon y₀ n + 1 / 2) (ξ₁, canon y₀ n - 1 / 2) j := by
  unfold zagMid
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

/-- Below the zig-zag the heights `zagMid` are the standard heights, two places later. -/
private theorem zagMid_of_ge {y₀ : ℝ} {n i : ℕ} (hi : n + 3 ≤ i) :
    zagMid x ξ₁ x₁ ξ₂ x₂ y₀ n i = canon y₀ (i - 2) := by
  unfold zagMid
  rw [if_neg (by omega), if_neg (by omega)]

/-- Consecutive standard heights are one unit apart. -/
theorem canon_succ (y₀ : ℝ) (i : ℕ) : canon y₀ (i + 1) = canon y₀ i - 1 := by
  simp only [canon]
  push_cast
  ring

/-- The standard heights decrease weakly with the index. -/
private theorem canon_anti (y₀ : ℝ) {i j : ℕ} (hij : i ≤ j) : canon y₀ j ≤ canon y₀ i := by
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  simp only [canon]
  linarith

/-- The heights `zagMid` decrease. -/
private theorem zagMid_strictAnti (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂)
    (y₀ : ℝ) (n : ℕ) : StrictAnti (zagMid x ξ₁ x₁ ξ₂ x₂ y₀ n) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := zagCut_bounds h₀ h₁ h₂ h₃ (canon y₀ n)
  refine strictAnti_nat_of_succ_lt fun i => ?_
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [zagMid_of_lt hi, zagMid_of_lt (by omega), canon_succ]
    linarith
  rcases lt_or_ge (n + 2) i with hi' | hi'
  · rw [zagMid_of_ge (by omega), zagMid_of_ge (by omega),
      show i + 1 - 2 = i - 2 + 1 by omega, canon_succ]
    linarith
  have : i + 1 = n ∨ i = 0 + n ∨ i = 1 + n ∨ i = 2 + n := by omega
  rcases this with h | rfl | rfl | rfl
  · subst h
    have := zagMid_add (x := x) (ξ₁ := ξ₁) (x₁ := x₁) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀)
      (n := i + 1) (j := 0) (by omega)
    rw [zero_add] at this
    rw [this, zagMid_of_lt (Nat.lt_succ_self i)]
    have := canon_succ y₀ i
    linarith
  · rw [zagMid_add (by omega), show 0 + n + 1 = 1 + n by omega, zagMid_add (by omega)]
    exact b3
  · rw [zagMid_add (by omega), show 1 + n + 1 = 2 + n by omega, zagMid_add (by omega)]
    exact b4
  · rw [zagMid_add (by omega), zagMid_of_ge (by omega), show 2 + n + 1 - 2 = n + 1 by omega,
      canon_succ]
    linarith

end Heights

section Slabs

variable {x ξ₁ x₁ ξ₂ x₂ : ℝ}

/-- The cup below a wire satisfies the conditions of a slab when its outputs are at the heights
`zagMid`. -/
private theorem tslabOK_zag_cup (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (l r : List (S.Obj × ℤ)) (v w : S.Obj × ℤ) :
    TSlabOK x ξ₁ x₁ (l ++ [v]) (.gen (.cup w)) r (canon y₀)
      (zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length) (canon y₀ l.length - 1 / 2) := by
  have hm := zagMid_strictAnti h₀ h₁ h₂ h₃ y₀ l.length
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := zagCut_bounds h₀ h₁ h₂ h₃ (canon y₀ l.length)
  have z0 : zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length l.length =
      zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2) 0 := by
    have := zagMid_add (x := x) (ξ₁ := ξ₁) (x₁ := x₁) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀)
      (n := l.length) (j := 0) (by omega)
    rwa [zero_add] at this
  refine ⟨h₀, h₁, fun i j hij _ => canon_decr y₀ (j + 1) i j hij (Nat.lt_succ_self j),
    fun i j hij _ => hm hij, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i ≤ l.length := by
      rw [List.length_append, List.length_singleton] at hi
      omega
    have ha : canon y₀ l.length ≤ canon y₀ i := canon_anti y₀ hi'
    have hb : canon y₀ l.length < zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length i := by
      have := hm.antitone hi'
      rw [z0] at this
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_pos.2 h₁).le,
      mul_pos (sub_pos.2 hb) (sub_pos.2 h₀)]
  · have e1 : i + ((l ++ [v]).length + (Kind.gen (Gen.cup w) : Kind S).dom.length) =
        i + l.length + 1 := by
      rw [List.length_append, List.length_singleton]
      show i + (l.length + 1 + 0) = _
      omega
    have e2 : i + ((l ++ [v]).length + (Kind.gen (Gen.cup w) : Kind S).cod.length) =
        i + l.length + 3 := by
      rw [List.length_append, List.length_singleton]
      show i + (l.length + 1 + 2) = _
      omega
    rw [e1, e2, zagMid_of_ge (by omega)]
    have ha : canon y₀ (i + l.length + 1) ≤ canon y₀ l.length - 1 := by
      have := canon_anti y₀ (show l.length + 1 ≤ i + l.length + 1 by omega)
      rwa [canon_succ y₀ l.length] at this
    have hb : canon y₀ (i + l.length + 3 - 2) ≤ canon y₀ l.length - 1 := by
      have := canon_anti y₀ (show l.length + 1 ≤ i + l.length + 3 - 2 by omega)
      rwa [canon_succ y₀ l.length] at this
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_pos.2 h₁).le,
      mul_nonneg (sub_nonneg.2 hb) (sub_pos.2 h₀).le]

/-- The cap above a wire satisfies the conditions of a slab when its inputs are at the heights
`zagMid`. -/
private theorem tslabOK_zag_cap (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (l r : List (S.Obj × ℤ)) (v w : S.Obj × ℤ) :
    TSlabOK x₁ ξ₂ x₂ l (.gen (.cap w)) (v :: r) (zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length) (canon y₀)
      (canon y₀ l.length + 1 / 2) := by
  have hm := zagMid_strictAnti h₀ h₁ h₂ h₃ y₀ l.length
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := zagCut_bounds h₀ h₁ h₂ h₃ (canon y₀ l.length)
  have z2 : zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length (2 + l.length) =
      zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2) 2 := zagMid_add (by omega)
  refine ⟨h₂, h₃, fun i j hij _ => hm hij,
    fun i j hij _ => canon_decr y₀ (j + 1) i j hij (Nat.lt_succ_self j), fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [zagMid_of_lt hi]
    have ha : canon y₀ l.length + 1 ≤ canon y₀ i := by
      have := canon_anti y₀ (show i + 1 ≤ l.length by omega)
      rw [canon_succ y₀ i] at this
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_pos.2 h₃).le,
      mul_nonneg (sub_nonneg.2 ha) (sub_pos.2 h₂).le]
  · have e1 : i + (l.length + (Kind.gen (Gen.cap w) : Kind S).dom.length) = i + (2 + l.length) := by
      show i + (l.length + 2) = _
      omega
    have e2 : i + (l.length + (Kind.gen (Gen.cap w) : Kind S).cod.length) = i + l.length := rfl
    rw [e1, e2]
    have ha : zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length (i + (2 + l.length)) < canon y₀ l.length := by
      have := hm.antitone (show 2 + l.length ≤ i + (2 + l.length) by omega)
      rw [z2] at this
      linarith
    have hb : canon y₀ (i + l.length) ≤ canon y₀ l.length :=
      canon_anti y₀ (by omega)
    nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 h₃),
      mul_nonneg (sub_nonneg.2 hb) (sub_pos.2 h₂).le]

end Slabs

section Main

variable {x ξ₁ x₁ ξ₂ x₂ : ℝ}

/-- A strip of wires at constant heights cut along a vertical line. -/
private theorem strip_cut_const {X : List (S.Obj × ℤ)} {a : ℕ → ℝ} (ha : StripOK x x₂ X.length a a)
    (hc₀ : x < x₁) (hc₁ : x₁ < x₂) :
    (strip x x₂ X a a : Diagram S).SamePicture ((strip x x₁ X a a).comp (strip x₁ x₂ X a a)) := by
  have hself : ∀ u : ℝ, hAt x x₂ x₁ u u = u := fun u => by simp [hAt]
  have := strip_cut ha hc₀ hc₁
  simpa only [hself] using this

/-- The cup of the zig-zag alone satisfies the conditions of a slab. -/
private theorem tslabOK_zag_cup_small (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂)
    (y₀ : ℝ) (l : List (S.Obj × ℤ)) (v w : S.Obj × ℤ) :
    TSlabOK x ξ₁ x₁ [v] (.gen (.cup w)) [] (fun _ => canon y₀ l.length)
      (zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2)) (canon y₀ l.length - 1 / 2) := by
  refine (tslabOK_zag_cup h₀ h₁ h₂ h₃ y₀ l [] v w).drop_left.congr (fun i hi => ?_)
    (fun i hi => zagMid_add (show i < 3 from hi))
  have hi' : i < 1 := hi
  show canon y₀ (i + l.length) = canon y₀ l.length
  rw [show i = 0 by omega, zero_add]

/-- The cap of the zig-zag alone satisfies the conditions of a slab. -/
private theorem tslabOK_zag_cap_small (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂)
    (y₀ : ℝ) (l : List (S.Obj × ℤ)) (v w : S.Obj × ℤ) :
    TSlabOK x₁ ξ₂ x₂ [] (.gen (.cap w)) [v]
      (zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2)) (fun _ => canon y₀ l.length)
      (canon y₀ l.length + 1 / 2) := by
  have h := tslabOK_zag_cap h₀ h₁ h₂ h₃ y₀ l [] v w
  rw [← List.append_nil l] at h
  rw [List.length_append, List.length_nil, add_zero] at h
  refine h.drop_left.congr (fun i hi => zagMid_add (show i < 3 from hi)) (fun i hi => ?_)
  have hi' : i < 1 := hi
  show canon y₀ (i + l.length) = canon y₀ l.length
  rw [show i = 0 by omega, zero_add]

/-- The column of the cup: the wires above, the cup of the zig-zag, the wires below. -/
private theorem zag_col_cup (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (l r : List (S.Obj × ℤ)) (v w : S.Obj × ℤ) :
    (tslab x ξ₁ x₁ (l ++ [v]) (.gen (.cup w)) r (canon y₀) (zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length)
        (canon y₀ l.length - 1 / 2)).SamePicture
      ((strip x x₁ l (canon y₀) (canon y₀)).stack
        ((tslab x ξ₁ x₁ [v] (.gen (.cup w)) [] (fun _ => canon y₀ l.length)
            (zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
              (ξ₁, canon y₀ l.length - 1 / 2)) (canon y₀ l.length - 1 / 2)).stack
          (strip x x₁ r (fun i => canon y₀ (i + (l.length + 1)))
            fun i => canon y₀ (i + (l.length + 1))))) := by
  have := tslab_append_both (l' := l) (l := [v]) (r := []) (r' := r)
    (tslabOK_zag_cup h₀ h₁ h₂ h₃ y₀ l r v w)
  suffices key : ((strip x x₁ l (canon y₀) (canon y₀)).stack
        ((tslab x ξ₁ x₁ [v] (.gen (.cup w)) [] (fun _ => canon y₀ l.length)
            (zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
              (ξ₁, canon y₀ l.length - 1 / 2)) (canon y₀ l.length - 1 / 2)).stack
          (strip x x₁ r (fun i => canon y₀ (i + (l.length + 1)))
            fun i => canon y₀ (i + (l.length + 1)))) : Diagram S) = _ by
    rw [key]
    exact this
  congr 1
  · exact strip_congr fun i hi => ⟨rfl, (zagMid_of_lt hi).symm⟩
  · congr 1
    · refine tslab_congr (fun i hi => ?_) (fun i hi => (zagMid_add (show i < 3 from hi)).symm)
      have hi' : i < 1 := hi
      show canon y₀ l.length = canon y₀ (i + l.length)
      rw [show i = 0 by omega, zero_add]
    · refine strip_congr fun i hi => ⟨?_, ?_⟩
      · show canon y₀ (i + (l.length + 1)) = canon y₀ (i + 1 + l.length)
        congr 1
        omega
      · show _ = zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length (i + 3 + l.length)
        rw [zagMid_of_ge (by omega)]
        congr 1
        omega

/-- The column of the cap: the wires above, the cap of the zig-zag, the wires below. -/
private theorem zag_col_cap (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (l r : List (S.Obj × ℤ)) (v w : S.Obj × ℤ) :
    (tslab x₁ ξ₂ x₂ l (.gen (.cap w)) (v :: r) (zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length) (canon y₀)
        (canon y₀ l.length + 1 / 2)).SamePicture
      ((strip x₁ x₂ l (canon y₀) (canon y₀)).stack
        ((tslab x₁ ξ₂ x₂ [] (.gen (.cap w)) [v]
            (zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
              (ξ₁, canon y₀ l.length - 1 / 2)) (fun _ => canon y₀ l.length)
            (canon y₀ l.length + 1 / 2)).stack
          (strip x₁ x₂ r (fun i => canon y₀ (i + (l.length + 1)))
            fun i => canon y₀ (i + (l.length + 1))))) := by
  have h := tslabOK_zag_cap h₀ h₁ h₂ h₃ y₀ l r v w
  have := tslab_append_both (l' := l) (l := []) (r := [v]) (r' := r)
    (show TSlabOK x₁ ξ₂ x₂ (l ++ []) _ _ _ _ _ by rw [List.append_nil]; exact h)
  rw [List.append_nil] at this
  suffices key : ((strip x₁ x₂ l (canon y₀) (canon y₀)).stack
        ((tslab x₁ ξ₂ x₂ [] (.gen (.cap w)) [v]
            (zagCut x x₂ x₁ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
              (ξ₁, canon y₀ l.length - 1 / 2)) (fun _ => canon y₀ l.length)
            (canon y₀ l.length + 1 / 2)).stack
          (strip x₁ x₂ r (fun i => canon y₀ (i + (l.length + 1)))
            fun i => canon y₀ (i + (l.length + 1)))) : Diagram S) = _ by
    rw [key]
    exact this
  congr 1
  · exact strip_congr fun i hi => ⟨(zagMid_of_lt hi).symm, rfl⟩
  · congr 1
    · refine tslab_congr (fun i hi => (zagMid_add (show i < 3 from hi)).symm) (fun i hi => ?_)
      have hi' : i < 1 := hi
      show canon y₀ l.length = canon y₀ (i + l.length)
      rw [show i = 0 by omega, zero_add]
    · refine strip_congr fun i hi => ⟨?_, ?_⟩
      · show _ = zagMid x ξ₁ x₁ ξ₂ x₂ y₀ l.length (i + 3 + l.length)
        rw [zagMid_of_ge (by omega)]
        congr 1
        omega
      · show canon y₀ (i + (l.length + 1)) = canon y₀ (i + 1 + l.length)
        congr 1
        omega

/-- The two standard slabs of a cup below a wire and the cap that follows, in terms of slabs with
explicit heights, are isotopic to the zig-zag piece. -/
private theorem tslab_comp_tslab_isoRel_zzs_zag (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂)
    (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List (S.Obj × ℤ)) (w : S.Obj × ℤ) :
    ((tslab x ξ₁ x₁ (l ++ [(w.1, w.2 + 1)]) (.gen (.cup w)) r (canon y₀) (canon y₀)
          (canon y₀ l.length - 1 / 2)).comp
        (tslab x₁ ξ₂ x₂ l (.gen (.cap w)) ((w.1, w.2 + 1) :: r) (canon y₀) (canon y₀)
          (canon y₀ l.length + 1 / 2))).IsoRel
      (zzs x x₂ y₀ l (w.1, w.2 + 1) r (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2)) := by
  have hx₁ : x < x₁ := h₀.trans h₁
  have hx₂ : x₁ < x₂ := h₂.trans h₃
  have hx : x < x₂ := hx₁.trans hx₂
  have hzok : ZZOK x x₂ (canon y₀ l.length) (ξ₂, canon y₀ l.length + 1 / 2)
      (ξ₁, canon y₀ l.length - 1 / 2) :=
    ⟨hx₁.trans h₂, h₃, h₀, h₁.trans hx₂, Or.inr
      ⟨show canon y₀ l.length - 1 / 2 < _ by linarith,
        show _ < canon y₀ l.length + 1 / 2 by linarith⟩⟩
  have hzs : ZZSOK x x₂ y₀ l.length (ξ₂, canon y₀ l.length + 1 / 2)
      (ξ₁, canon y₀ l.length - 1 / 2) :=
    ⟨hzok, show _ < canon y₀ l.length + 1 / 2 by linarith,
      show canon y₀ l.length + 1 / 2 < _ by linarith,
      show _ < canon y₀ l.length - 1 / 2 by linarith,
      show canon y₀ l.length - 1 / 2 < _ by linarith⟩
  have OKA := tslabOK_zag_cup h₀ h₁ h₂ h₃ y₀ l r (w.1, w.2 + 1) w
  have OKB := tslabOK_zag_cap h₀ h₁ h₂ h₃ y₀ l r (w.1, w.2 + 1) w
  have OK1 := tslabOK_zag_cup_small h₀ h₁ h₂ h₃ y₀ l (w.1, w.2 + 1) w
  have OK2 := tslabOK_zag_cap_small h₀ h₁ h₂ h₃ y₀ l (w.1, w.2 + 1) w
  have SL : ∀ {u u' : ℝ}, u < u' → StripOK u u' l.length (canon y₀) (canon y₀) :=
    fun hu => ⟨hu, canon_decr y₀ _, canon_decr y₀ _⟩
  have SR : ∀ {u u' : ℝ}, u < u' → StripOK u u' r.length
      (fun i => canon y₀ (i + (l.length + 1))) fun i => canon y₀ (i + (l.length + 1)) :=
    fun hu => ⟨hu, canon_add_decr y₀ _ _, canon_add_decr y₀ _ _⟩
  have stdA : TSlabOK x ξ₁ x₁ (l ++ [(w.1, w.2 + 1)]) (.gen (.cup w)) r (canon y₀) (canon y₀)
      (canon y₀ l.length - 1 / 2) := by
    have := tslabOK_cslab h₀ h₁ y₀ (⟨l ++ [(w.1, w.2 + 1)], .cup w, r⟩ : WordCat.Slab S.wordSig)
    have e : y₀ - ((l ++ [(w.1, w.2 + 1)] : List (S.Obj × ℤ)).length : ℝ) - 1 / 2 =
        canon y₀ l.length - 1 / 2 := by
      rw [List.length_append, List.length_singleton]
      simp only [canon]
      push_cast
      ring
    rw [← e]
    exact this
  have stdB : TSlabOK x₁ ξ₂ x₂ l (.gen (.cap w)) ((w.1, w.2 + 1) :: r) (canon y₀) (canon y₀)
      (canon y₀ l.length + 1 / 2) := by
    have := tslabOK_cslab h₂ h₃ y₀ (⟨l, .cap w, (w.1, w.2 + 1) :: r⟩ : WordCat.Slab S.wordSig)
    have e : y₀ - (l.length : ℝ) - 1 / 2 = canon y₀ l.length + 1 / 2 := by
      simp only [canon]
      ring
    rw [← e]
    exact this
  have hty : (l ++ [(w.1, w.2 + 1)]) ++ ((Kind.gen (Gen.cup w) : Kind S).cod ++ r) =
      l ++ ((Kind.gen (Gen.cap w) : Kind S).dom ++ ((w.1, w.2 + 1) :: r)) := by
    show (l ++ [(w.1, w.2 + 1)]) ++ ([w, (w.1, w.2 + 1)] ++ r) =
      l ++ ([(w.1, w.2 + 1), w] ++ ((w.1, w.2 + 1) :: r))
    simp
  have mv := tslab_comp_tslab_movesRel stdA stdB OKA OKB hty
  have ew : (((w.1, w.2 + 1) : S.Obj × ℤ).1, ((w.1, w.2 + 1) : S.Obj × ℤ).2 - 1) = w :=
    Prod.ext rfl (add_sub_cancel_right w.2 1)
  have hZ := zz_cut_zag (S := S) (w := (w.1, w.2 + 1)) hzok
    (show canon y₀ l.length < canon y₀ l.length + 1 / 2 by linarith) (show ξ₁ < x₁ from h₁)
    (show x₁ < ξ₂ from h₂)
  rw [ew] at hZ
  have hL := strip_cut_const (S := S) (X := l) (SL hx) hx₁ hx₂
  have hR := strip_cut_const (S := S) (X := r) (SR hx) hx₁ hx₂
  have grid := stack_stack_comp_samePicture hL hZ hR
    ((strip_right hx₁).trans (strip_left hx₂).symm)
    ((strip_outs (SL hx₁)).trans (strip_ins (SL hx₂)).symm)
    ((tslab_right OK1).trans (tslab_left OK2).symm) ((tslab_outs OK1).trans (tslab_ins OK2).symm)
    ((strip_right hx₁).trans (strip_left hx₂).symm)
    ((strip_outs (SR hx₁)).trans (strip_ins (SR hx₂)).symm)
    ((strip_left hx₁).trans (tslab_left OK1).symm) ((tslab_left OK1).trans (strip_left hx₁).symm)
    ((strip_right hx₁).trans (tslab_right OK1).symm)
    ((tslab_right OK1).trans (strip_right hx₁).symm)
    ((strip_right hx₂).trans (tslab_right OK2).symm)
    ((tslab_right OK2).trans (strip_right hx₂).symm)
    (hzs.exists_separated_lower _ r) (hzs.exists_separated_upper l rfl _ r)
  have cols := SamePicture.comp (zag_col_cup h₀ h₁ h₂ h₃ y₀ l r (w.1, w.2 + 1) w)
    (zag_col_cap h₀ h₁ h₂ h₃ y₀ l r (w.1, w.2 + 1) w)
    ((tslab_right OKA).trans (tslab_left OKB).symm)
    ((tslab_outs OKA).trans ((congrArg (fun X => hts X _) hty).trans (tslab_ins OKB).symm))
  exact mv.isoRel.trans (cols.isoRel.trans grid.isoRel.symm)

/-- The two standard slabs of a cup below a wire and the cap that follows are isotopic to the
zig-zag piece. -/
private theorem cslab_comp_cslab_isoRel_zzs_zag_aux (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂)
    (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List (S.Obj × ℤ)) (w : S.Obj × ℤ) :
    ((cslab x ξ₁ x₁ y₀ ⟨l ++ [(w.1, w.2 + 1)], .cup w, r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l, .cap w, (w.1, w.2 + 1) :: r⟩)).IsoRel
      (zzs x x₂ y₀ l (w.1, w.2 + 1) r (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2)) := by
  have e₁ : y₀ - ((l ++ [(w.1, w.2 + 1)]).length : ℝ) - 1 / 2 = canon y₀ l.length - 1 / 2 := by
    rw [List.length_append, List.length_singleton]
    simp only [canon]
    push_cast
    ring
  have e₂ : y₀ - (l.length : ℝ) - 1 / 2 = canon y₀ l.length + 1 / 2 := by
    simp only [canon]
    ring
  show ((tslab x ξ₁ x₁ (l ++ [(w.1, w.2 + 1)]) (.gen (.cup w)) r (canon y₀) (canon y₀)
        (y₀ - ((l ++ [(w.1, w.2 + 1)]).length : ℝ) - 1 / 2)).comp
      (tslab x₁ ξ₂ x₂ l (.gen (.cap w)) ((w.1, w.2 + 1) :: r) (canon y₀) (canon y₀)
        (y₀ - (l.length : ℝ) - 1 / 2))).IsoRel
    (zzs x x₂ y₀ l (w.1, w.2 + 1) r (ξ₂, canon y₀ l.length + 1 / 2)
      (ξ₁, canon y₀ l.length - 1 / 2))
  rw [e₁, e₂]
  exact tslab_comp_tslab_isoRel_zzs_zag h₀ h₁ h₂ h₃ y₀ l r w

/-- A standard cup below a wire, followed by the standard cap of that wire and the upper leg of
the cup, is isotopic, with the sides kept fixed, to the zig-zag piece that turns up at the node
of the cap and down at the node of the cup. -/
theorem cslab_comp_cslab_isoRel_zzs_zag {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁)
    (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List S.wordSig.Label) (w : S.wordSig.Label) :
    ((cslab x ξ₁ x₁ y₀ ⟨l ++ [S.wordSig.dual w], .cup w, r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l, .cap w, S.wordSig.dual w :: r⟩)).IsoRel
      (zzs x x₂ y₀ l (S.wordSig.dual w) r (ξ₂, canon y₀ l.length + 1 / 2)
        (ξ₁, canon y₀ l.length - 1 / 2)) :=
  cslab_comp_cslab_isoRel_zzs_zag_aux h₀ h₁ h₂ h₃ y₀ l r w

end Main

end Diagram

end Autonomous
