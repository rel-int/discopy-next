/-
A cup followed by a cap is a zig-zag piece.
-/
import Canon.Lemmas.Autonomous.ZagCut

/-!
# The zig-zag of a cup above a wire

A standard cup above a wire, followed by the standard cap that joins the lower leg of the cup to
the wire, is isotopic to a zig-zag piece between horizontal wires.

## Main statements

* `Autonomous.Diagram.cslab_comp_cslab_isoRel_zzs_zig`: the standard cup followed by the
  standard cap is isotopic, with the sides kept fixed, to the zig-zag piece.

The proof cuts the zig-zag piece and the horizontal wires above and below it by a vertical line
between the two turning points, regroups the six pieces into two columns, each of which is a
slab, and moves the heights on the cutting line to the standard ones.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

section Columns

variable {x₀ ξ x₁ : ℝ} {l l' : List (S.Obj × ℤ)} {k : Kind S} {r r' : List (S.Obj × ℤ)}
  {a b : ℕ → ℝ} {η : ℝ}

/-- Equal diagrams show the same picture. -/
private theorem SamePicture.of_eq {D D' : Diagram S} (h : D = D') : D.SamePicture D' :=
  h ▸ SamePicture.refl D

/-- The conditions on a slab still hold when wires below its node are dropped. -/
private theorem TSlabOK.drop_right (h : TSlabOK x₀ ξ x₁ l k (r ++ r') a b η) :
    TSlabOK x₀ ξ x₁ l k r a b η := by
  have hlen : (r ++ r').length = r.length + r'.length := List.length_append
  exact ⟨h.1, h.2.1, fun i j hij hj => h.2.2.1 i j hij (by omega),
    fun i j hij hj => h.2.2.2.1 i j hij (by omega), h.2.2.2.2.1,
    fun i hi => h.2.2.2.2.2 i (by omega)⟩

/-- In a slab with wires above its node, the strip of the upper wires and the slab of the
remaining ones are separated by a line. -/
private theorem TSlabOK.exists_separated_drop_left (h : TSlabOK x₀ ξ x₁ (l' ++ l) k r a b η) :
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

/-- A slab with more wires above and below its node is a column: a strip above a slab above a
strip.  The heights of the two strips may be given by any functions with the right values. -/
private theorem tslab_samePicture_column (h : TSlabOK x₀ ξ x₁ (l' ++ l) k (r ++ r') a b η)
    {a₁ b₁ a₃ b₃ : ℕ → ℝ} (h₁ : ∀ i, i < l'.length → a i = a₁ i ∧ b i = b₁ i)
    (h₃ : ∀ i, i < r'.length →
      a (i + (l.length + k.dom.length + r.length) + l'.length) = a₃ i ∧
        b (i + (l.length + k.cod.length + r.length) + l'.length) = b₃ i) :
    (tslab x₀ ξ x₁ (l' ++ l) k (r ++ r') a b η).SamePicture
      ((strip x₀ x₁ l' a₁ b₁).stack
        ((tslab x₀ ξ x₁ l k r (fun i => a (i + l'.length)) (fun i => b (i + l'.length)) η).stack
          (strip x₀ x₁ r' a₃ b₃))) := by
  have hx : x₀ < x₁ := h.1.trans h.2.1
  have hT := h.drop_left
  rw [← strip_congr (S := S) (x₀ := x₀) (x₁ := x₁) h₁, ← strip_congr (S := S) (x₀ := x₀)
    (x₁ := x₁) h₃]
  exact (tslab_append_left h).trans
    (SamePicture.stack (SamePicture.refl _) (tslab_append_right hT)
      ((strip_left hx).trans (tslab_left hT).symm) ((strip_right hx).trans (tslab_right hT).symm)
      h.exists_separated_drop_left)

variable {L Z R L₁ L₂ Z₁ Z₂ R₁ R₂ : Diagram S}

/-- Three composites stacked show the same picture as the composite of the two stacks of three
diagrams. -/
private theorem stack_stack_comp_samePicture_of_frames (eL : L.SamePicture (L₁.comp L₂))
    (eZ : Z.SamePicture (Z₁.comp Z₂)) (eR : R.SamePicture (R₁.comp R₂))
    (hL : L₁.right = L₂.left) (hL' : L₁.outs = L₂.ins) (hZ : Z₁.right = Z₂.left)
    (hZ' : Z₁.outs = Z₂.ins) (hR : R₁.right = R₂.left) (hR' : R₁.outs = R₂.ins)
    (hZR : Z.left = R.left) (hZR' : Z.right = R.right) (hLZ : L.left = Z.left)
    (hLZ' : L.right = Z.right) (hc : Z₁.right = R₁.right) (hc' : L₁.right = Z₁.right)
    (sZR : ∃ α β : ℝ, Separated Z R α β) (sL : ∃ α β : ℝ, Separated L (Z.stack R) α β) :
    (L.stack (Z.stack R)).SamePicture
      ((L₁.stack (Z₁.stack R₁)).comp (L₂.stack (Z₂.stack R₂))) := by
  have hZl : Z₁.left = R₁.left := by
    rw [← comp_left Z₁ Z₂, ← eZ.1, hZR, eR.1, comp_left]
  have hZr : Z₂.right = R₂.right := by
    rw [← comp_right Z₁ Z₂ hZ hZ', ← eZ.2.1, hZR', eR.2.1, comp_right R₁ R₂ hR hR']
  have sZR' : ∃ α β : ℝ, Separated (Z₁.comp Z₂) (R₁.comp R₂) α β := by
    obtain ⟨α, β, hs⟩ := sZR
    exact ⟨α, β, hs.of_samePicture eZ eR⟩
  have s1 : (Z.stack R).SamePicture ((Z₁.stack R₁).comp (Z₂.stack R₂)) :=
    (SamePicture.stack eZ eR hZR hZR' sZR).trans
      (stack_comp_samePicture hZ hZ' hR hR' hZl hZr sZR' hc)
  obtain ⟨α, β, hs⟩ := sZR'
  rw [comp_eq Z₁ Z₂ hZ hZ', comp_eq R₁ R₂ hR hR'] at hs
  have hs₁ : Separated Z₁ R₁ α β :=
    ⟨fun e he => hs.1 e (List.mem_append_left _ he),
      fun b hb => hs.2.1 b (List.mem_append_left _ hb),
      fun e he => hs.2.2.1 e (List.mem_append_left _ he),
      fun b hb => hs.2.2.2 b (List.mem_append_left _ hb)⟩
  have hs₂ : Separated Z₂ R₂ α β :=
    ⟨fun e he => hs.1 e (List.mem_append_right _ he),
      fun b hb => hs.2.1 b (List.mem_append_right _ hb),
      fun e he => hs.2.2.1 e (List.mem_append_right _ he),
      fun b hb => hs.2.2.2 b (List.mem_append_right _ hb)⟩
  have hZl₂ : Z₂.left = R₂.left := by rw [← hZ, hc, hR]
  have d₁ := stack_data hZl hc ⟨α, β, hs₁⟩
  have d₂ := stack_data hZl₂ hZr ⟨α, β, hs₂⟩
  have sL' : ∃ α β : ℝ, Separated (L₁.comp L₂) ((Z₁.stack R₁).comp (Z₂.stack R₂)) α β := by
    obtain ⟨α, β, hs⟩ := sL
    exact ⟨α, β, hs.of_samePicture eL s1⟩
  refine (SamePicture.stack eL s1 (hLZ.trans (stack_left Z R).symm)
    (hLZ'.trans (stack_right Z R).symm) sL).trans
      (stack_comp_samePicture hL hL' ?_ ?_ ?_ ?_ sL' ?_)
  · rw [d₁.2.1, d₂.1, hZ]
  · rw [d₁.2.2.2.2.2, d₂.2.2.2.2.1, hZ', hR']
  · rw [d₁.1, ← comp_left L₁ L₂, ← eL.1, hLZ, eZ.1, comp_left]
  · rw [d₂.2.1, ← comp_right L₁ L₂ hL hL', ← eL.2.1, hLZ', eZ.2.1, comp_right Z₁ Z₂ hZ hZ']
  · rw [d₁.2.1, hc']

end Columns

section Zig

variable {x ξ₁ c ξ₂ x₂ h : ℝ}

/-- The three heights at which the line `x = c` between the two turning points meets a zig-zag
piece whose turning points lie half a unit above and below the height `h` of the wire: they
decrease, the first lies above `h` and the last one below `h`, all within half a unit. -/
private theorem zzCut_half (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < ξ₂) (h₃ : ξ₂ < x₂) (h : ℝ) :
    h < zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 0 ∧
      zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 0 < h + 1 / 2 ∧
      zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 1 <
        zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 0 ∧
      zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 2 <
        zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 1 ∧
      h - 1 / 2 < zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 2 ∧
      zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 2 < h := by
  have c0 : zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 0 =
      h + 1 / 2 - 1 / 2 * ((c - ξ₁) / (x₂ - ξ₁)) := by
    change hAt ξ₁ x₂ c (h + 1 / 2) h = _
    simp only [hAt]
    ring
  have c1 : zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 1 =
      h + 1 / 2 - (c - ξ₁) / (ξ₂ - ξ₁) := by
    change hAt ξ₁ ξ₂ c (h + 1 / 2) (h - 1 / 2) = _
    simp only [hAt]
    ring
  have c2 : zzCut x x₂ c h (ξ₂, h - 1 / 2) (ξ₁, h + 1 / 2) 2 =
      h - 1 / 2 * ((c - x) / (ξ₂ - x)) := by
    change hAt x ξ₂ c h (h - 1 / 2) = _
    simp only [hAt]
    ring
  have d0 : 0 < x₂ - ξ₁ := by linarith
  have d1 : 0 < ξ₂ - ξ₁ := by linarith
  have d2 : 0 < ξ₂ - x := by linarith
  have t0 : 0 < (c - ξ₁) / (x₂ - ξ₁) := div_pos (by linarith) d0
  have t0' : (c - ξ₁) / (x₂ - ξ₁) < (c - ξ₁) / (ξ₂ - ξ₁) :=
    div_lt_div_of_pos_left (by linarith) d1 (by linarith)
  have t1' : (c - ξ₁) / (ξ₂ - ξ₁) < 1 := (div_lt_one d1).2 (by linarith)
  have t2 : 0 < (c - x) / (ξ₂ - x) := div_pos (by linarith) d2
  have t2' : (c - x) / (ξ₂ - x) < 1 := (div_lt_one d2).2 (by linarith)
  have t12 : (c - ξ₁) / (ξ₂ - ξ₁) < (c - x) / (ξ₂ - x) := by
    rw [div_lt_div_iff₀ d1 d2]
    nlinarith [mul_pos (sub_pos.2 h₂) (sub_pos.2 h₀)]
  rw [c0, c1, c2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The heights of the wires on the line between a cup above a wire and the cap that follows
it, when these are cut out of a zig-zag piece between horizontal wires at the standard heights:
`n` wires at the standard heights, the three strands of the zig-zag piece, and the remaining
wires, which are two places lower than on the two sides. -/
private noncomputable def zigMid (x ξ₁ c ξ₂ x₂ y₀ : ℝ) (n : ℕ) : ℕ → ℝ := fun i =>
  if i < n then canon y₀ i
  else if i < n + 3 then
    zzCut x x₂ c (canon y₀ n) (ξ₂, canon y₀ n - 1 / 2) (ξ₁, canon y₀ n + 1 / 2) (i - n)
  else canon y₀ (i - 2)

variable {y₀ : ℝ} {n i j : ℕ}

/-- The first `n` heights are the standard ones. -/
private theorem zigMid_of_lt (hi : i < n) : zigMid x ξ₁ c ξ₂ x₂ y₀ n i = canon y₀ i := if_pos hi

/-- The next three heights are those of the three strands of the zig-zag piece. -/
private theorem zigMid_add (hi : i < 3) :
    zigMid x ξ₁ c ξ₂ x₂ y₀ n (i + n) =
      zzCut x x₂ c (canon y₀ n) (ξ₂, canon y₀ n - 1 / 2) (ξ₁, canon y₀ n + 1 / 2) i := by
  rw [zigMid, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

/-- The remaining heights are the standard ones two places higher. -/
private theorem zigMid_of_ge (hi : n + 3 ≤ i) : zigMid x ξ₁ c ξ₂ x₂ y₀ n i = canon y₀ (i - 2) := by
  rw [zigMid, if_neg (by omega), if_neg (by omega)]

/-- Each of the heights `zigMid` lies below the one before it. -/
private theorem zigMid_succ_lt (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (n i : ℕ) : zigMid x ξ₁ c ξ₂ x₂ y₀ n (i + 1) < zigMid x ξ₁ c ξ₂ x₂ y₀ n i := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zzCut_half h₀ h₁ h₂ h₃ (canon y₀ n)
  rcases Nat.lt_or_ge (i + 1) n with hi | hi
  · rw [zigMid_of_lt hi, zigMid_of_lt (by omega), canon_succ]
    linarith
  rcases Nat.lt_or_ge i (n + 3) with hi' | hi'
  · have hcases : i + 1 = n ∨ i = n ∨ i = n + 1 ∨ i = n + 2 := by omega
    rcases hcases with hc | rfl | rfl | rfl
    · have e0 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀) (n := n)
        (i := 0) (by omega)
      rw [Nat.zero_add] at e0
      rw [hc, e0, zigMid_of_lt (by omega), ← hc, canon_succ]
      rw [← hc, canon_succ] at z2
      linarith
    · have e0 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀) (n := i)
        (i := 0) (by omega)
      have e1 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀) (n := i)
        (i := 1) (by omega)
      rw [Nat.zero_add] at e0
      rw [Nat.add_comm 1 i] at e1
      rw [e0, e1]
      exact z3
    · have e1 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀) (n := n)
        (i := 1) (by omega)
      have e2 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀) (n := n)
        (i := 2) (by omega)
      rw [Nat.add_comm 1 n] at e1
      rw [Nat.add_comm 2 n] at e2
      rw [e1, e2]
      exact z4
    · have e2 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀) (n := n)
        (i := 2) (by omega)
      rw [Nat.add_comm 2 n] at e2
      rw [e2, zigMid_of_ge (by omega), show n + 2 + 1 - 2 = n + 1 by omega, canon_succ]
      linarith
  · rw [zigMid_of_ge (by omega), zigMid_of_ge hi', show i + 1 - 2 = i - 2 + 1 by omega,
      canon_succ]
    linarith

/-- The heights `zigMid` decrease. -/
private theorem zigMid_lt (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ) (n : ℕ)
    (hij : i < j) : zigMid x ξ₁ c ξ₂ x₂ y₀ n j < zigMid x ξ₁ c ξ₂ x₂ y₀ n i :=
  strictAnti_nat_of_succ_lt (zigMid_succ_lt h₀ h₁ h₂ h₃ y₀ n) hij

/-- The difference of two standard heights is the difference of their indices. -/
private theorem canon_sub_canon (y₀ : ℝ) (i j : ℕ) : canon y₀ i - canon y₀ j = (j : ℝ) - i := by
  simp only [canon]
  ring

/-- The cup above a wire, cut out of the zig-zag piece, satisfies the conditions on a slab. -/
private theorem tslabOK_zig_cup (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (l r : List (S.Obj × ℤ)) (w : S.Obj × ℤ) :
    TSlabOK x ξ₁ c l (.gen (.cup w) : Kind S) (w :: r) (canon y₀)
      (zigMid x ξ₁ c ξ₂ x₂ y₀ l.length) (canon y₀ l.length + 1 / 2) := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zzCut_half h₀ h₁ h₂ h₃ (canon y₀ l.length)
  refine ⟨h₀, h₁, canon_decr y₀ _, fun i j hij _ => zigMid_lt h₀ h₁ h₂ h₃ y₀ _ hij,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [zigMid_of_lt hi]
    have e := canon_sub_canon y₀ i l.length
    have hi' : (i : ℝ) + 1 ≤ l.length := by exact_mod_cast hi
    nlinarith [mul_pos (show 0 < canon y₀ i - canon y₀ l.length - 1 / 2 by linarith)
      (show 0 < c - x by linarith)]
  · change canon y₀ (i + (l.length + 0)) * (c - ξ₁) +
      zigMid x ξ₁ c ξ₂ x₂ y₀ l.length (i + (l.length + 2)) * (ξ₁ - x) <
        (canon y₀ l.length + 1 / 2) * (c - x)
    have e := canon_sub_canon y₀ (i + (l.length + 0)) l.length
    push_cast at e
    have e2 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀)
      (n := l.length) (i := 2) (by omega)
    have hb : zigMid x ξ₁ c ξ₂ x₂ y₀ l.length (i + (l.length + 2)) < canon y₀ l.length := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [Nat.zero_add, Nat.add_comm, e2]
        exact z6
      · have := zigMid_lt h₀ h₁ h₂ h₃ y₀ l.length (show 2 + l.length < i + (l.length + 2) by omega)
        rw [e2] at this
        linarith
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_nonneg (show 0 ≤ canon y₀ l.length - canon y₀ (i + (l.length + 0)) by linarith)
      (show 0 ≤ c - ξ₁ by linarith), mul_pos (sub_pos.2 hb) (show 0 < ξ₁ - x by linarith)]

/-- The cap below a wire, cut out of the zig-zag piece, satisfies the conditions on a slab. -/
private theorem tslabOK_zig_cap (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ)
    (l r : List (S.Obj × ℤ)) (w : S.Obj × ℤ) :
    TSlabOK c ξ₂ x₂ (l ++ [w]) (.gen (.cap w) : Kind S) r (zigMid x ξ₁ c ξ₂ x₂ y₀ l.length)
      (canon y₀) (canon y₀ l.length - 1 / 2) := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zzCut_half h₀ h₁ h₂ h₃ (canon y₀ l.length)
  have hlen : (l ++ [w]).length = l.length + 1 := by simp
  have e0 := zigMid_add (x := x) (ξ₁ := ξ₁) (c := c) (ξ₂ := ξ₂) (x₂ := x₂) (y₀ := y₀)
    (n := l.length) (i := 0) (by omega)
  rw [Nat.zero_add] at e0
  refine ⟨h₂, h₃, fun i j hij _ => zigMid_lt h₀ h₁ h₂ h₃ y₀ _ hij, canon_decr y₀ _,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [hlen] at hi
    have e := canon_sub_canon y₀ i l.length
    have hi' : (i : ℝ) ≤ l.length := by exact_mod_cast Nat.lt_succ_iff.1 hi
    have ha : canon y₀ l.length < zigMid x ξ₁ c ξ₂ x₂ y₀ l.length i := by
      rcases Nat.lt_or_ge i l.length with hlt | hge
      · have := zigMid_lt h₀ h₁ h₂ h₃ y₀ l.length hlt
        rw [e0] at this
        linarith
      · rw [show i = l.length by omega, e0]
        exact z1
    nlinarith [mul_pos (sub_pos.2 ha) (show 0 < x₂ - ξ₂ by linarith),
      mul_nonneg (show 0 ≤ canon y₀ i - canon y₀ l.length by linarith)
        (show 0 ≤ ξ₂ - c by linarith)]
  · change zigMid x ξ₁ c ξ₂ x₂ y₀ l.length (i + ((l ++ [w]).length + 2)) * (x₂ - ξ₂) +
      canon y₀ (i + ((l ++ [w]).length + 0)) * (ξ₂ - c) < (canon y₀ l.length - 1 / 2) * (x₂ - c)
    rw [hlen, zigMid_of_ge (by omega), show i + (l.length + 1 + 2) - 2 = i + (l.length + 1 + 0) by
      omega]
    have e := canon_sub_canon y₀ (i + (l.length + 1 + 0)) l.length
    push_cast at e
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_pos (show 0 < canon y₀ l.length - 1 / 2 - canon y₀ (i + (l.length + 1 + 0)) by
      linarith) (show 0 < x₂ - c by linarith)]

/-- A zig-zag piece between horizontal wires at the standard heights, turning down half a unit
below the wire and up half a unit above it, shows the same picture as a cup above the wire
followed by a cap below the upper leg of the cup, with the heights `zigMid` between them. -/
private theorem zzs_samePicture_tslab_comp_tslab (h₀ : x < ξ₁) (h₁ : ξ₁ < c) (h₂ : c < ξ₂)
    (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List (S.Obj × ℤ)) (w : S.Obj × ℤ) :
    ((strip x x₂ l (canon y₀) (canon y₀)).stack
      ((zz x x₂ w (canon y₀ l.length) (ξ₂, canon y₀ l.length - 1 / 2)
          (ξ₁, canon y₀ l.length + 1 / 2)).stack
        (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
          fun i => canon y₀ (i + (l.length + 1))))).SamePicture
      ((tslab x ξ₁ c l (.gen (.cup w)) (w :: r) (canon y₀) (zigMid x ξ₁ c ξ₂ x₂ y₀ l.length)
          (canon y₀ l.length + 1 / 2)).comp
        (tslab c ξ₂ x₂ (l ++ [w]) (.gen (.cap w)) r (zigMid x ξ₁ c ξ₂ x₂ y₀ l.length) (canon y₀)
          (canon y₀ l.length - 1 / 2))) := by
  have hxc : x < c := h₀.trans h₁
  have hcx : c < x₂ := h₂.trans h₃
  have hx : x < x₂ := hxc.trans hcx
  have hT₁ := tslabOK_zig_cup (S := S) h₀ h₁ h₂ h₃ y₀ l r w
  have hT₂ := tslabOK_zig_cap (S := S) h₀ h₁ h₂ h₃ y₀ l r w
  have hT₁' : TSlabOK x ξ₁ c (l ++ []) (.gen (.cup w) : Kind S) ([w] ++ r) (canon y₀)
      (zigMid x ξ₁ c ξ₂ x₂ y₀ l.length) (canon y₀ l.length + 1 / 2) := by
    rw [List.append_nil]
    exact hT₁
  have hT₂' : TSlabOK c ξ₂ x₂ (l ++ [w]) (.gen (.cap w) : Kind S) ([] ++ r)
      (zigMid x ξ₁ c ξ₂ x₂ y₀ l.length) (canon y₀) (canon y₀ l.length - 1 / 2) := hT₂
  have hZ₁ := hT₁'.drop_left.drop_right
  have hZ₂ := hT₂'.drop_left.drop_right
  -- the two columns
  have col₁ := tslab_samePicture_column hT₁' (a₁ := canon y₀) (b₁ := canon y₀)
    (a₃ := fun i => canon y₀ (i + (l.length + 1))) (b₃ := fun i => canon y₀ (i + (l.length + 1)))
    (fun i hi => ⟨rfl, zigMid_of_lt hi⟩)
    (fun i hi => ⟨congrArg (canon y₀) (by
        show i + (0 + 0 + 1) + l.length = _
        omega),
      (zigMid_of_ge (by
        show l.length + 3 ≤ i + (0 + 2 + 1) + l.length
        omega)).trans (congrArg (canon y₀) (by
        show i + (0 + 2 + 1) + l.length - 2 = _
        omega))⟩)
  rw [List.append_nil] at col₁
  have col₂ := tslab_samePicture_column hT₂' (a₁ := canon y₀) (b₁ := canon y₀)
    (a₃ := fun i => canon y₀ (i + (l.length + 1))) (b₃ := fun i => canon y₀ (i + (l.length + 1)))
    (fun i hi => ⟨zigMid_of_lt hi, rfl⟩)
    (fun i hi => ⟨(zigMid_of_ge (by
        show l.length + 3 ≤ i + (1 + 2 + 0) + l.length
        omega)).trans (congrArg (canon y₀) (by
        show i + (1 + 2 + 0) + l.length - 2 = _
        omega)),
      congrArg (canon y₀) (by
        show i + (1 + 0 + 0) + l.length = _
        omega)⟩)
  -- the three rows, cut at the abscissa `c`
  have hSL : StripOK x x₂ l.length (canon y₀) (canon y₀) :=
    ⟨hx, canon_decr y₀ _, canon_decr y₀ _⟩
  have hcr : ∀ i j, i < j → j < r.length →
      canon y₀ (j + (l.length + 1)) < canon y₀ (i + (l.length + 1)) := fun i j hij hj =>
    canon_decr y₀ (j + (l.length + 1) + 1) _ _ (by omega) (by omega)
  have hSR : StripOK x x₂ r.length (fun i => canon y₀ (i + (l.length + 1)))
      fun i => canon y₀ (i + (l.length + 1)) := ⟨hx, hcr, hcr⟩
  have eL : (strip x x₂ l (canon y₀) (canon y₀) : Diagram S).SamePicture
      ((strip x c l (canon y₀) (canon y₀)).comp (strip c x₂ l (canon y₀) (canon y₀))) := by
    have key := strip_cut (S := S) hSL hxc hcx
    have e : (fun i => hAt x x₂ c (canon y₀ i) (canon y₀ i)) = canon y₀ := by
      funext i
      simp [hAt]
    rwa [e] at key
  have eR : (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
      fun i => canon y₀ (i + (l.length + 1)) : Diagram S).SamePicture
      ((strip x c r (fun i => canon y₀ (i + (l.length + 1)))
          fun i => canon y₀ (i + (l.length + 1))).comp
        (strip c x₂ r (fun i => canon y₀ (i + (l.length + 1)))
          fun i => canon y₀ (i + (l.length + 1)))) := by
    have key := strip_cut (S := S) hSR hxc hcx
    have e : (fun i => hAt x x₂ c (canon y₀ (i + (l.length + 1)))
        (canon y₀ (i + (l.length + 1)))) = fun i => canon y₀ (i + (l.length + 1)) := by
      funext i
      simp [hAt]
    rwa [e] at key
  have hz : ZZOK x x₂ (canon y₀ l.length) (ξ₂, canon y₀ l.length - 1 / 2)
      (ξ₁, canon y₀ l.length + 1 / 2) :=
    ⟨hxc.trans h₂, h₃, h₀, h₁.trans hcx, Or.inl ⟨by
      show canon y₀ l.length - 1 / 2 < canon y₀ l.length
      linarith, by
      show canon y₀ l.length < canon y₀ l.length + 1 / 2
      linarith⟩⟩
  have eZ := (zz_cut_zig (S := S) (w := w) (c := c) hz (by
      show canon y₀ l.length - 1 / 2 < canon y₀ l.length
      linarith) h₁ h₂).trans (SamePicture.of_eq (congrArg₂ Diagram.comp
    (tslab_congr (a' := fun i => canon y₀ (i + l.length))
      (b' := fun i => zigMid x ξ₁ c ξ₂ x₂ y₀ l.length (i + l.length))
      (fun i hi => by
        obtain rfl : i = 0 := by
          have hi' : i < 1 := hi
          omega
        exact congrArg (canon y₀) (Nat.zero_add _).symm)
      (fun i hi => (zigMid_add (show i < 3 from hi)).symm))
    (tslab_congr (a' := fun i => zigMid x ξ₁ c ξ₂ x₂ y₀ l.length (i + l.length))
      (b' := fun i => canon y₀ (i + l.length))
      (fun i hi => (zigMid_add (show i < 3 from hi)).symm)
      (fun i hi => by
        obtain rfl : i = 0 := by
          have hi' : i < 1 := hi
          omega
        exact congrArg (canon y₀) (Nat.zero_add _).symm))))
  -- the rows are separated by horizontal lines
  have hZend : ∀ e ∈ (zz x x₂ w (canon y₀ l.length) (ξ₂, canon y₀ l.length - 1 / 2)
      (ξ₁, canon y₀ l.length + 1 / 2) : Diagram S).edges, ∀ p : ℝ × ℝ, e.EndsAt p →
      canon y₀ l.length - 1 / 2 ≤ p.2 ∧ p.2 ≤ canon y₀ l.length + 1 / 2 := by
    intro e he p hp
    rw [zz_edges hz] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have key : p = (x, canon y₀ l.length) ∨ p = (ξ₂, canon y₀ l.length - 1 / 2) ∨
        p = (ξ₁, canon y₀ l.length + 1 / 2) ∨ p = (x₂, canon y₀ l.length) := by
      rcases he with rfl | rfl | rfl
      · rcases (mkEdge_endsAt_iff _ _ _).1 hp with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
      · rcases (zzMid_endsAt _ _ _ _).1 hp with h | h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inl h.symm))
      · rcases (mkEdge_endsAt_iff _ _ _).1 hp with h | h
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inr (Or.inr h.symm))
    rcases key with rfl | rfl | rfl | rfl <;> constructor <;> dsimp only <;> linarith
  have hRend : ∀ e ∈ (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
      fun i => canon y₀ (i + (l.length + 1)) : Diagram S).edges, ∀ p : ℝ × ℝ, e.EndsAt p →
      p.2 ≤ canon y₀ l.length - 1 := by
    intro e he p hp
    obtain ⟨i, -, rfl | rfl⟩ := strip_endsAt hSR he hp
    all_goals
      have e := canon_sub_canon y₀ (i + (l.length + 1)) l.length
      push_cast at e
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      dsimp only
      linarith
  have hZl := (zz_left (S := S) (w := w) hz).trans (strip_left (S := S) (X := r)
    (a := fun i => canon y₀ (i + (l.length + 1))) (b := fun i => canon y₀ (i + (l.length + 1)))
    hx).symm
  have hZr := (zz_right (S := S) (w := w) hz).trans (strip_right (S := S) (X := r)
    (a := fun i => canon y₀ (i + (l.length + 1))) (b := fun i => canon y₀ (i + (l.length + 1)))
    hx).symm
  have sZR : ∃ α β : ℝ, Separated
      (zz x x₂ w (canon y₀ l.length) (ξ₂, canon y₀ l.length - 1 / 2)
        (ξ₁, canon y₀ l.length + 1 / 2) : Diagram S)
      (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
        fun i => canon y₀ (i + (l.length + 1))) α β :=
    exists_separated_of_lt_of_le (α := 0) (β := canon y₀ l.length - 3 / 4)
      (fun e he p hp => by
        have := (hZend e he p hp).1
        linarith)
      (fun b hb => by
        rw [zz_boxes hz] at hb
        exact absurd hb List.not_mem_nil)
      (fun e he p hp => by
        have := hRend e he p hp
        linarith)
      (fun b hb => by
        rw [strip_boxes] at hb
        exact absurd hb List.not_mem_nil)
  have dZR := stack_data hZl hZr sZR
  have sL : ∃ α β : ℝ, Separated (strip x x₂ l (canon y₀) (canon y₀) : Diagram S)
      ((zz x x₂ w (canon y₀ l.length) (ξ₂, canon y₀ l.length - 1 / 2)
          (ξ₁, canon y₀ l.length + 1 / 2)).stack
        (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
          fun i => canon y₀ (i + (l.length + 1)))) α β :=
    exists_separated_of_lt_of_le (α := 0) (β := canon y₀ l.length + 1 / 2)
      (fun e he p hp => by
        obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt hSL he hp
        all_goals
          have e := canon_sub_canon y₀ i l.length
          have hi' : (i : ℝ) + 1 ≤ l.length := by exact_mod_cast hi
          dsimp only
          linarith)
      (fun b hb => by
        rw [strip_boxes] at hb
        exact absurd hb List.not_mem_nil)
      (fun e he p hp => by
        rw [dZR.2.2.1] at he
        rcases List.mem_append.1 he with he | he
        · have := (hZend e he p hp).2
          linarith
        · have := hRend e he p hp
          linarith)
      (fun b hb => by
        rw [dZR.2.2.2.1, zz_boxes hz, strip_boxes] at hb
        exact absurd hb List.not_mem_nil)
  -- assembly
  have hSL₁ : StripOK x c l.length (canon y₀) (canon y₀) :=
    ⟨hxc, canon_decr y₀ _, canon_decr y₀ _⟩
  have hSL₂ : StripOK c x₂ l.length (canon y₀) (canon y₀) :=
    ⟨hcx, canon_decr y₀ _, canon_decr y₀ _⟩
  have hSR₁ : StripOK x c r.length (fun i => canon y₀ (i + (l.length + 1)))
      fun i => canon y₀ (i + (l.length + 1)) := ⟨hxc, hcr, hcr⟩
  have hSR₂ : StripOK c x₂ r.length (fun i => canon y₀ (i + (l.length + 1)))
      fun i => canon y₀ (i + (l.length + 1)) := ⟨hcx, hcr, hcr⟩
  refine (stack_stack_comp_samePicture_of_frames eL eZ eR
    ((strip_right hxc).trans (strip_left hcx).symm)
    ((strip_outs hSL₁).trans (strip_ins hSL₂).symm)
    ((tslab_right hZ₁).trans (tslab_left hZ₂).symm)
    ((tslab_outs hZ₁).trans (tslab_ins hZ₂).symm)
    ((strip_right hxc).trans (strip_left hcx).symm)
    ((strip_outs hSR₁).trans (strip_ins hSR₂).symm) hZl hZr
    ((strip_left hx).trans (zz_left hz).symm) ((strip_right hx).trans (zz_right hz).symm)
    ((tslab_right hZ₁).trans (strip_right hxc).symm)
    ((strip_right hxc).trans (tslab_right hZ₁).symm) sZR sL).trans ?_
  refine (SamePicture.comp col₁ col₂ ((tslab_right hT₁).trans (tslab_left hT₂).symm)
    ((tslab_outs hT₁).trans (Eq.trans ?_ (tslab_ins hT₂).symm))).symm
  rw [List.append_assoc]
  rfl

end Zig

/-- A standard cup above a wire, followed by the standard cap of that wire and the lower leg of
the cup, is isotopic, with the sides kept fixed, to the zig-zag piece that turns down at the
node of the cap and up at the node of the cup. -/
theorem cslab_comp_cslab_isoRel_zzs_zig {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁)
    (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List S.wordSig.Label) (w : S.wordSig.Label) :
    ((cslab x ξ₁ x₁ y₀ ⟨l, .cup w, w :: r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l ++ [w], .cap w, r⟩)).IsoRel
      (zzs x x₂ y₀ l w r (ξ₂, canon y₀ l.length - 1 / 2) (ξ₁, canon y₀ l.length + 1 / 2)) := by
  have e1 := tslab_comp_tslab_movesRel (tslabOK_zig_cup (S := S) h₀ h₁ h₂ h₃ y₀ l r w)
    (tslabOK_zig_cap (S := S) h₀ h₁ h₂ h₃ y₀ l r w)
    (tslabOK_cslab h₀ h₁ y₀ ⟨l, .cup w, w :: r⟩) (tslabOK_cslab h₂ h₃ y₀ ⟨l ++ [w], .cap w, r⟩)
    (by
      show l ++ ([w, S.wordSig.dual w] ++ w :: r) = l ++ [w] ++ ([S.wordSig.dual w, w] ++ r)
      rw [List.append_assoc]
      rfl)
  exact e1.isoRel.symm.trans (zzs_samePicture_tslab_comp_tslab h₀ h₁ h₂ h₃ y₀ l r w).symm.isoRel

end Diagram

end Autonomous
