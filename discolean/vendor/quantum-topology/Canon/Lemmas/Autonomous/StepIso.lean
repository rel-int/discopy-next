/-
Rewriting steps of words of slabs are planar isotopies of standard diagrams.
-/
import Canon.Lemmas.Autonomous.TwoNodeLeft
import Canon.Lemmas.Autonomous.TwoNodeRight
import Canon.Lemmas.Autonomous.ZagCut
import Canon.Lemmas.Autonomous.ZigCut

/-!
# Rewriting steps are planar isotopies

The standard diagrams of two words of slabs that differ by one relation of the word category, an
interchange of two slabs or a zig-zag, are planar isotopic.

## Main results

* `Autonomous.Diagram.std_planarIsotopic_of_step`: a rewriting step of words gives a planar
  isotopy of their standard diagrams.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

/-! ### The three local isotopies -/

/-- **Interchange.**  Two standard slabs side by side whose generators act on disjoint strands,
the first above the second, are isotopic, with the sides kept fixed, to the two standard slabs
with the generators in the other order. -/
theorem cslab_comp_cslab_interchange {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁)
    (h₂ : x₁ < ξ₂) (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l m r : List S.wordSig.Label)
    (g g' : Gen S.wordSig) :
    ((cslab x ξ₁ x₁ y₀ ⟨l, g, m ++ (g'.dom ++ r)⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l ++ (g.cod ++ m), g', r⟩)).IsoRel
      ((cslab x ξ₁ x₁ y₀ ⟨l ++ (g.dom ++ m), g', r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l, g, m ++ (g'.cod ++ r)⟩)) := by
  have a₁ : x < ξ₂ := h₀.trans (h₁.trans h₂)
  have a₂ : ξ₁ < x₂ := h₁.trans (h₂.trans h₃)
  exact (cslab_comp_cslab_isoRel_twoNode h₀ h₁ h₂ h₃ y₀ l m r g g').trans
    ((twoNode_movesRel h₀ a₂ a₁ h₃ a₁ h₃ h₀ a₂ y₀ l m r g g').isoRel.trans
      (cslab_comp_cslab_isoRel_twoNode' h₀ h₁ h₂ h₃ y₀ l m r g g').symm)

/-- The conditions on the zig-zag piece between horizontal wires, for two points half a unit
below and above the height of the wire. -/
theorem zzsOK_half {x x₂ ξ ξ' : ℝ} (h₀ : x < ξ) (h₁ : ξ < x₂) (h₀' : x < ξ') (h₁' : ξ' < x₂)
    (y₀ : ℝ) (n : ℕ) :
    ZZSOK x x₂ y₀ n (ξ, canon y₀ n - 1 / 2) (ξ', canon y₀ n + 1 / 2) ∧
      ZZSOK x x₂ y₀ n (ξ, canon y₀ n + 1 / 2) (ξ', canon y₀ n - 1 / 2) := by
  refine ⟨⟨⟨h₀, h₁, h₀', h₁', Or.inl ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩,
    ⟨⟨h₀, h₁, h₀', h₁', Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩⟩ <;> simp only <;> linarith

/-- **Zig-zag.**  A standard cup above a wire, followed by the standard cap of that wire and the
lower leg of the cup, is isotopic, with the sides kept fixed, to a strip of horizontal wires. -/
theorem cslab_comp_cslab_zig {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂)
    (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List S.wordSig.Label) (w : S.wordSig.Label) :
    ((cslab x ξ₁ x₁ y₀ ⟨l, .cup w, w :: r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l ++ [w], .cap w, r⟩)).IsoRel
      (strip x x₂ (l ++ w :: r) (canon y₀) (canon y₀)) := by
  have a₁ : x < ξ₂ := h₀.trans (h₁.trans h₂)
  have a₂ : ξ₁ < x₂ := h₁.trans (h₂.trans h₃)
  have k := (zzsOK_half a₁ h₃ h₀ a₂ y₀ l.length).1
  have k' := (zzsOK_half h₀ a₂ a₁ h₃ y₀ l.length).1
  exact (cslab_comp_cslab_isoRel_zzs_zig h₀ h₁ h₂ h₃ y₀ l r w).trans
    ((zzs_movesRel k k' Iff.rfl w r).isoRel.trans (zzs_isoRel_strip k' (h₁.trans h₂) w r))

/-- **Zig-zag, the other way.**  A standard cup below a wire, followed by the standard cap of
that wire and the upper leg of the cup, is isotopic, with the sides kept fixed, to a strip of
horizontal wires. -/
theorem cslab_comp_cslab_zag {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂)
    (h₃ : ξ₂ < x₂) (y₀ : ℝ) (l r : List S.wordSig.Label) (w : S.wordSig.Label) :
    ((cslab x ξ₁ x₁ y₀ ⟨l ++ [S.wordSig.dual w], .cup w, r⟩).comp
        (cslab x₁ ξ₂ x₂ y₀ ⟨l, .cap w, S.wordSig.dual w :: r⟩)).IsoRel
      (strip x x₂ (l ++ S.wordSig.dual w :: r) (canon y₀) (canon y₀)) := by
  have a₁ : x < ξ₂ := h₀.trans (h₁.trans h₂)
  have a₂ : ξ₁ < x₂ := h₁.trans (h₂.trans h₃)
  have k := (zzsOK_half a₁ h₃ h₀ a₂ y₀ l.length).2
  have k' := (zzsOK_half h₀ a₂ a₁ h₃ y₀ l.length).2
  exact (cslab_comp_cslab_isoRel_zzs_zag h₀ h₁ h₂ h₃ y₀ l r w).trans
    ((zzs_movesRel k k' Iff.rfl (S.wordSig.dual w) r).isoRel.trans
      (zzs_isoRel_strip k' (h₁.trans h₂) (S.wordSig.dual w) r))

/-! ### Chains -/

variable {y₀ x₀ : ℝ}

/-- The left side of a chain. -/
theorem IsChainT.left_eq {w : List (Slab S.wordSig)} {T D : Diagram S}
    (h : IsChainT y₀ x₀ w T D) : D.left = x₀ := by
  cases h with
  | nil T => rfl
  | cons h₀ h₁ h => rw [comp_left, cslab_left h₀ h₁]

/-- A chain of a concatenated word is a chain of the first word followed by a chain of the
second. -/
theorem IsChainT.split {w w' : List (Slab S.wordSig)} {T D : Diagram S}
    (h : IsChainT y₀ x₀ (w ++ w') T D) :
    ∃ T', IsChainT y₀ x₀ w T' D ∧ IsChainT y₀ T'.left w' T T' := by
  induction w generalizing x₀ D with
  | nil =>
    refine ⟨D, ?_, ?_⟩
    · have := IsChainT.nil (y₀ := y₀) D
      rwa [h.left_eq] at this
    · rw [h.left_eq]
      exact h
  | cons s w ih =>
    cases h with
    | cons h₀ h₁ h =>
      obtain ⟨T', h1, h2⟩ := ih h
      exact ⟨T', IsChainT.cons h₀ h₁ h1, h2⟩

/-- A strip of horizontal wires at the standard heights in front of a chain is absorbed by the
chain. -/
theorem IsChainT.absorb_strip {q : List (Slab S.wordSig)} {x₂ xf x₁ : ℝ}
    {Y Z : List (S.Obj × ℤ)} {b : ℕ → ℝ} {T : Diagram S}
    (h : IsChainT y₀ x₂ q (strip xf x₁ Z (canon y₀) b) T) (hq : IsPath Y q Z) (hx : x₀ < x₂)
    (hxf : xf < x₁) (hb : ∀ i j, i < j → j < Z.length → b j < b i) :
    ∃ (xf' : ℝ) (D' : Diagram S), xf' < x₁ ∧
      IsChainT y₀ x₀ q (strip xf' x₁ Z (canon y₀) b) D' ∧
      ((strip x₀ x₂ Y (canon y₀) (canon y₀)).comp T).IsoRel D' := by
  cases q with
  | nil =>
    cases hq
    have hT : T = strip xf x₁ Y (canon y₀) b ∧ x₂ = xf := by
      cases h
      exact ⟨rfl, strip_left hxf⟩
    obtain ⟨rfl, rfl⟩ := hT
    have hx₁ : x₀ < x₁ := hx.trans hxf
    refine ⟨x₀, strip x₀ x₁ Y (canon y₀) b, hx₁, ?_, ?_⟩
    · have := IsChainT.nil (y₀ := y₀) (strip x₀ x₁ Y (canon y₀) b : Diagram S)
      rwa [strip_left hx₁] at this
    · exact strip_comp_strip_isoRel ⟨hx, canon_decr y₀ _, canon_decr y₀ _⟩
        ⟨hxf, canon_decr y₀ _, hb⟩
  | cons s q =>
    obtain ⟨rfl, hq'⟩ := hq
    cases h with
    | @cons _ ξ x₃ _ _ _ T₁ h₀ h₁ h =>
      obtain ⟨e1, -, e3, -⟩ := h.frame hq' (strip_ins ⟨hxf, canon_decr y₀ _, hb⟩)
      have hOK : StripOK x₀ x₂ s.src.length (canon y₀) (canon y₀) :=
        ⟨hx, canon_decr y₀ _, canon_decr y₀ _⟩
      have c1 : (strip x₀ x₂ s.src (canon y₀) (canon y₀) : Diagram S).right =
          (cslab x₂ ξ x₃ y₀ s).left := (strip_right hx).trans (cslab_left h₀ h₁ y₀ s).symm
      have c2 : (strip x₀ x₂ s.src (canon y₀) (canon y₀) : Diagram S).outs =
          (cslab x₂ ξ x₃ y₀ s).ins := (strip_outs hOK).trans (cslab_ins h₀ h₁ y₀ s).symm
      have c3 : (cslab x₂ ξ x₃ y₀ s).right = T₁.left := by rw [cslab_right h₀ h₁, e1]
      have c4 : (cslab x₂ ξ x₃ y₀ s).outs = T₁.ins := by rw [cslab_outs h₀ h₁, e3]
      refine ⟨xf, (cslab x₀ ξ x₃ y₀ s).comp T₁, hxf, IsChainT.cons (hx.trans h₀) h₁ h, ?_⟩
      rw [← comp_assoc _ _ _ c1 c2 c3 c4]
      exact (strip_comp_cslab_isoRel hx h₀ h₁).comp_left T₁
        (by rw [comp_right _ _ c1 c2]; exact c3) (by rw [comp_outs _ _ c1 c2]; exact c4)

/-- A chain of two slabs: the two standard slabs followed by the last piece. -/
theorem IsChainT.two {s₁ s₂ : Slab S.wordSig} {T D : Diagram S}
    (h : IsChainT y₀ x₀ [s₁, s₂] T D) :
    ∃ ξ₁ x₁ ξ₂ x₂, x₀ < ξ₁ ∧ ξ₁ < x₁ ∧ x₁ < ξ₂ ∧ ξ₂ < x₂ ∧ T.left = x₂ ∧
      D = (cslab x₀ ξ₁ x₁ y₀ s₁).comp ((cslab x₁ ξ₂ x₂ y₀ s₂).comp T) := by
  cases h with
  | @cons _ ξ₁ x₁ _ _ _ D₁ h₀ h₁ h =>
    cases h with
    | @cons _ ξ₂ x₂ _ _ _ D₂ h₂ h₃ h =>
      cases h
      exact ⟨ξ₁, x₁, ξ₂, _, h₀, h₁, h₂, h₃, rfl, rfl⟩

/-- Two standard slabs followed by a diagram, regrouped. -/
theorem cslab_comp_cslab_comp {x ξ₁ x₁ ξ₂ x₂ : ℝ} (h₀ : x < ξ₁) (h₁ : ξ₁ < x₁) (h₂ : x₁ < ξ₂)
    (h₃ : ξ₂ < x₂) (y₀ : ℝ) {s₁ s₂ : Slab S.wordSig} (hs : s₁.tgt = s₂.src) {T : Diagram S}
    (hT : T.left = x₂) (hTi : T.ins = hts s₂.tgt (canon y₀)) :
    (cslab x ξ₁ x₁ y₀ s₁).comp ((cslab x₁ ξ₂ x₂ y₀ s₂).comp T) =
        ((cslab x ξ₁ x₁ y₀ s₁).comp (cslab x₁ ξ₂ x₂ y₀ s₂)).comp T ∧
      ((cslab x ξ₁ x₁ y₀ s₁).comp (cslab x₁ ξ₂ x₂ y₀ s₂)).right = T.left ∧
      ((cslab x ξ₁ x₁ y₀ s₁).comp (cslab x₁ ξ₂ x₂ y₀ s₂)).outs = T.ins := by
  have c1 : (cslab x ξ₁ x₁ y₀ s₁).right = (cslab x₁ ξ₂ x₂ y₀ s₂).left :=
    (cslab_right h₀ h₁ y₀ s₁).trans (cslab_left h₂ h₃ y₀ s₂).symm
  have c2 : (cslab x ξ₁ x₁ y₀ s₁).outs = (cslab x₁ ξ₂ x₂ y₀ s₂).ins :=
    (cslab_outs h₀ h₁ y₀ s₁).trans
      ((congrArg (fun X => hts X (canon y₀)) hs).trans (cslab_ins h₂ h₃ y₀ s₂).symm)
  have c3 : (cslab x₁ ξ₂ x₂ y₀ s₂).right = T.left := (cslab_right h₂ h₃ y₀ s₂).trans hT.symm
  have c4 : (cslab x₁ ξ₂ x₂ y₀ s₂).outs = T.ins := (cslab_outs h₂ h₃ y₀ s₂).trans hTi.symm
  exact ⟨(comp_assoc _ _ _ c1 c2 c3 c4).symm, (comp_right _ _ c1 c2).trans c3,
    (comp_outs _ _ c1 c2).trans c4⟩

/-- A relation of the word category at the beginning of a chain gives an isotopy of the chain,
with the sides kept fixed. -/
theorem IsChainT.isoRel_of_basic {u v : List (Slab S.wordSig)} (hb : Basic u v)
    {q : List (Slab S.wordSig)} {X Y Z : List (S.Obj × ℤ)} {xf x₁ : ℝ} {b : ℕ → ℝ}
    {D : Diagram S} (h : IsChainT y₀ x₀ (u ++ q) (strip xf x₁ Z (canon y₀) b) D)
    (hu : IsPath X u Y) (hq : IsPath Y q Z) (hxf : xf < x₁)
    (hdec : ∀ i j, i < j → j < Z.length → b j < b i) :
    ∃ (xf' : ℝ) (D' : Diagram S), xf' < x₁ ∧
      IsChainT y₀ x₀ (v ++ q) (strip xf' x₁ Z (canon y₀) b) D' ∧ D.IsoRel D' := by
  obtain ⟨T', h1, h2⟩ := h.split
  obtain ⟨-, -, e3, -⟩ := h2.frame hq (strip_ins ⟨hxf, canon_decr y₀ _, hdec⟩)
  cases hb with
  | interchange l m r g g' =>
    obtain ⟨ξ₁, x₁', ξ₂, x₂, h₀, h₁, h₂', h₃, hT, rfl⟩ := h1.two
    obtain ⟨-, hmid, rfl⟩ := hu
    have hs' : (⟨l ++ (g.dom ++ m), g', r⟩ : Slab S.wordSig).tgt =
        (⟨l, g, m ++ (g'.cod ++ r)⟩ : Slab S.wordSig).src := by
      simp [Slab.src, Slab.tgt, List.append_assoc]
    have ht' : (⟨l, g, m ++ (g'.cod ++ r)⟩ : Slab S.wordSig).tgt =
        (⟨l ++ (g.cod ++ m), g', r⟩ : Slab S.wordSig).tgt := by
      simp [Slab.tgt, List.append_assoc]
    obtain ⟨a1, a2, a3⟩ := cslab_comp_cslab_comp h₀ h₁ h₂' h₃ y₀ hmid hT e3
    obtain ⟨b1, -, -⟩ := cslab_comp_cslab_comp h₀ h₁ h₂' h₃ y₀ hs' hT (ht' ▸ e3)
    have hnil : IsChainT y₀ x₂ [] T' T' := by
      have := IsChainT.nil (y₀ := y₀) T'
      rwa [hT] at this
    refine ⟨xf, _, hxf, (IsChainT.cons h₀ h₁ (IsChainT.cons h₂' h₃ hnil)).append h2, ?_⟩
    rw [a1, b1]
    exact (cslab_comp_cslab_interchange h₀ h₁ h₂' h₃ y₀ l m r g g').comp_left T' a2 a3
  | zig l r w =>
    obtain ⟨ξ₁, x₁', ξ₂, x₂, h₀, h₁, h₂', h₃, hT, rfl⟩ := h1.two
    obtain ⟨-, hmid, rfl⟩ := hu
    obtain ⟨a1, a2, a3⟩ := cslab_comp_cslab_comp h₀ h₁ h₂' h₃ y₀ hmid hT e3
    rw [hT] at h2
    have hY : (⟨l ++ [w], Gen.cap w, r⟩ : Slab S.wordSig).tgt = l ++ w :: r := by
      simp [Slab.tgt, Gen.cod]
    obtain ⟨xf', D', hxf', hD', hiso⟩ :=
      h2.absorb_strip (x₀ := x₀) hq (h₀.trans (h₁.trans (h₂'.trans h₃))) hxf hdec
    refine ⟨xf', D', hxf', hD', ?_⟩
    rw [a1]
    rw [hY] at hiso
    exact ((cslab_comp_cslab_zig h₀ h₁ h₂' h₃ y₀ l r w).comp_left T' a2 a3).trans hiso
  | zag l r w =>
    obtain ⟨ξ₁, x₁', ξ₂, x₂, h₀, h₁, h₂', h₃, hT, rfl⟩ := h1.two
    obtain ⟨-, hmid, rfl⟩ := hu
    obtain ⟨a1, a2, a3⟩ := cslab_comp_cslab_comp h₀ h₁ h₂' h₃ y₀ hmid hT e3
    rw [hT] at h2
    have hY : (⟨l, Gen.cap w, S.wordSig.dual w :: r⟩ : Slab S.wordSig).tgt =
        l ++ S.wordSig.dual w :: r := by
      simp [Slab.tgt, Gen.cod]
    obtain ⟨xf', D', hxf', hD', hiso⟩ :=
      h2.absorb_strip (x₀ := x₀) hq (h₀.trans (h₁.trans (h₂'.trans h₃))) hxf hdec
    refine ⟨xf', D', hxf', hD', ?_⟩
    rw [a1]
    rw [hY] at hiso
    exact ((cslab_comp_cslab_zag h₀ h₁ h₂' h₃ y₀ l r w).comp_left T' a2 a3).trans hiso

/-- **Rewriting steps are isotopies.**  The standard diagrams of two words that differ by one
rewriting step are planar isotopic. -/
theorem std_planarIsotopic_of_step {X Y : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)}
    (hw : IsPath X w Y) (hs : Step w w') : (std X w).PlanarIsotopic (std X w') := by
  obtain ⟨p, q, hb⟩ := hs
  rename_i u v
  obtain ⟨X₁, hp, hrest⟩ := isPath_append_iff.1 hw
  obtain ⟨X₂, hu, hq⟩ := isPath_append_iff.1 hrest
  have hc := strictMono_std (p ++ (u ++ q)).length
  have hlast : (2 * (p ++ (u ++ q)).length : ℝ) / (2 * (p ++ (u ++ q)).length + 1) <
      ((2 * (p ++ (u ++ q)).length + 1 : ℕ) : ℝ) / (2 * (p ++ (u ++ q)).length + 1) := by
    have := hc (Nat.lt_succ_self (2 * (p ++ (u ++ q)).length))
    simpa using this
  have hch := isChainT_chain (S := S) 0 (p ++ (u ++ q))
    (fun i : ℕ => (i : ℝ) / (2 * (p ++ (u ++ q)).length + 1)) hc X (canon 0)
  rw [isPath_endOf hw] at hch
  obtain ⟨T', h1, h2⟩ := hch.split
  have hxf := hc (Nat.lt_succ_self (2 * (p ++ (u ++ q)).length))
  obtain ⟨xf', T'', hxf', hT'', hiso⟩ := h2.isoRel_of_basic hb hu hq hxf (canon_decr 0 _)
  obtain ⟨-, -, e3, -⟩ := h2.frame hrest (strip_ins ⟨hxf, canon_decr 0 _, canon_decr 0 _⟩)
  obtain ⟨D', hD', hiso'⟩ := h1.isoRel_tail hp e3 hiso
  rw [(IsoRel.frame hiso).1] at hT''
  have hfin := (hD'.append hT'').moves_std
    (isPath_append_iff.2 ⟨X₁, hp, isPath_append_iff.2 ⟨X₂, hb.isPath hu, hq⟩⟩) hxf'
    (canon_decr 0 _)
  exact hiso'.planarIsotopic.trans hfin.planarIsotopic

end Diagram

end Autonomous
