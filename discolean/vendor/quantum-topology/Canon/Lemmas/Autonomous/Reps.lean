/-
Standard diagrams side by side and one above the other.
-/
import Canon.Lemmas.Autonomous.StdSweep

/-!
# Representatives that can be composed

Two composable words have diagrams that can be drawn side by side, and any two words have
diagrams that can be drawn one above the other.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

/-- The end points of the edges and the boxes of a chain at the level `y₀` whose outputs lie
below that level lie below it. -/
theorem chain_lt (y₀ : ℝ) (w : List (Slab S.wordSig)) :
    ∀ {c : ℕ → ℝ}, StrictMono c → ∀ {X Y : List (S.Obj × ℤ)}, IsPath X w Y → ∀ {b : ℕ → ℝ},
      (∀ i j, i < j → j < Y.length → b j < b i) → (∀ i, i < Y.length → b i < y₀) →
      (∀ e ∈ (chain y₀ c X w b).edges, ∀ p, e.EndsAt p → p.2 < y₀) ∧
        ∀ bx ∈ (chain y₀ c X w b).boxes, bx.1.2 < y₀ := by
  have hcan : ∀ i : ℕ, canon y₀ i < y₀ := by
    intro i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [canon]
    linarith
  induction w with
  | nil =>
    intro c hc X Y hw b hb hby
    cases hw
    have hS : StripOK (c 0) (c 1) X.length (canon y₀) b :=
      ⟨hc Nat.zero_lt_one, canon_decr y₀ _, hb⟩
    refine ⟨fun e he p hp => ?_, fun bx hbx => ?_⟩
    · obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt hS he hp
      · exact hcan i
      · exact hby i hi
    · have : bx ∈ (strip (c 0) (c 1) X (canon y₀) b : Diagram S).boxes := hbx
      rw [strip_boxes] at this
      exact absurd this List.not_mem_nil
  | cons s w ih =>
    intro c hc X Y hw b hb hby
    obtain ⟨rfl, hw'⟩ := hw
    have hc' : StrictMono fun i => c (i + 2) := fun i j hij => hc (by omega)
    have h01 := hc Nat.zero_lt_one
    have h12 := hc (by norm_num : 1 < 2)
    have hfr := chain_frame hc' hw' hb y₀
    obtain ⟨ih1, ih2⟩ := ih hc' hw' hb hby
    have hOK := tslabOK_cslab h01 h12 y₀ s
    have hη : y₀ - (s.left.length : ℝ) - 1 / 2 < y₀ := by
      have : (0 : ℝ) ≤ s.left.length := Nat.cast_nonneg _
      linarith
    have e : chain y₀ c s.src (s :: w) b =
        (cslab (c 0) (c 1) (c 2) y₀ s).hcomp (chain y₀ (fun i => c (i + 2)) s.tgt w b)
          (by rw [hfr.1]; exact cslab_right h01 h12 y₀ s)
          (by rw [hfr.2.2.1]; exact cslab_outs h01 h12 y₀ s) :=
      comp_eq _ _ _ _
    rw [e]
    refine ⟨fun e he p hp => ?_, fun bx hbx => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · rcases tslab_endsAt hOK he hp with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
        · exact hη
        · exact hcan i
        · exact hcan i
      · exact ih1 e he p hp
    · rcases List.mem_append.1 hbx with hbx | hbx
      · rw [tslab_box hOK hbx]
        exact hη
      · exact ih2 bx hbx

/-- A diagram can be redrawn in any rectangle with the same left and right sides whose lower
and upper sides leave the end points of its edges and its boxes strictly between them. -/
theorem exists_frame (D : Diagram S) {β τ : ℝ} (hβτ : β < τ)
    (he : ∀ e ∈ D.edges, ∀ p, e.EndsAt p → β < p.2 ∧ p.2 < τ)
    (hb : ∀ bx ∈ D.boxes, β < bx.1.2 ∧ bx.1.2 < τ) :
    ∃ E : Diagram S, E.left = D.left ∧ E.right = D.right ∧ E.bottom = β ∧ E.top = τ ∧
      E.edges = D.edges ∧ E.boxes = D.boxes ∧ E.ins = D.ins ∧ E.outs = D.outs :=
  ⟨{ D with
      bottom := β
      top := τ
      bottom_lt_top := hβτ
      edge_mem := fun e h p hp =>
        ⟨(D.edge_mem e h p hp).1, (D.edge_mem e h p hp).2.1, he e h p hp⟩
      box_mem := fun bx h => ⟨(D.box_mem bx h).1, (D.box_mem bx h).2.1, hb bx h⟩ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two composable words are the sweeps of two diagrams that can be drawn side by side. -/
theorem exists_isComp_of_isPath {X Y Z : List (S.Obj × ℤ)} {w w' : List (Slab S.wordSig)}
    (hw : IsPath X w Y) (hw' : IsPath Y w' Z) :
    ∃ D E F : Diagram S, D.dom = X ∧ D.cod = Y ∧ E.dom = Y ∧ E.cod = Z ∧ D.sweep = w ∧
      E.sweep = w' ∧ F.IsComp D E := by
  have hc' : StrictMono fun i : ℕ => 1 + (i : ℝ) / (2 * w'.length + 1) := by
    intro i j hij
    have h := strictMono_std w'.length hij
    dsimp only at h ⊢
    linarith
  have hD := chain_frame (strictMono_std w.length) hw (canon_decr 0 _) 0
  have hE := chain_frame hc' hw' (canon_decr 0 _) 0
  have h1 : (std X w).right = (chain 0 (fun i : ℕ => 1 + (i : ℝ) / (2 * w'.length + 1)) Y w'
      (canon 0)).left := by
    rw [hE.1, std, hD.2.1]
    have : (2 * (w.length : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  have h2 : (std X w).outs = (chain 0 (fun i : ℕ => 1 + (i : ℝ) / (2 * w'.length + 1)) Y w'
      (canon 0)).ins := by
    rw [hE.2.2.1, std, hD.2.2.2]
  refine ⟨std X w, chain 0 (fun i : ℕ => 1 + (i : ℝ) / (2 * w'.length + 1)) Y w' (canon 0),
    (std X w).hcomp _ h1 h2, std_dom hw, std_cod hw, ?_, ?_, std_sweep hw,
    chain_sweep hc' hw' (canon_decr 0 _) 0, hcomp_isComp _ _ h1 h2⟩
  · show (chain 0 _ Y w' (canon 0)).ins.map Prod.snd = Y
    rw [hE.2.2.1, hts_map_snd]
  · show (chain 0 _ Y w' (canon 0)).outs.map Prod.snd = Z
    rw [hE.2.2.2, hts_map_snd]

/-- Two words are the sweeps of two diagrams that can be drawn one above the other. -/
theorem exists_isTensor_of_isPath {X Y X' Y' : List (S.Obj × ℤ)}
    {w w' : List (Slab S.wordSig)} (hw : IsPath X w Y) (hw' : IsPath X' w' Y') :
    ∃ D E F : Diagram S, D.dom = X ∧ D.cod = Y ∧ E.dom = X' ∧ E.cod = Y' ∧ D.sweep = w ∧
      E.sweep = w' ∧ F.IsTensor D E := by
  have hD := chain_frame (strictMono_std w.length) hw (canon_decr 0 _) 0
  set y₁ : ℝ := (std X w).bottom with hy₁
  have hcan : ∀ i : ℕ, canon y₁ i < y₁ := by
    intro i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [canon]
    linarith
  have hE₀ := chain_frame (strictMono_std w'.length) hw' (canon_decr y₁ _) y₁
  obtain ⟨hlt1, hlt2⟩ := chain_lt y₁ w' (strictMono_std w'.length) hw' (canon_decr y₁ _)
    fun i _ => hcan i
  set E₀ : Diagram S := chain y₁ (fun i : ℕ => (i : ℝ) / (2 * w'.length + 1)) X' w' (canon y₁)
    with hE₀def
  obtain ⟨E, e1, e2, -, e4, e5, e6, e7, e8⟩ := exists_frame E₀
    (β := min E₀.bottom (y₁ - 1)) (τ := y₁)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    (fun e he p hp => ⟨lt_of_le_of_lt (min_le_left _ _) (E₀.edge_mem e he p hp).2.2.1,
      hlt1 e he p hp⟩)
    (fun bx hbx => ⟨lt_of_le_of_lt (min_le_left _ _) (E₀.box_mem bx hbx).2.2.1, hlt2 bx hbx⟩)
  have h1 : (std X w).left = E.left := by
    rw [e1, hE₀.1, std, hD.1]
    simp
  have h2 : (std X w).right = E.right := by
    rw [e2, hE₀.2.1, std, hD.2.1]
    have : (2 * (w.length : ℝ) + 1) ≠ 0 := by positivity
    have : (2 * (w'.length : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  refine ⟨std X w, E, (std X w).vcomp E h1 h2 ⟨0, E.top, separated_of_top_le _ E e4.le⟩,
    std_dom hw, std_cod hw, ?_, ?_, std_sweep hw, ?_, vcomp_isTensor _ E h1 h2 e4.le⟩
  · show E.ins.map Prod.snd = X'
    rw [e7, hE₀.2.2.1, hts_map_snd]
  · show E.outs.map Prod.snd = Y'
    rw [e8, hE₀.2.2.2, hts_map_snd]
  · have hsw : E.sweep = E₀.sweep := by
      unfold sweep dom
      rw [e5, e6, e7]
    rw [hsw]
    exact chain_sweep (strictMono_std w'.length) hw' (canon_decr y₁ _) y₁

end Diagram

end Autonomous
