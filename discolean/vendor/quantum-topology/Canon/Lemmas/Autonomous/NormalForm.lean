/-
The normal form of a diagram: a chain of standard slabs.
-/
import Canon.Lemmas.Autonomous.Chain
import Canon.Lemmas.Autonomous.Cut
import Canon.Lemmas.Autonomous.OneVertex
import Canon.Lemmas.Autonomous.Shear
import Canon.Lemmas.Autonomous.ZeroVertex
import Mathlib.Data.Set.Card

/-!
# Normal forms of diagrams

Every diagram of the graphical language of autonomous categories is planar isotopic to the
standard diagram of a word of slabs, one slab for each box and each turning point.  The diagram
is first moved so that its edges at the two sides are horizontal and its interior vertices
have distinct abscissas; then its interior vertices are peeled off one at a time, from the
right, and each piece with one vertex is turned into a standard slab.

## Main results

* `Autonomous.Diagram.exists_peel`: a generic diagram with an interior vertex has the picture of
  a generic diagram with one interior vertex less followed by a diagram with exactly one.
* `Autonomous.Diagram.exists_isChainT_of_isGeneric`: a generic diagram preceded by a strip from
  the standard heights is isotopic, with its sides kept fixed, to a chain of standard slabs.
* `Autonomous.Diagram.isoRel_strip_of_no_turn`: a generic diagram without boxes and without
  turning points is isotopic, with its sides kept fixed, to a strip.
* `Autonomous.Diagram.exists_planarIsotopic_std`: every diagram is planar isotopic to the
  standard diagram of a word from its domain to its codomain.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- In a generic diagram with an interior vertex there is a rightmost interior vertex `p` and a
vertical line strictly between the left side and `p` that has all the other interior vertices
strictly on its left. -/
theorem exists_rightmost (D : Diagram S) (hg : D.IsGeneric) (hne : D.vertices.Nonempty) :
    ∃ p ∈ D.vertices, ∃ c : ℝ, D.left < c ∧ c < p.1 ∧ ∀ q ∈ D.vertices, q ≠ p → q.1 < c := by
  obtain ⟨p, hp, hmax⟩ := D.finite_vertices.exists_maximalFor Prod.fst _ hne
  have hlt : ∀ q ∈ D.vertices, q ≠ p → q.1 < p.1 := by
    intro q hq hqp
    rcases lt_trichotomy q.1 p.1 with h | h | h
    · exact h
    · exact absurd (hg q hq p hp h) hqp
    · exact absurd (hmax hq h.le) (not_le.2 h)
  have hfin : (insert D.left (Prod.fst '' (D.vertices \ {p}))).Finite :=
    (D.finite_vertices.sdiff.image _).insert _
  obtain ⟨m, hm, hmmax⟩ := hfin.exists_maximalFor id _ (Set.insert_nonempty _ _)
  have hmp : m < p.1 := by
    rcases hm with rfl | ⟨q, ⟨hq, hqp⟩, rfl⟩
    · exact hp.1
    · exact hlt q hq hqp
  have hle : ∀ x ∈ insert D.left (Prod.fst '' (D.vertices \ {p})), x ≤ m := by
    intro x hx
    by_contra h
    exact h (hmmax hx (not_le.1 h).le)
  refine ⟨p, hp, (m + p.1) / 2, ?_, by linarith, fun q hq hqp => ?_⟩
  · have := hle D.left (Set.mem_insert _ _)
    linarith
  · have := hle q.1 (Set.mem_insert_of_mem _ ⟨q, ⟨hq, hqp⟩, rfl⟩)
    linarith

/-- A generic diagram with an interior vertex has the picture of a generic diagram with one
interior vertex less followed by a diagram with exactly one interior vertex. -/
theorem exists_peel (D : Diagram S) (hg : D.IsGeneric) (hne : D.vertices.Nonempty) :
    ∃ (D₁ D₂ : Diagram S) (h : D₁.right = D₂.left) (h' : D₁.outs = D₂.ins),
      D₁.left = D.left ∧ D₂.right = D.right ∧ D.SamePicture (hcomp D₁ D₂ h h') ∧
      D₁.IsGeneric ∧ D₁.vertices.ncard + 1 = D.vertices.ncard ∧ ∃ p, D₂.vertices = {p} := by
  obtain ⟨p, hp, c, hc₁, hc₂, hc⟩ := D.exists_rightmost hg hne
  have hne' : ∀ q ∈ D.vertices, q.1 ≠ c := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      exact hc₂.ne'
    · exact (hc q hq hqp).ne
  obtain ⟨D₁, D₂, h, h', hl, -, hr, hsame, hv₁, hv₂⟩ :=
    D.exists_cut c hc₁ (hc₂.trans hp.2.1) hne'
  have hv₁' : D₁.vertices = D.vertices \ {p} := by
    rw [hv₁]
    ext q
    constructor
    · rintro ⟨hq, hqc⟩
      refine ⟨hq, fun hqp => ?_⟩
      rw [Set.mem_singleton_iff] at hqp
      subst hqp
      exact absurd hqc (not_lt.2 hc₂.le)
    · rintro ⟨hq, hqp⟩
      exact ⟨hq, hc q hq hqp⟩
  have hv₂' : D₂.vertices = {p} := by
    rw [hv₂]
    ext q
    constructor
    · rintro ⟨hq, hqc⟩
      by_contra hqp
      exact absurd (hc q hq hqp) (not_lt.2 hqc.le)
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨hp, hc₂⟩
  refine ⟨D₁, D₂, h, h', hl, hr, hsame, ?_, ?_, p, hv₂'⟩
  · intro q hq q' hq' hqq'
    rw [hv₁'] at hq hq'
    exact hg q hq.1 q' hq'.1 hqq'
  · rw [hv₁']
    exact Set.ncard_sdiff_singleton_add_one hp D.finite_vertices

/-! ### Turning points of diagrams with the same picture and of composites -/

/-- Diagrams with the same picture have the same turning points. -/
theorem SamePicture.isTurn {D D' : Diagram S} (h : D.SamePicture D') {p : ℝ × ℝ}
    (hp : D.IsTurn p) : D'.IsTurn p := by
  obtain ⟨hbox, e, he, e', he', het, hes, hnum⟩ := hp
  have hmem := D.joint_mem e he e' he' (het.trans hes.symm)
  rw [het] at hmem
  have hbox' : p ∉ D'.boxes.map Prod.fst := by
    intro hb
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    exact hbox (List.mem_map_of_mem ((h.2.2.2.2.1 b).2 hb'))
  obtain ⟨f, hf, hfl, hfp⟩ := (h.2.2.2.2.2 p e.label).1
    ⟨e, he, rfl, het ▸ right_mem_segment ℝ e.src e.tgt⟩
  obtain ⟨f', hf', hfl', hfp'⟩ := (h.2.2.2.2.2 p e'.label).1
    ⟨e', he', rfl, hes ▸ left_mem_segment ℝ e'.src e'.tgt⟩
  have hn : f.num = e.num := congrArg Prod.snd hfl
  have hn' : f'.num = e'.num := congrArg Prod.snd hfl'
  have hne : f ≠ f' := by
    rintro rfl
    exact hnum (hn.symm.trans hn')
  obtain ⟨h1, h2⟩ := D'.planar f hf f' hf' hne p hfp hfp'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (D'.src_inj f hf f' hf' (h1.trans h2.symm) (h1 ▸ hbox')) hne
  · exact ⟨hbox', f', hf', f, hf, h2, h1, fun hc => hnum (hn.symm.trans (hc.symm.trans hn'))⟩
  · exact ⟨hbox', f, hf, f', hf', h1, h2, fun hc => hnum (hn.symm.trans (hc.trans hn'))⟩
  · exact absurd (D'.tgt_inj f hf f' hf' (h1.trans h2.symm) (h1 ▸ hbox')) hne

/-- The boxes of two diagrams side by side. -/
theorem comp_boxes (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    (D.comp E).boxes = D.boxes ++ E.boxes := by
  rw [comp_eq D E h₁ h₂]
  rfl

/-- The edges of two diagrams side by side. -/
theorem comp_edges (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    (D.comp E).edges = D.edges ++ E.edges := by
  rw [comp_eq D E h₁ h₂]
  rfl

/-- A turning point of the first of two diagrams side by side is a turning point of the
composite. -/
theorem IsTurn.comp_left {D E : Diagram S} (h₁ : D.right = E.left) (h₂ : D.outs = E.ins)
    {p : ℝ × ℝ} (hp : D.IsTurn p) : (D.comp E).IsTurn p := by
  obtain ⟨hbox, e, he, e', he', het, hes, hnum⟩ := hp
  refine ⟨?_, e, ?_, e', ?_, het, hes, hnum⟩
  · rw [comp_boxes D E h₁ h₂, List.map_append, List.mem_append]
    rintro (hb | hb)
    · exact hbox hb
    · obtain ⟨b, hb', hbp⟩ := List.mem_map.1 hb
      have h3 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
      have h4 := (E.box_mem b hb').1
      rw [het, ← hbp] at h3
      linarith
  · rw [comp_edges D E h₁ h₂]
    exact List.mem_append_left _ he
  · rw [comp_edges D E h₁ h₂]
    exact List.mem_append_left _ he'

/-- A turning point of the second of two diagrams side by side is a turning point of the
composite. -/
theorem IsTurn.comp_right {D E : Diagram S} (h₁ : D.right = E.left) (h₂ : D.outs = E.ins)
    {p : ℝ × ℝ} (hp : E.IsTurn p) : (D.comp E).IsTurn p := by
  obtain ⟨hbox, e, he, e', he', het, hes, hnum⟩ := hp
  refine ⟨?_, e, ?_, e', ?_, het, hes, hnum⟩
  · rw [comp_boxes D E h₁ h₂, List.map_append, List.mem_append]
    rintro (hb | hb)
    · obtain ⟨b, hb', hbp⟩ := List.mem_map.1 hb
      have h3 := (E.edge_mem e he e.tgt (Or.inr rfl)).1
      have h4 := (D.box_mem b hb').2.1
      rw [het, ← hbp] at h3
      linarith
    · exact hbox hb
  · rw [comp_edges D E h₁ h₂]
    exact List.mem_append_right _ he
  · rw [comp_edges D E h₁ h₂]
    exact List.mem_append_right _ he'

/-! ### From a generic diagram to a chain -/

open WordCat

/-- Heights that list a sorted list of inputs or outputs decrease. -/
theorem decr_of_eq_hts {l : List (ℝ × S.Obj × ℤ)} (hl : l.Pairwise fun x y => y.1 < x.1)
    {X : List (S.Obj × ℤ)} {a : ℕ → ℝ} (h : l = hts X a) :
    ∀ i j, i < j → j < X.length → a j < a i := by
  obtain ⟨a', h1, h2⟩ := exists_eq_hts l hl
  have hX : l.map Prod.snd = X := by rw [h, hts_map_snd]
  rw [hX] at h1
  have hlen : l.length = X.length := by rw [h, hts_length]
  have key := hts_eq_hts_iff.1 (h.symm.trans h1)
  intro i j hij hj
  rw [key i (hij.trans hj), key j hj]
  exact h2 i j hij (hlen ▸ hj)

/-- A diagram without interior vertices, preceded by a strip from the standard heights, is
isotopic to a strip from the standard heights. -/
theorem exists_isChainT_of_vertices_eq_empty (E : Diagram S) (hE : E.vertices = ∅) (x₀ y₀ : ℝ)
    (hx : x₀ < E.left) (a : ℕ → ℝ) (ha : E.ins = hts E.dom a) :
    ∃ (w : List (Slab S.wordSig)) (x : ℝ) (b : ℕ → ℝ) (D' : Diagram S),
      IsPath E.dom w E.cod ∧ x < E.right ∧ E.outs = hts E.cod b ∧
      IsChainT y₀ x₀ w (strip x E.right E.cod (canon y₀) b) D' ∧
      ((strip x₀ E.left E.dom (canon y₀) a).comp E).IsoRel D' ∧ w = [] := by
  obtain ⟨a', b', hOK, hsame⟩ := E.exists_strip_of_vertices_eq_empty hE
  have hins : E.ins = hts E.dom a' := by rw [hsame.2.2.1, strip_ins hOK]
  have haa' : ∀ i, i < E.dom.length → a i = a' i := hts_eq_hts_iff.1 (ha.symm.trans hins)
  have hstrip : (strip E.left E.right E.dom a' b' : Diagram S) = strip E.left E.right E.dom a b' :=
    strip_congr fun i hi => ⟨(haa' i hi).symm, rfl⟩
  have hOK' : StripOK E.left E.right E.dom.length a b' :=
    ⟨hOK.1, fun i j hij hj => by
      rw [haa' i (hij.trans hj), haa' j hj]
      exact hOK.2.1 i j hij hj, hOK.2.2⟩
  have houts : E.outs = hts E.dom b' := by rw [hsame.2.2.2.1, strip_outs hOK]
  have hcod : E.cod = E.dom := by
    show E.outs.map Prod.snd = _
    rw [houts, hts_map_snd]
  have hS₀ : StripOK x₀ E.left E.dom.length (canon y₀) a := ⟨hx, canon_decr y₀ _, hOK'.2.1⟩
  refine ⟨[], x₀, b', strip x₀ E.right E.cod (canon y₀) b', hcod.symm,
    hx.trans E.left_lt_right, ?_, ?_, ?_, rfl⟩
  · rw [hcod]
    exact houts
  · have := IsChainT.nil (y₀ := y₀) (strip x₀ E.right E.cod (canon y₀) b' : Diagram S)
    rwa [strip_left (hx.trans E.left_lt_right)] at this
  · rw [hcod]
    have e1 : ((strip x₀ E.left E.dom (canon y₀) a).comp E).IsoRel
        ((strip x₀ E.left E.dom (canon y₀) a).comp (strip E.left E.right E.dom a b')) := by
      rw [← hstrip]
      exact (SamePicture.comp (SamePicture.refl _) hsame (strip_right hx)
        (by rw [strip_outs hS₀, ha])).isoRel
    exact e1.trans (strip_comp_strip_isoRel hS₀ hOK')

/-- A generic diagram, preceded by a strip from the standard heights, is isotopic, with its
sides kept fixed, to a chain of standard slabs followed by a strip from the standard heights.
The chain has no slab when the diagram has neither boxes nor turning points. -/
theorem exists_isChainT_of_isGeneric : ∀ (n : ℕ) (E : Diagram S), E.IsGeneric →
    E.vertices.ncard = n → ∀ (x₀ y₀ : ℝ), x₀ < E.left → ∀ a : ℕ → ℝ, E.ins = hts E.dom a →
    ∃ (w : List (Slab S.wordSig)) (x : ℝ) (b : ℕ → ℝ) (D' : Diagram S),
      IsPath E.dom w E.cod ∧ x < E.right ∧ E.outs = hts E.cod b ∧
      IsChainT y₀ x₀ w (strip x E.right E.cod (canon y₀) b) D' ∧
      ((strip x₀ E.left E.dom (canon y₀) a).comp E).IsoRel D' ∧
      (E.boxes = [] → (∀ p, ¬ E.IsTurn p) → w = []) := by
  intro n
  induction n with
  | zero =>
    intro E _ hn x₀ y₀ hx a ha
    obtain ⟨w, x, b, D', h1, h2, h3, h4, h5, h6⟩ := E.exists_isChainT_of_vertices_eq_empty
      ((Set.ncard_eq_zero E.finite_vertices).1 hn) x₀ y₀ hx a ha
    exact ⟨w, x, b, D', h1, h2, h3, h4, h5, fun _ _ => h6⟩
  | succ n ih =>
    intro E hg hn x₀ y₀ hx a ha
    have hne : E.vertices.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      rw [h, Set.ncard_empty] at hn
      omega
    obtain ⟨D₁, D₂, h, h', hl, hr, hsame, hg₁, hcard, p, hp⟩ := E.exists_peel hg hne
    have hn₁ : D₁.vertices.ncard = n := by omega
    rw [← comp_eq] at hsame
    have hins : E.ins = D₁.ins := by rw [hsame.2.2.1, comp_ins]
    have houts : E.outs = D₂.outs := by rw [hsame.2.2.2.1, comp_outs _ _ h h']
    have hdom : E.dom = D₁.dom := congrArg (List.map Prod.snd) hins
    have hcod : E.cod = D₂.cod := congrArg (List.map Prod.snd) houts
    have ha₁ : D₁.ins = hts D₁.dom a := by rw [← hins, ← hdom]; exact ha
    obtain ⟨w₁, x, b₁, D₁', hw₁, hx₁, hb₁, hch₁, hiso₁, hnil₁⟩ :=
      ih D₁ hg₁ hn₁ x₀ y₀ (hl ▸ hx) a ha₁
    have hD₁ : E.boxes = [] → (∀ q, ¬ E.IsTurn q) →
        D₁.boxes = [] ∧ ∀ q, ¬ D₁.IsTurn q := by
      intro hEb hEt
      refine ⟨List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_,
        fun q hq => hEt q (hsame.symm.isTurn (hq.comp_left h h'))⟩
      have : b ∈ E.boxes := (hsame.2.2.2.2.1 b).2 (by
        rw [comp_boxes _ _ h h']
        exact List.mem_append_left _ hb)
      rw [hEb] at this
      exact List.not_mem_nil this
    have hD₂ : E.boxes = [] → (∀ q, ¬ E.IsTurn q) →
        D₂.boxes = [] ∧ ∀ q, ¬ D₂.IsTurn q := by
      intro hEb hEt
      refine ⟨List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_,
        fun q hq => hEt q (hsame.symm.isTurn (hq.comp_right h h'))⟩
      have : b ∈ E.boxes := (hsame.2.2.2.2.1 b).2 (by
        rw [comp_boxes _ _ h h']
        exact List.mem_append_right _ hb)
      rw [hEb] at this
      exact List.not_mem_nil this
    obtain ⟨l, k, r, a₂, b₂, hOK, hsame₂⟩ := D₂.exists_tslab_of_vertices_eq_singleton p hp
    have hins₂ : D₂.ins = hts (l ++ (k.dom ++ r)) a₂ := by rw [hsame₂.2.2.1, tslab_ins hOK]
    have houts₂ : D₂.outs = hts (l ++ (k.cod ++ r)) b₂ := by
      rw [hsame₂.2.2.2.1, tslab_outs hOK]
    have hcod₁ : D₁.cod = l ++ (k.dom ++ r) := by
      show D₁.outs.map Prod.snd = _
      rw [h', hins₂, hts_map_snd]
    have hcod₂ : D₂.cod = l ++ (k.cod ++ r) := by
      show D₂.outs.map Prod.snd = _
      rw [houts₂, hts_map_snd]
    have hb₁a₂ : ∀ i, i < (l ++ (k.dom ++ r)).length → b₁ i = a₂ i := by
      apply hts_eq_hts_iff.1
      rw [← hins₂, ← h', hb₁, hcod₁]
    have hT₁ : (strip x D₁.right D₁.cod (canon y₀) b₁ : Diagram S) =
        strip x D₂.left (l ++ (k.dom ++ r)) (canon y₀) a₂ := by
      rw [hcod₁, h]
      exact strip_congr fun i hi => ⟨rfl, hb₁a₂ i hi⟩
    have hxc : x < D₂.left := h ▸ hx₁
    have hlen : (l ++ (k.dom ++ r)).length = l.length + k.dom.length + r.length := by
      simp [Nat.add_assoc]
    have hST : StripOK x D₂.left (l ++ (k.dom ++ r)).length (canon y₀) a₂ :=
      ⟨hxc, canon_decr y₀ _, fun i j hij hj => hOK.2.2.1 i j hij (hlen ▸ hj)⟩
    have hS₀ : StripOK x₀ D₁.left D₁.dom.length (canon y₀) a :=
      ⟨hl ▸ hx, canon_decr y₀ _, decr_of_eq_hts D₁.ins_sorted ha₁⟩
    have hS₀r : (strip x₀ D₁.left D₁.dom (canon y₀) a : Diagram S).right = D₁.left :=
      strip_right hS₀.1
    have hS₀o : (strip x₀ D₁.left D₁.dom (canon y₀) a : Diagram S).outs = D₁.ins := by
      rw [strip_outs hS₀, ha₁]
    have e1 : ((strip x₀ E.left E.dom (canon y₀) a).comp E).IsoRel
        (((strip x₀ D₁.left D₁.dom (canon y₀) a).comp D₁).comp D₂) := by
      rw [comp_assoc _ _ _ hS₀r hS₀o h h', ← hl, hdom]
      exact (SamePicture.comp (SamePicture.refl _) hsame (hS₀r.trans hl)
        (hS₀o.trans hins.symm)).isoRel
    have e3 : (((strip x₀ D₁.left D₁.dom (canon y₀) a).comp D₁).comp D₂).IsoRel
        (D₁'.comp D₂) :=
      hiso₁.comp_left D₂ (by rw [comp_right _ _ hS₀r hS₀o]; exact h)
        (by rw [comp_outs _ _ hS₀r hS₀o]; exact h')
    have hTins : (strip x D₁.right D₁.cod (canon y₀) b₁ : Diagram S).ins =
        hts D₁.cod (canon y₀) := by rw [hT₁, strip_ins hST, hcod₁]
    have hTr : (strip x D₁.right D₁.cod (canon y₀) b₁ : Diagram S).right = D₂.left := by
      rw [hT₁]
      exact strip_right hxc
    have hTo : (strip x D₁.right D₁.cod (canon y₀) b₁ : Diagram S).outs = D₂.ins := by
      rw [hT₁, strip_outs hST, hins₂]
    have hch₂ := hch₁.comp hw₁ hTins D₂ hTr hTo
    have e4 : ((strip x D₁.right D₁.cod (canon y₀) b₁).comp D₂).IsoRel
        ((strip x D₂.left (l ++ (k.dom ++ r)) (canon y₀) a₂).comp
          (tslab D₂.left p.1 D₂.right l k r a₂ b₂ p.2)) := by
      rw [hT₁]
      exact (SamePicture.comp (SamePicture.refl _) hsame₂ (strip_right hxc)
        (by rw [strip_outs hST, hins₂])).isoRel
    have hTins' : ((strip x D₁.right D₁.cod (canon y₀) b₁).comp D₂).ins =
        hts D₁.cod (canon y₀) := by rw [comp_ins, hTins]
    cases k with
    | gen g =>
      have hc₀ : p.1 < (p.1 + D₂.right) / 2 := by linarith [hOK.2.1]
      have hc₁ : (p.1 + D₂.right) / 2 < D₂.right := by linarith [hOK.2.1]
      have e5 := strip_comp_tslab_isoRel_cslab (y₀ := y₀) (s := ⟨l, g, r⟩) hxc hOK hc₀ hc₁
      obtain ⟨D'', hD'', hiso''⟩ := hch₂.isoRel_tail hw₁ hTins' (e4.trans e5)
      have hfalse : E.boxes = [] → (∀ q, ¬ E.IsTurn q) → False := by
        intro hEb hEt
        obtain ⟨hb₂, ht₂⟩ := hD₂ hEb hEt
        cases g with
        | box f =>
          have : ((p.1, p.2), f) ∈ D₂.boxes := (hsame₂.2.2.2.2.1 _).2 (by
            rw [tslab_boxes hOK]
            exact List.mem_singleton_self _)
          rw [hb₂] at this
          exact List.not_mem_nil this
        | cup y =>
          exact ht₂ _ (hsame₂.symm.isTurn ((tslab_isTurn hOK _).2 ⟨rfl, y, Or.inl rfl⟩))
        | cap y =>
          exact ht₂ _ (hsame₂.symm.isTurn ((tslab_isTurn hOK _).2 ⟨rfl, y, Or.inr rfl⟩))
      refine ⟨w₁ ++ [⟨l, g, r⟩], (p.1 + D₂.right) / 2, b₂, D'', ?_, ?_, ?_, ?_,
        e1.trans (e3.trans hiso''), fun hEb hEt => (hfalse hEb hEt).elim⟩
      · rw [hdom, hcod, hcod₂]
        exact hw₁.append ⟨hcod₁, rfl⟩
      · rw [← hr]
        exact hc₁
      · rw [houts, hcod, hcod₂]
        exact houts₂
      · rw [← hr, hcod, hcod₂]
        refine hD''.append ?_
        rw [comp_left, cslab_left (hxc.trans hOK.1) hc₀]
        refine IsChainT.cons (hxc.trans hOK.1) hc₀ ?_
        have key : ∀ T : Diagram S, T.left = (p.1 + D₂.right) / 2 →
            IsChainT y₀ ((p.1 + D₂.right) / 2) [] T T := by
          intro T hT
          have := IsChainT.nil (y₀ := y₀) T
          rwa [hT] at this
        exact key _ (strip_left hc₁)
    | bend w =>
      have e5 := strip_comp_tslab_isoRel_strip (y₀ := y₀) hxc hOK
      obtain ⟨D'', hD'', hiso''⟩ := hch₂.isoRel_tail hw₁ hTins' (e4.trans e5)
      refine ⟨w₁, x, b₂, D'', ?_, ?_, ?_, ?_, e1.trans (e3.trans hiso''),
        fun hEb hEt => hnil₁ (hD₁ hEb hEt).1 (hD₁ hEb hEt).2⟩
      · rw [hdom, hcod, hcod₂]
        exact hcod₁ ▸ hw₁
      · rw [← hr]
        exact hxc.trans (hOK.1.trans hOK.2.1)
      · rw [houts, hcod, hcod₂]
        exact houts₂
      · rw [← hr, hcod, hcod₂]
        exact hD''

/-! ### Collars -/

/-- A vertical line strictly between the left side and all the interior vertices. -/
theorem exists_lt_vertices (D : Diagram S) :
    ∃ c, D.left < c ∧ c < D.right ∧ ∀ p ∈ D.vertices, c < p.1 := by
  have hfin : (insert D.right (Prod.fst '' D.vertices)).Finite :=
    (D.finite_vertices.image _).insert _
  obtain ⟨m, hm, hmin⟩ := hfin.exists_minimalFor id _ (Set.insert_nonempty _ _)
  have hle : ∀ x ∈ insert D.right (Prod.fst '' D.vertices), m ≤ x := by
    intro x hx
    by_contra h
    exact h (hmin hx (not_le.1 h).le)
  have hlm : D.left < m := by
    rcases hm with rfl | ⟨q, hq, rfl⟩
    · exact D.left_lt_right
    · exact hq.1
  have hmr := hle D.right (Set.mem_insert _ _)
  refine ⟨(D.left + m) / 2, by linarith, by linarith, fun p hp => ?_⟩
  have := hle p.1 (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  linarith

/-- A vertical line strictly between all the interior vertices and the right side. -/
theorem exists_gt_vertices (D : Diagram S) :
    ∃ c, D.left < c ∧ c < D.right ∧ ∀ p ∈ D.vertices, p.1 < c := by
  have hfin : (insert D.left (Prod.fst '' D.vertices)).Finite :=
    (D.finite_vertices.image _).insert _
  obtain ⟨m, hm, hmax⟩ := hfin.exists_maximalFor id _ (Set.insert_nonempty _ _)
  have hle : ∀ x ∈ insert D.left (Prod.fst '' D.vertices), x ≤ m := by
    intro x hx
    by_contra h
    exact h (hmax hx (not_le.1 h).le)
  have hmr : m < D.right := by
    rcases hm with rfl | ⟨q, hq, rfl⟩
    · exact D.left_lt_right
    · exact hq.2.1
  have hlm := hle D.left (Set.mem_insert _ _)
  refine ⟨(m + D.right) / 2, by linarith, by linarith, fun p hp => ?_⟩
  have := hle p.1 (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  linarith

/-- A diagram has the picture of a strip followed by a diagram with the same interior
vertices. -/
theorem exists_left_collar (D : Diagram S) {a : ℕ → ℝ} (ha : D.ins = hts D.dom a) :
    ∃ (c : ℝ) (m : ℕ → ℝ) (E : Diagram S), StripOK D.left c D.dom.length a m ∧
      E.left = c ∧ E.right = D.right ∧ E.ins = hts D.dom m ∧ E.outs = D.outs ∧
      E.vertices = D.vertices ∧ D.SamePicture ((strip D.left c D.dom a m).comp E) := by
  obtain ⟨c, hc₁, hc₂, hc⟩ := D.exists_lt_vertices
  obtain ⟨D₁, D₂, h, h', hl, hr₁, hr, hsame, hv₁, hv₂⟩ :=
    D.exists_cut c hc₁ hc₂ fun p hp => (hc p hp).ne'
  have hv₁' : D₁.vertices = ∅ := by
    rw [hv₁]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hp => (hc p hp).le
  have hv₂' : D₂.vertices = D.vertices := by
    rw [hv₂]
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, hc p h⟩⟩
  obtain ⟨a', b', hOK, hsame₁⟩ := D₁.exists_strip_of_vertices_eq_empty hv₁'
  rw [← comp_eq] at hsame
  have hins : D.ins = D₁.ins := by rw [hsame.2.2.1, comp_ins]
  have hdom : D.dom = D₁.dom := congrArg (List.map Prod.snd) hins
  have hins₁ : D₁.ins = hts D₁.dom a' := by rw [hsame₁.2.2.1, strip_ins hOK]
  have haa' : ∀ i, i < D₁.dom.length → a i = a' i := by
    apply hts_eq_hts_iff.1
    rw [← hins₁, ← hins, ← hdom]
    exact ha.symm
  have hstrip : (strip D₁.left D₁.right D₁.dom a' b' : Diagram S) = strip D.left c D.dom a b' := by
    rw [hl, hr₁, ← hdom]
    exact strip_congr fun i hi => ⟨(haa' i (hdom ▸ hi)).symm, rfl⟩
  refine ⟨c, b', D₂, ⟨hc₁, decr_of_eq_hts D.ins_sorted ha,
    fun i j hij hj => hOK.2.2 i j hij (hdom ▸ hj)⟩, h.symm.trans hr₁, hr, ?_, ?_, hv₂', ?_⟩
  · rw [← h', hsame₁.2.2.2.1, strip_outs hOK, hdom]
  · rw [hsame.2.2.2.1, comp_outs _ _ h h']
  · rw [← hstrip]
    exact hsame.trans (SamePicture.comp hsame₁ (SamePicture.refl D₂) h h')

/-- A diagram has the picture of a diagram with the same interior vertices followed by a
strip. -/
theorem exists_right_collar (D : Diagram S) {b : ℕ → ℝ} (hb : D.outs = hts D.cod b) :
    ∃ (c : ℝ) (m : ℕ → ℝ) (E : Diagram S), StripOK c D.right D.cod.length m b ∧
      E.left = D.left ∧ E.right = c ∧ E.ins = D.ins ∧ E.outs = hts D.cod m ∧
      E.vertices = D.vertices ∧ D.SamePicture (E.comp (strip c D.right D.cod m b)) := by
  obtain ⟨c, hc₁, hc₂, hc⟩ := D.exists_gt_vertices
  obtain ⟨D₁, D₂, h, h', hl, hr₁, hr, hsame, hv₁, hv₂⟩ :=
    D.exists_cut c hc₁ hc₂ fun p hp => (hc p hp).ne
  have hv₂' : D₂.vertices = ∅ := by
    rw [hv₂]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hp => (hc p hp).le
  have hv₁' : D₁.vertices = D.vertices := by
    rw [hv₁]
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, hc p h⟩⟩
  obtain ⟨a', b', hOK, hsame₂⟩ := D₂.exists_strip_of_vertices_eq_empty hv₂'
  rw [← comp_eq] at hsame
  have houts : D.outs = D₂.outs := by rw [hsame.2.2.2.1, comp_outs _ _ h h']
  have hcod : D.cod = D₂.cod := congrArg (List.map Prod.snd) houts
  have houts₂ : D₂.outs = hts D₂.dom b' := by rw [hsame₂.2.2.2.1, strip_outs hOK]
  have hdc : D₂.cod = D₂.dom := by
    show D₂.outs.map Prod.snd = _
    rw [houts₂, hts_map_snd]
  have hbb' : ∀ i, i < D₂.dom.length → b i = b' i := by
    apply hts_eq_hts_iff.1
    rw [← houts₂, ← houts, ← hdc, ← hcod]
    exact hb.symm
  have hl₂ : D₂.left = c := h.symm.trans hr₁
  have hstrip : (strip D₂.left D₂.right D₂.dom a' b' : Diagram S) = strip c D.right D.cod a' b := by
    rw [hl₂, hr, hcod, hdc]
    exact strip_congr fun i hi => ⟨rfl, (hbb' i hi).symm⟩
  refine ⟨c, a', D₁, ⟨hc₂, fun i j hij hj => hOK.2.1 i j hij (by rw [← hdc, ← hcod]; exact hj),
    decr_of_eq_hts D.outs_sorted hb⟩, hl, hr₁, ?_, ?_, hv₁', ?_⟩
  · rw [hsame.2.2.1, comp_ins]
  · rw [h', hsame₂.2.2.1, strip_ins hOK, hcod, hdc]
  · rw [← hstrip]
    exact hsame.trans (SamePicture.comp (SamePicture.refl D₁) hsame₂ h h')

/-! ### Diagrams without boxes and turning points -/

/-- A generic diagram without boxes and without turning points is isotopic, with its sides kept
fixed, to a strip. -/
theorem isoRel_strip_of_no_turn (E : Diagram S) (hg : E.IsGeneric) (hEb : E.boxes = [])
    (hEt : ∀ p, ¬ E.IsTurn p) {a b : ℕ → ℝ} (ha : E.ins = hts E.dom a)
    (hb : E.outs = hts E.dom b) : E.IsoRel (strip E.left E.right E.dom a b) := by
  obtain ⟨c, m, E', hS, hEl, hEr, hEi, hEo, hEv, hsame⟩ := E.exists_left_collar ha
  have hEdom : E'.dom = E.dom := by
    show E'.ins.map Prod.snd = _
    rw [hEi, hts_map_snd]
  have hEg : E'.IsGeneric := by
    intro p hp q hq
    rw [hEv] at hp hq
    exact hg p hp q hq
  have hr₀ : (strip E.left c E.dom a m : Diagram S).right = E'.left := by
    rw [strip_right hS.1, hEl]
  have ho₀ : (strip E.left c E.dom a m : Diagram S).outs = E'.ins := by
    rw [strip_outs hS, hEi]
  have hE'b : E'.boxes = [] := List.eq_nil_iff_forall_not_mem.2 fun bx hbx => by
    have : bx ∈ E.boxes := (hsame.2.2.2.2.1 bx).2 (by
      rw [comp_boxes _ _ hr₀ ho₀]
      exact List.mem_append_right _ hbx)
    rw [hEb] at this
    exact List.not_mem_nil this
  have hE't : ∀ p, ¬ E'.IsTurn p := fun p hp =>
    hEt p (hsame.symm.isTurn (hp.comp_right hr₀ ho₀))
  obtain ⟨c', hc₁, hc₂⟩ : ∃ c', E.left < c' ∧ c' < c :=
    ⟨(E.left + c) / 2, by linarith [hS.1], by linarith [hS.1]⟩
  obtain ⟨w, x, b₁, D', hw, hx, hb₁, hch, hiso, hnil⟩ :=
    exists_isChainT_of_isGeneric _ E' hEg rfl c' 0 (hEl ▸ hc₂) m (by rw [hEdom]; exact hEi)
  obtain rfl := hnil hE'b hE't
  have hcod : E'.cod = E.dom := (show E'.dom = E'.cod from hw) ▸ hEdom
  have hD' : D' = strip x E'.right E'.cod (canon 0) b₁ ∧ c' = x := by
    cases hch
    exact ⟨rfl, strip_left hx⟩
  obtain ⟨rfl, rfl⟩ := hD'
  have hbb : ∀ i, i < E.dom.length → b₁ i = b i := by
    apply hts_eq_hts_iff.1
    rw [← hb, ← hEo, hb₁, hcod]
  rw [hEl, hEdom, hEr, hcod, strip_congr (b' := b) fun i hi => ⟨rfl, hbb i hi⟩] at hiso
  have hdecr := decr_of_eq_hts E.ins_sorted ha
  have hdecr' := decr_of_eq_hts E.outs_sorted hb
  have h1 : StripOK E.left c' E.dom.length a (canon 0) := ⟨hc₁, hdecr, canon_decr 0 _⟩
  have h2 : StripOK c' c E.dom.length (canon 0) m := ⟨hc₂, canon_decr 0 _, hS.2.2⟩
  have h3 : StripOK c' E.right E.dom.length (canon 0) b :=
    ⟨hc₂.trans (hEl ▸ hEr ▸ E'.left_lt_right), canon_decr 0 _, hdecr'⟩
  have f1 : (strip E.left c' E.dom a (canon 0) : Diagram S).right =
      (strip c' c E.dom (canon 0) m : Diagram S).left := by
    rw [strip_right hc₁, strip_left hc₂]
  have f2 : (strip E.left c' E.dom a (canon 0) : Diagram S).outs =
      (strip c' c E.dom (canon 0) m : Diagram S).ins := by
    rw [strip_outs h1, strip_ins h2]
  have f3 : (strip c' c E.dom (canon 0) m : Diagram S).right = E'.left := by
    rw [strip_right hc₂, hEl]
  have f4 : (strip c' c E.dom (canon 0) m : Diagram S).outs = E'.ins := by
    rw [strip_outs h2, hEi]
  have e2 : ((strip E.left c E.dom a m).comp E').IsoRel
      (((strip E.left c' E.dom a (canon 0)).comp (strip c' c E.dom (canon 0) m)).comp E') :=
    (strip_comp_strip_isoRel h1 h2).symm.comp_left E' hr₀ ho₀
  have e4 : ((strip E.left c' E.dom a (canon 0)).comp
      ((strip c' c E.dom (canon 0) m).comp E')).IsoRel
      ((strip E.left c' E.dom a (canon 0)).comp (strip c' E.right E.dom (canon 0) b)) :=
    hiso.comp_right _ (by rw [strip_right hc₁, comp_left, strip_left hc₂])
      (by rw [strip_outs h1, comp_ins, strip_ins h2])
  rw [comp_assoc _ _ _ f1 f2 f3 f4] at e2
  exact hsame.isoRel.trans (e2.trans (e4.trans (strip_comp_strip_isoRel h1 h3)))

/-! ### The normal form -/

/-- An edge between two points at the same height is horizontal. -/
theorem mkEdge_snd_eq {α : Type u} (w : α × ℤ) {p q : ℝ × ℝ} (h : p.2 = q.2) :
    (mkEdge w p q).src.2 = (mkEdge w p q).tgt.2 := by
  rcases mkEdge_joins w p q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, h]
  · rw [h1, h2, h]

/-- Every diagram is planar isotopic to a diagram whose edges at the two sides are
horizontal. -/
theorem exists_isCollared (D : Diagram S) :
    ∃ D' : Diagram S, D.PlanarIsotopic D' ∧ D'.IsCollared ∧ D'.dom = D.dom ∧ D'.cod = D.cod := by
  obtain ⟨a, ha, -⟩ := exists_eq_hts D.ins D.ins_sorted
  obtain ⟨b, hb, -⟩ := exists_eq_hts D.outs D.outs_sorted
  change D.ins = hts D.dom a at ha
  change D.outs = hts D.cod b at hb
  obtain ⟨c₁, m, M₀, hS₁, hM₀l, hM₀r, hM₀i, hM₀o, -, hsame₁⟩ := D.exists_left_collar ha
  have hcod₀ : M₀.cod = D.cod := congrArg (List.map Prod.snd) hM₀o
  have hb₀ : M₀.outs = hts M₀.cod b := by
    rw [hcod₀, hM₀o]
    exact hb
  obtain ⟨c₂, n, M, hS₂, hMl, hMr, hMi, hMo, -, hsame₂⟩ := M₀.exists_right_collar hb₀
  rw [hM₀r, hcod₀] at hS₂ hsame₂
  rw [hcod₀] at hMo
  have hSL : ∀ t, StripOK D.left c₁ D.dom.length (mix t a m) m := fun t =>
    ⟨hS₁.1, mix_decr hS₁.2.1 hS₁.2.2 t, hS₁.2.2⟩
  have hSR : ∀ t, StripOK c₂ D.right D.cod.length n (mix t b n) := fun t =>
    ⟨hS₂.1, hS₂.2.1, mix_decr hS₂.2.2 hS₂.2.1 t⟩
  have hR1 : ∀ t, M.right = (strip c₂ D.right D.cod n (mix t b n) : Diagram S).left := fun t => by
    rw [strip_left hS₂.1, hMr]
  have hR2 : ∀ t, M.outs = (strip c₂ D.right D.cod n (mix t b n) : Diagram S).ins := fun t => by
    rw [strip_ins (hSR t), hMo]
  have hL1 : ∀ t, (strip D.left c₁ D.dom (mix t a m) m : Diagram S).right =
      (M.comp (strip c₂ D.right D.cod n (mix t b n))).left := fun t => by
    rw [strip_right hS₁.1, comp_left, hMl, hM₀l]
  have hL2 : ∀ t, (strip D.left c₁ D.dom (mix t a m) m : Diagram S).outs =
      (M.comp (strip c₂ D.right D.cod n (mix t b n))).ins := fun t => by
    rw [strip_outs (hSL t), comp_ins, hMi, hM₀i]
  have hF : IsContFamily fun t : ℝ => (strip D.left c₁ D.dom (mix t a m) m).comp
      (M.comp (strip c₂ D.right D.cod n (mix t b n))) :=
    IsContFamily.comp'
      (isContFamily_strip D.dom continuous_const continuous_const (fun i => continuous_mix a m i)
        (fun _ => continuous_const) hSL)
      ((IsContFamily.const M).comp'
        (isContFamily_strip D.cod continuous_const continuous_const (fun _ => continuous_const)
          (fun i => continuous_mix b n i) hSR) hR1 hR2) hL1 hL2
  have hmoves := hF.moves id continuous_id
  simp only [id, mix_zero, mix_one] at hmoves
  have h0 : D.SamePicture
      ((strip D.left c₁ D.dom a m).comp (M.comp (strip c₂ D.right D.cod n b))) :=
    hsame₁.trans (SamePicture.comp (SamePicture.refl _) hsame₂
      (by rw [strip_right hS₁.1, hM₀l]) (by rw [strip_outs hS₁, hM₀i]))
  have hL1' := hL1 1
  have hL2' := hL2 1
  have hR1' := hR1 1
  have hR2' := hR2 1
  have hSL' := hSL 1
  have hSR' := hSR 1
  simp only [mix_one] at hL1' hL2' hR1' hR2' hSL' hSR'
  refine ⟨(strip D.left c₁ D.dom m m).comp (M.comp (strip c₂ D.right D.cod n n)),
    h0.planarIsotopic.trans hmoves.planarIsotopic, ?_, ?_, ?_⟩
  · intro e he hside
    rw [comp_left, strip_left hS₁.1, comp_right _ _ hL1' hL2', comp_right _ _ hR1' hR2',
      strip_right hS₂.1] at hside
    rw [comp_edges _ _ hL1' hL2', comp_edges _ _ hR1' hR2', List.mem_append,
      List.mem_append] at he
    rcases he with he | he | he
    · rw [strip_edges hSL'] at he
      obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
      exact mkEdge_snd_eq _ rfl
    · have h1 := M.edge_mem e he e.src (Or.inl rfl)
      have h2 := M.edge_mem e he e.tgt (Or.inr rfl)
      rw [hMl, hM₀l, hMr] at h1 h2
      have := hS₁.1
      have := hS₂.1
      rcases hside with h | h | h | h <;> linarith
    · rw [strip_edges hSR'] at he
      obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
      exact mkEdge_snd_eq _ rfl
  · show ((strip D.left c₁ D.dom m m).comp (M.comp (strip c₂ D.right D.cod n n))).ins.map
      Prod.snd = _
    rw [comp_ins, strip_ins hSL', hts_map_snd]
  · show ((strip D.left c₁ D.dom m m).comp (M.comp (strip c₂ D.right D.cod n n))).outs.map
      Prod.snd = _
    rw [comp_outs _ _ hL1' hL2', comp_outs _ _ hR1' hR2', strip_outs hSR', hts_map_snd]

/-- Every diagram is planar isotopic to a generic diagram. -/
theorem exists_isGeneric (D : Diagram S) :
    ∃ D' : Diagram S, D.PlanarIsotopic D' ∧ D'.IsGeneric ∧ D'.dom = D.dom ∧ D'.cod = D.cod := by
  obtain ⟨D₁, h₁, hcol, hd, hc⟩ := D.exists_isCollared
  obtain ⟨D₂, hm, hg, -, -, -, hi, ho⟩ := D₁.exists_generic hcol
  exact ⟨D₂, h₁.trans hm.planarIsotopic, hg, (congrArg (List.map Prod.snd) hi).trans hd,
    (congrArg (List.map Prod.snd) ho).trans hc⟩

/-- A generic diagram is planar isotopic to the standard diagram of a word. -/
theorem exists_planarIsotopic_std_of_isGeneric (D : Diagram S) (hg : D.IsGeneric) :
    ∃ w : List (Slab S.wordSig), IsPath D.dom w D.cod ∧ D.PlanarIsotopic (std D.dom w) := by
  obtain ⟨a, ha, -⟩ := exists_eq_hts D.ins D.ins_sorted
  change D.ins = hts D.dom a at ha
  obtain ⟨c, m, E, hS, hEl, hEr, hEi, hEo, hEv, hsame⟩ := D.exists_left_collar ha
  have hEdom : E.dom = D.dom := by
    show E.ins.map Prod.snd = _
    rw [hEi, hts_map_snd]
  have hEcod : E.cod = D.cod := congrArg (List.map Prod.snd) hEo
  have hEg : E.IsGeneric := by
    intro p hp q hq
    rw [hEv] at hp hq
    exact hg p hp q hq
  have hSt : ∀ t, StripOK D.left c D.dom.length (mix t a (canon 0)) m := fun t =>
    ⟨hS.1, mix_decr hS.2.1 (canon_decr 0 _) t, hS.2.2⟩
  have hF : IsContFamily fun t : ℝ => (strip D.left c D.dom (mix t a (canon 0)) m).comp E :=
    IsContFamily.comp'
      (isContFamily_strip D.dom continuous_const continuous_const
        (fun i => continuous_mix a (canon 0) i) (fun _ => continuous_const) hSt)
      (IsContFamily.const E) (fun t => by rw [strip_right hS.1, hEl])
      (fun t => by rw [strip_outs (hSt t), hEi])
  have hmoves := hF.moves id continuous_id
  simp only [id, mix_zero, mix_one] at hmoves
  obtain ⟨w, x, b, D', hw, hx, hb, hch, hiso, -⟩ :=
    exists_isChainT_of_isGeneric _ E hEg rfl D.left 0 (hEl ▸ hS.1) m (by rw [hEdom]; exact hEi)
  have hstd := hch.moves_std hw hx (decr_of_eq_hts E.outs_sorted hb)
  rw [hEl, hEdom] at hiso
  rw [hEdom] at hstd
  rw [hEdom, hEcod] at hw
  exact ⟨w, hw, hsame.planarIsotopic.trans (hmoves.planarIsotopic.trans
    (hiso.planarIsotopic.trans hstd.planarIsotopic))⟩

/-- **Normal form.**  Every diagram is planar isotopic to the standard diagram of a word of
slabs from its domain to its codomain. -/
theorem exists_planarIsotopic_std (D : Diagram S) :
    ∃ w : List (Slab S.wordSig), IsPath D.dom w D.cod ∧ D.PlanarIsotopic (std D.dom w) := by
  obtain ⟨D', h, hg, hd, hc⟩ := D.exists_isGeneric
  obtain ⟨w, hw, h'⟩ := D'.exists_planarIsotopic_std_of_isGeneric hg
  rw [hd, hc] at hw
  rw [hd] at h'
  exact ⟨w, hw, h.trans h'⟩

end Diagram

end Autonomous
