/-
The sweep of one diagram drawn above another.
-/
import Canon.Lemmas.Autonomous.Sweep.Bridge
import Canon.Lemmas.Autonomous.Sweep.Comp
import Canon.Lemmas.Autonomous.Sweep.Static
import Canon.Autonomous.DiagramCategory

/-!
# The sweep of a tensor product of diagrams

When a diagram `D` is drawn above a diagram `E`, the events of the tensor product are the events
of `D` and of `E`, interleaved in the order in which the sweep line passes them.  An event of `D`
has the same edges above it as in `D`; an event of `E` has above it the edges of `E` that pass
above it and all the edges of `D` that the sweep line meets.  So the sweep of the tensor product
is a shuffle of the sweep of `D`, acting on the first strands, and of the sweep of `E`, acting on
the strands behind them, and a shuffle of two words is reached by interchanges from the first
word followed by the second.

## Main results

* `Autonomous.WordCat.steps_foldWord_shuffle`: a shuffle of two words given by positions and
  generators is reached by interchanges from their concatenation.
* `Autonomous.Diagram.IsTensor.steps_sweep`: the sweep of a tensor product of diagrams is
  reached by interchanges from the sweeps of the two diagrams, when the slabs of the upper
  diagram fit and its strands on the vertical lines through the events of the lower diagram are
  counted by the edges that these lines meet.
* `Autonomous.Diagram.length_foldState_before`, `Autonomous.Diagram.above_le_length_foldState`:
  these two conditions hold, by the count of the strands of a valid configuration on a generic
  tilted sweep line: a small positive tilt is generic and passes the vertices of the diagram in
  the same order as the vertical lines.
* `Autonomous.Diagram.IsTensor.eqv_sweep`: the sweep of a tensor product of diagrams has the
  class of the sweep of the upper diagram followed by the sweep of the lower diagram.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

namespace WordCat

variable {T : Sig.{u}}

open Classical in
/-- **A shuffle of two words of slabs.**  The points of the list `l` are of two kinds: those
with the property `P` carry the entries `s₁` of an upper word, which acts on the strands `X`,
and the others carry the entries `s₂` of a lower word, which acts on the strands `Y` behind
them.  When the position of every lower entry is shifted by the number `c` of upper strands
present at that moment, the word of the whole list, read on `X ++ Y`, is reached by interchanges
from the upper word followed by the lower word. -/
theorem steps_foldWord_shuffle {α : Type*} (P : α → Prop) (s₁ s₂ : α → Option (ℕ × Gen T))
    (c : α → ℕ) (l : List α) :
    ∀ X Y X' Y' : List T.Label,
      IsPath X (foldWord X ((l.filter fun a => P a).filterMap s₁)) X' →
      IsPath Y (foldWord Y ((l.filter fun a => ¬ P a).filterMap s₂)) Y' →
      (∀ pre a post, l = pre ++ a :: post → P a → ∀ x ∈ s₁ a,
        x.1 ≤ (foldState X ((pre.filter fun a => P a).filterMap s₁)).length) →
      (∀ pre a post, l = pre ++ a :: post → ¬ P a →
        c a = (foldState X ((pre.filter fun a => P a).filterMap s₁)).length) →
      Steps ((foldWord X ((l.filter fun a => P a).filterMap s₁)).map (Slab.addRight Y) ++
          (foldWord Y ((l.filter fun a => ¬ P a).filterMap s₂)).map (Slab.addLeft X'))
        (foldWord (X ++ Y) (l.filterMap fun a =>
          if P a then s₁ a else (s₂ a).map fun x => (c a + x.1, x.2))) := by
  induction l with
  | nil =>
    intro X Y X' Y' _ _ _ _
    exact Relation.ReflTransGen.refl
  | cons a l ih =>
    intro X Y X' Y' hX hY hfit hc
    by_cases hP : P a
    · have e1 : ∀ L : List α, (a :: L).filter (fun a => P a) = a :: L.filter (fun a => P a) :=
        fun L => List.filter_cons_of_pos (by simpa using hP)
      have e2 : (a :: l).filter (fun a => ¬ P a) = l.filter (fun a => ¬ P a) :=
        List.filter_cons_of_neg (by simpa using hP)
      rw [e1] at hX
      rw [e2] at hY
      rw [e1, e2]
      cases h1 : s₁ a with
      | none =>
        rw [List.filterMap_cons_none h1] at hX ⊢
        rw [List.filterMap_cons_none (by simp [hP, h1])]
        refine ih X Y X' Y' hX hY (fun pre b post hl hb x hx => ?_) (fun pre b post hl hb => ?_)
        · have := hfit (a :: pre) b post (by rw [hl]; rfl) hb x hx
          rwa [e1, List.filterMap_cons_none h1] at this
        · have := hc (a :: pre) b post (by rw [hl]; rfl) hb
          rwa [e1, List.filterMap_cons_none h1] at this
      | some x =>
        obtain ⟨k, g⟩ := x
        rw [List.filterMap_cons_some h1] at hX ⊢
        rw [List.filterMap_cons_some (b := (k, g)) (by simp [hP, h1])]
        obtain ⟨hXeq, hX₁⟩ := isPath_foldWord_cons.1 hX
        have hk : k ≤ X.length := hfit [] a l rfl hP (k, g) h1
        have hkd : k + g.dom.length ≤ X.length := by
          have := congrArg List.length hXeq
          simp only [List.length_append, List.length_take, List.length_drop] at this
          omega
        have t1 : (X ++ Y).take k = X.take k := List.take_append_of_le_length hk
        have t2 : (X ++ Y).drop (k + g.dom.length) = X.drop (k + g.dom.length) ++ Y :=
          List.drop_append_of_le_length hkd
        have t3 : X.take k ++ (g.cod ++ (X.drop (k + g.dom.length) ++ Y)) =
            (X.take k ++ (g.cod ++ X.drop (k + g.dom.length))) ++ Y := by
          simp only [List.append_assoc]
        have ih' := ih (X.take k ++ (g.cod ++ X.drop (k + g.dom.length))) Y X' Y' hX₁ hY
          (fun pre b post hl hb x hx => by
            have := hfit (a :: pre) b post (by rw [hl]; rfl) hb x hx
            rwa [e1, List.filterMap_cons_some h1] at this)
          (fun pre b post hl hb => by
            have := hc (a :: pre) b post (by rw [hl]; rfl) hb
            rwa [e1, List.filterMap_cons_some h1] at this)
        simp only [foldWord, List.map_cons, List.cons_append, t1, t2, t3]
        exact ih'.append_left [_]
    · have e1 : ∀ L : List α, (a :: L).filter (fun a => P a) = L.filter (fun a => P a) :=
        fun L => List.filter_cons_of_neg (by simpa using hP)
      have e2 : (a :: l).filter (fun a => ¬ P a) = a :: l.filter (fun a => ¬ P a) :=
        List.filter_cons_of_pos (by simpa using hP)
      rw [e1] at hX
      rw [e2] at hY
      rw [e1, e2]
      cases h2 : s₂ a with
      | none =>
        rw [List.filterMap_cons_none h2] at hY ⊢
        rw [List.filterMap_cons_none (by simp [hP, h2])]
        refine ih X Y X' Y' hX hY (fun pre b post hl hb x hx => ?_) (fun pre b post hl hb => ?_)
        · have := hfit (a :: pre) b post (by rw [hl]; rfl) hb x hx
          rwa [e1] at this
        · have := hc (a :: pre) b post (by rw [hl]; rfl) hb
          rwa [e1] at this
      | some x =>
        obtain ⟨k, g⟩ := x
        rw [List.filterMap_cons_some h2] at hY ⊢
        rw [List.filterMap_cons_some (b := (c a + k, g)) (by simp [hP, h2])]
        obtain ⟨hYeq, hY₁⟩ := isPath_foldWord_cons.1 hY
        have hca : c a = X.length := hc [] a l rfl hP
        have t1 : (X ++ Y).take (c a + k) = X ++ Y.take k := by
          rw [hca]; exact List.take_length_add_append k
        have t2 : (X ++ Y).drop (c a + k + g.dom.length) = Y.drop (k + g.dom.length) := by
          rw [hca, Nat.add_assoc]; exact List.drop_length_add_append (k + g.dom.length)
        have ih' := ih X (Y.take k ++ (g.cod ++ Y.drop (k + g.dom.length))) X' Y' hX hY₁
          (fun pre b post hl hb x hx => by
            have := hfit (a :: pre) b post (by rw [hl]; rfl) hb x hx
            rwa [e1] at this)
          (fun pre b post hl hb => by
            have := hc (a :: pre) b post (by rw [hl]; rfl) hb
            rwa [e1] at this)
        have hex := exchange_words hX
          (show IsPath (Y.take k ++ (g.dom ++ Y.drop (k + g.dom.length)))
            [(⟨Y.take k, g, Y.drop (k + g.dom.length)⟩ : Slab T)]
            (Y.take k ++ (g.cod ++ Y.drop (k + g.dom.length))) from ⟨rfl, rfl⟩)
        rw [← hYeq] at hex
        have hex' := hex.append_right
          ((foldWord (Y.take k ++ (g.cod ++ Y.drop (k + g.dom.length)))
            ((l.filter fun a => ¬ P a).filterMap s₂)).map (Slab.addLeft X'))
        have ih'' := ih'.append_left
          [Slab.addLeft X (⟨Y.take k, g, Y.drop (k + g.dom.length)⟩ : Slab T)]
        have hgoal := hex'.trans (by simpa only [List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using ih'')
        simp only [foldWord, List.map_cons, t1, t2]
        simpa only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
          List.nil_append, Slab.addLeft] using hgoal

end WordCat

section Local

variable {S : Signature.{u}}

/-- The generator at a point only depends on the boxes at the point and on the edges that end or
start at the point: two configurations with the same boxes and edges there have the same
generator there. -/
private theorem genAt_eq_of_local {ν : Edge S.Obj → ℤ} {es es' : List (Edge S.Obj)}
    {bs bs' : List ((ℝ × ℝ) × S.Mor)} {p : ℝ × ℝ}
    (hb : ∀ b : (ℝ × ℝ) × S.Mor, b.1 = p → (b ∈ bs ↔ b ∈ bs'))
    (he : ∀ e : Edge S.Obj, e.tgt = p ∨ e.src = p → (e ∈ es ↔ e ∈ es'))
    (hnd : (bs.map Prod.fst).Nodup) (hnd' : (bs'.map Prod.fst).Nodup)
    (ht : p ∉ bs.map Prod.fst → ∀ e ∈ es, ∀ e' ∈ es, e.tgt = p → e'.tgt = p → e = e')
    (hs : p ∉ bs.map Prod.fst → ∀ e ∈ es, ∀ e' ∈ es, e.src = p → e'.src = p → e = e') :
    genAt ν es bs p = genAt ν es' bs' p := by
  by_cases hbox : ∃ b ∈ bs, b.1 = p
  · obtain ⟨b, hb1, hb2⟩ := hbox
    rw [genAt_of_box hb1 hb2 hnd, genAt_of_box ((hb b hb2).1 hb1) hb2 hnd']
  · have hp : p ∉ bs.map Prod.fst := fun h => by
      obtain ⟨b, hb1, hb2⟩ := List.mem_map.1 h
      exact hbox ⟨b, hb1, hb2⟩
    have hp' : p ∉ bs'.map Prod.fst := fun h => by
      obtain ⟨b, hb1, hb2⟩ := List.mem_map.1 h
      exact hbox ⟨b, (hb b hb2).2 hb1, hb2⟩
    by_cases htgt : ∃ e ∈ es, e.tgt = p
    · obtain ⟨e, he1, he2⟩ := htgt
      by_cases hsrc : ∃ e' ∈ es, e'.src = p
      · obtain ⟨e', he1', he2'⟩ := hsrc
        rw [genAt_of_joint hp he1 he1' he2 he2' (fun f hf hf2 => ht hp f hf e he1 hf2 he2)
            (fun f hf hf2 => hs hp f hf e' he1' hf2 he2'),
          genAt_of_joint hp' ((he e (Or.inl he2)).1 he1) ((he e' (Or.inr he2')).1 he1') he2 he2'
            (fun f hf hf2 => ht hp f ((he f (Or.inl hf2)).2 hf) e he1 hf2 he2)
            (fun f hf hf2 => hs hp f ((he f (Or.inr hf2)).2 hf) e' he1' hf2 he2')]
      · rw [genAt_eq_none_of_forall_src_ne hp fun e' he' h => hsrc ⟨e', he', h⟩,
          genAt_eq_none_of_forall_src_ne hp' fun e' he' h =>
            hsrc ⟨e', (he e' (Or.inr h)).2 he', h⟩]
    · rw [genAt_eq_none_of_forall_tgt_ne hp fun e he' h => htgt ⟨e, he', h⟩,
        genAt_eq_none_of_forall_tgt_ne hp' fun e he' h => htgt ⟨e, (he e (Or.inl h)).2 he', h⟩]

/-- A point that is passed between two points lying below it lies on the left of the segment
from the first to the second, or on it. -/
private theorem cross_nonneg_of_before_of_lt {a b p : ℝ × ℝ} (ha : Before 0 a p) (hb : Before 0 p b)
    (ha2 : a.2 < p.2) (hb2 : b.2 < p.2) : 0 ≤ cross (b - a) (p - a) := by
  have h1 : a.1 ≤ p.1 := by
    rcases before_zero.1 ha with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  have h2 : p.1 ≤ b.1 := by
    rcases before_zero.1 hb with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha2.le),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb2.le)]

/-- A point that is passed between two points lying above it lies on the right of the segment
from the first to the second. -/
private theorem cross_neg_of_before_of_lt {a b p : ℝ × ℝ} (ha : Before 0 a p) (hb : Before 0 p b)
    (ha2 : p.2 < a.2) (hb2 : p.2 < b.2) : cross (b - a) (p - a) < 0 := by
  have h1 : a.1 < p.1 := by
    rcases before_zero.1 ha with h | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 ha2.le)
  have h2 : p.1 ≤ b.1 := by
    rcases before_zero.1 hb with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha2.le),
    mul_pos (sub_pos.2 h1) (sub_pos.2 hb2)]

/-- An edge whose end points lie below a point does not pass above it. -/
private theorem not_passesAbove_of_lt {α : Type u} {e : Edge α} {p : ℝ × ℝ} (h1 : e.src.2 < p.2)
    (h2 : e.tgt.2 < p.2) : ¬ e.PassesAbove 0 p := by
  rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
  · exact absurd hc (not_lt.2 (cross_nonneg_of_before_of_lt ha hb h1 h2))
  · exact absurd hc (not_lt.2 (cross_nonneg_of_before_of_lt ha hb h2 h1))

/-- An edge whose end points lie above a point passes above it as soon as the sweep line
through the point meets the edge. -/
private theorem passesAbove_iff_spans_of_lt {α : Type u} {e : Edge α} {p : ℝ × ℝ}
    (h1 : p.2 < e.src.2) (h2 : p.2 < e.tgt.2) : e.PassesAbove 0 p ↔ e.Spans 0 p := by
  constructor
  · rintro (⟨ha, hb, -⟩ | ⟨ha, hb, -⟩)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Or.inl ⟨ha, hb, cross_neg_of_before_of_lt ha hb h1 h2⟩
    · exact Or.inr ⟨ha, hb, cross_neg_of_before_of_lt ha hb h2 h1⟩

end Local

namespace Diagram

variable {S : Signature.{u}}

/-- A point that carries a generator of a diagram lies strictly between the lower and the upper
side of its rectangle. -/
private theorem bottom_lt_of_genAt_isSome (D : Diagram S) {p : ℝ × ℝ} (h : (D.genAt p).isSome) :
    D.bottom < p.2 ∧ p.2 < D.top := by
  rcases List.mem_append.1 (mem_of_genAt_isSome h) with h | h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨(D.box_mem b hb).2.2.1, (D.box_mem b hb).2.2.2⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact ⟨(D.edge_mem e he e.tgt (Or.inr rfl)).2.2.1, (D.edge_mem e he e.tgt (Or.inr rfl)).2.2.2⟩

/-- The generator of a diagram at a point only depends on the boxes and edges at the point. -/
private theorem genAt_eq_of_local (D F : Diagram S) {p : ℝ × ℝ}
    (hb : ∀ b : (ℝ × ℝ) × S.Mor, b.1 = p → (b ∈ D.boxes ↔ b ∈ F.boxes))
    (he : ∀ e : Edge S.Obj, e.EndsAt p → (e ∈ D.edges ↔ e ∈ F.edges)) :
    D.genAt p = F.genAt p :=
  Autonomous.genAt_eq_of_local hb (fun e h => he e h.symm) D.boxes_nodup F.boxes_nodup
    (fun hp e he e' he' h h' => D.tgt_inj e he e' he' (h.trans h'.symm) (by rwa [h]))
    (fun hp e he e' he' h h' => D.src_inj e he e' he' (h.trans h'.symm) (by rwa [h]))

namespace IsTensor

variable {F D E : Diagram S}

/-- At a point that is not below the upper side of the lower diagram, the generator of a tensor
product of diagrams is that of the upper diagram, and the lower diagram has none. -/
theorem genAt_of_top_le (h : F.IsTensor D E) {p : ℝ × ℝ} (hp : E.top ≤ p.2) :
    F.genAt p = D.genAt p ∧ E.genAt p = none := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9⟩ := h
  refine ⟨(genAt_eq_of_local D F (fun b hb => ?_) fun e he => ?_).symm, ?_⟩
  · refine ⟨fun hD => (h8 b).2 (Or.inl hD), fun hF => ((h8 b).1 hF).resolve_right fun hE => ?_⟩
    have := (E.box_mem b hE).2.2.2
    rw [hb] at this
    exact absurd this (not_lt.2 hp)
  · refine ⟨fun hD => (h9 e).2 (Or.inl hD), fun hF => ((h9 e).1 hF).resolve_right fun hE => ?_⟩
    exact absurd (E.edge_mem e hE p he).2.2.2 (not_lt.2 hp)
  · refine genAt_eq_none_of_forall_tgt_ne (fun hbox => ?_) fun e he h' => ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hbox
      exact absurd (E.box_mem b hb).2.2.2 (not_lt.2 hp)
    · exact absurd (E.edge_mem e he p (Or.inr h')).2.2.2 (not_lt.2 hp)

/-- At a point that is not above the lower side of the upper diagram, the generator of a tensor
product of diagrams is that of the lower diagram, and the upper diagram has none. -/
theorem genAt_of_le_bottom (h : F.IsTensor D E) {p : ℝ × ℝ} (hp : p.2 ≤ D.bottom) :
    F.genAt p = E.genAt p ∧ D.genAt p = none := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9⟩ := h
  refine ⟨(genAt_eq_of_local E F (fun b hb => ?_) fun e he => ?_).symm, ?_⟩
  · refine ⟨fun hE => (h8 b).2 (Or.inr hE), fun hF => ((h8 b).1 hF).resolve_left fun hD => ?_⟩
    have := (D.box_mem b hD).2.2.1
    rw [hb] at this
    exact absurd this (not_lt.2 hp)
  · refine ⟨fun hE => (h9 e).2 (Or.inr hE), fun hF => ((h9 e).1 hF).resolve_left fun hD => ?_⟩
    exact absurd (D.edge_mem e hD p he).2.2.1 (not_lt.2 hp)
  · refine genAt_eq_none_of_forall_tgt_ne (fun hbox => ?_) fun e he h' => ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hbox
      exact absurd (D.box_mem b hb).2.2.1 (not_lt.2 hp)
    · exact absurd (D.edge_mem e he p (Or.inr h')).2.2.1 (not_lt.2 hp)

/-- The edges of a tensor product of diagrams are those of the upper diagram and those of the
lower diagram, in some order. -/
theorem edges_perm (h : F.IsTensor D E) : F.edges.Perm (D.edges ++ E.edges) := by
  have h3 := h.2.2.1
  have h9 := h.2.2.2.2.2.2.2.2
  have hnd : (D.edges ++ E.edges).Nodup := by
    refine List.nodup_append.2 ⟨D.edges_nodup, E.edges_nodup, fun e he e' he' hee' => ?_⟩
    subst hee'
    have k1 := (D.edge_mem e he e.src (Or.inl rfl)).2.2.1
    have k2 := (E.edge_mem e he' e.src (Or.inl rfl)).2.2.2
    linarith
  exact (List.perm_ext_iff_of_nodup F.edges_nodup hnd).2 fun e => by rw [h9, List.mem_append]

/-- Above a point that is not below the upper side of the lower diagram, a tensor product of
diagrams has the edges of the upper diagram that pass above it. -/
theorem above_of_top_le (h : F.IsTensor D E) {p : ℝ × ℝ} (hp : E.top ≤ p.2) :
    F.above p = D.above p := by
  classical
  have hE : E.edges.countP (fun e => decide (e.PassesAbove 0 p)) = 0 := by
    refine List.countP_eq_zero.2 fun e he => ?_
    have k1 := (E.edge_mem e he e.src (Or.inl rfl)).2.2.2
    have k2 := (E.edge_mem e he e.tgt (Or.inr rfl)).2.2.2
    simpa using not_passesAbove_of_lt (lt_of_lt_of_le k1 hp) (lt_of_lt_of_le k2 hp)
  show Autonomous.above 0 F.edges p = Autonomous.above 0 D.edges p
  unfold Autonomous.above
  rw [h.edges_perm.countP_eq, List.countP_append, hE, Nat.add_zero]

open Classical in
/-- Above a point that is not above the lower side of the upper diagram, a tensor product of
diagrams has the edges of the upper diagram that the sweep line through the point meets, and
the edges of the lower diagram that pass above the point. -/
theorem above_of_le_bottom (h : F.IsTensor D E) {p : ℝ × ℝ} (hp : p.2 ≤ D.bottom) :
    F.above p = (D.edges.countP fun e => e.Spans 0 p) + E.above p := by
  have hD : D.edges.countP (fun e => decide (e.PassesAbove 0 p)) =
      D.edges.countP fun e => decide (e.Spans 0 p) := by
    refine List.countP_congr fun e he => ?_
    have k1 := (D.edge_mem e he e.src (Or.inl rfl)).2.2.1
    have k2 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.2.1
    simpa using passesAbove_iff_spans_of_lt (lt_of_le_of_lt hp k1) (lt_of_le_of_lt hp k2)
  show Autonomous.above 0 F.edges p = _ + Autonomous.above 0 E.edges p
  unfold Autonomous.above
  rw [h.edges_perm.countP_eq, List.countP_append, ← hD]

open Classical in
/-- **The sweep of one diagram drawn above another.**  The events of a tensor product `F` of
the diagrams `D` (above) and `E` (below) are the events of `D` and of `E`, interleaved.  When
every slab of `D` fits the strands present at its event, and the strands of `D` present at an
event of `E` are as many as the edges of `D` that the sweep line through the event meets, the
sweep of `F` is reached by interchanges from the sweep of `D`, with the inputs of `E` behind
it, followed by the sweep of `E`, with the outputs of `D` in front of it. -/
theorem steps_sweep (h : F.IsTensor D E)
    (hD : IsPath D.dom D.sweep D.cod) (hE : IsPath E.dom E.sweep E.cod)
    (hfit : ∀ q ∈ D.events, D.above q ≤ (foldState D.dom (skelOf 0 Edge.num D.edges D.boxes
      (D.events.filter fun q' => Before 0 q' q))).length)
    (hcut : ∀ p ∈ E.events,
      (foldState D.dom (skelOf 0 Edge.num D.edges D.boxes
        (D.events.filter fun q => Before 0 q p))).length = D.edges.countP fun e => e.Spans 0 p) :
    Steps (D.sweep.map (Slab.addRight E.dom) ++ E.sweep.map (Slab.addLeft D.cod)) F.sweep := by
  have h3 : E.top ≤ D.bottom := h.2.2.1
  obtain ⟨P, hP⟩ : ∃ P : ℝ × ℝ → Prop, ∀ p, P p ↔ E.top ≤ p.2 := ⟨_, fun _ => Iff.rfl⟩
  have evD : ∀ p, p ∈ D.events ↔ (D.genAt p).isSome := fun p => Autonomous.mem_events
  have evE : ∀ p, p ∈ E.events ↔ (E.genAt p).isSome := fun p => Autonomous.mem_events
  have evF : ∀ p, p ∈ F.events ↔ (F.genAt p).isSome := fun p => Autonomous.mem_events
  have memD : ∀ p, p ∈ D.events ↔ p ∈ F.events ∧ P p := by
    intro p
    rw [evD, evF, hP]
    constructor
    · intro hp
      have hp2 : E.top ≤ p.2 := h3.trans (D.bottom_lt_of_genAt_isSome hp).1.le
      exact ⟨by rwa [(h.genAt_of_top_le hp2).1], hp2⟩
    · rintro ⟨hF, hp2⟩
      rwa [(h.genAt_of_top_le hp2).1] at hF
  have memE : ∀ p, p ∈ E.events ↔ p ∈ F.events ∧ ¬ P p := by
    intro p
    rw [evE, evF, hP, not_le]
    constructor
    · intro hp
      have hp2 : p.2 < E.top := (E.bottom_lt_of_genAt_isSome hp).2
      exact ⟨by rwa [(h.genAt_of_le_bottom (hp2.le.trans h3)).1], hp2⟩
    · rintro ⟨hF, hp2⟩
      rwa [(h.genAt_of_le_bottom (hp2.le.trans h3)).1] at hF
  have pwD : D.events.Pairwise (Before 0) := pairwise_events
  have pwE : E.events.Pairwise (Before 0) := pairwise_events
  have pwF : F.events.Pairwise (Before 0) := pairwise_events
  have hLD : F.events.filter (fun p => P p) = D.events :=
    eq_of_pairwise_before (pwF.filter _) pwD fun p => by
      rw [List.mem_filter, memD, decide_eq_true_eq]
  have hLE : F.events.filter (fun p => ¬ P p) = E.events :=
    eq_of_pairwise_before (pwF.filter _) pwE fun p => by
      rw [List.mem_filter, memE, decide_eq_true_eq]
  -- the events of `D` passed before a point of the list of events of `F`
  have hpre : ∀ pre a post, F.events = pre ++ a :: post →
      pre.filter (fun p => P p) = D.events.filter fun q => Before 0 q a := by
    intro pre a post hl
    have pw := pwF
    rw [hl] at pw
    obtain ⟨pw1, pw2, pw3⟩ := List.pairwise_append.1 pw
    refine eq_of_pairwise_before (pw1.filter _) (pwD.filter _) fun q => ?_
    rw [List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq, memD, hl]
    constructor
    · rintro ⟨hq, hPq⟩
      exact ⟨⟨List.mem_append_left _ hq, hPq⟩, pw3 q hq a List.mem_cons_self⟩
    · rintro ⟨⟨hq, hPq⟩, hqa⟩
      refine ⟨?_, hPq⟩
      rcases List.mem_append.1 hq with hq | hq
      · exact hq
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hqa (Before.irrefl 0 q)
        · exact absurd hqa (List.rel_of_pairwise_cons pw2 hq).asymm
  have hdom : F.dom = D.dom ++ E.dom := by
    show F.ins.map Prod.snd = D.ins.map Prod.snd ++ E.ins.map Prod.snd
    rw [h.2.2.2.2.2.1, List.map_append]
  have hskel : skel 0 Edge.num F.edges F.boxes = F.events.filterMap fun p =>
      if P p then (D.genAt p).map fun g => (D.above p, g)
      else ((E.genAt p).map fun g => (E.above p, g)).map fun x =>
        ((D.edges.countP fun e => e.Spans 0 p) + x.1, x.2) := by
    refine List.filterMap_congr fun p _ => ?_
    by_cases hp : P p
    · rw [if_pos hp]
      have hp2 := (hP p).1 hp
      show (F.genAt p).map (fun g => (F.above p, g)) = _
      rw [(h.genAt_of_top_le hp2).1, h.above_of_top_le hp2]
    · rw [if_neg hp]
      have hp2 : p.2 ≤ D.bottom := (not_le.1 fun hh => hp ((hP p).2 hh)).le.trans h3
      show (F.genAt p).map (fun g => (F.above p, g)) = _
      rw [(h.genAt_of_le_bottom hp2).1, h.above_of_le_bottom hp2, Option.map_map]
      rfl
  have key := steps_foldWord_shuffle P (fun p => (D.genAt p).map fun g => (D.above p, g))
    (fun p => (E.genAt p).map fun g => (E.above p, g))
    (fun p => D.edges.countP fun e => e.Spans 0 p) F.events D.dom E.dom D.cod E.cod
    (by rw [hLD]; exact hD) (by rw [hLE]; exact hE)
    (fun pre a post hl ha x hx => by
      have haD : a ∈ D.events := by
        rw [evD]
        cases hg : D.genAt a with
        | none => rw [hg] at hx; exact absurd hx (by simp)
        | some g => rfl
      have hx1 : x.1 = D.above a := by
        cases hg : D.genAt a with
        | none => rw [hg] at hx; exact absurd hx (by simp)
        | some g =>
          rw [hg] at hx
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
          rw [← hx]
      rw [hx1, hpre pre a post hl]
      exact hfit a haD)
    (fun pre a post hl ha => by
      have haE : a ∈ E.events := (memE a).2 ⟨by rw [hl]; simp, ha⟩
      rw [hpre pre a post hl]
      exact (hcut a haE).symm)
  rw [hLD, hLE] at key
  show Steps _ (foldWord F.dom (skel 0 Edge.num F.edges F.boxes))
  rw [hdom, hskel]
  exact key

end IsTensor

end Diagram

namespace Diagram

variable {S : Signature.{u}}

/-- The end points of the edges and the boxes of a diagram, as a list. -/
private def vertexList (D : Diagram S) : List (ℝ × ℝ) :=
  D.edges.map Edge.src ++ D.edges.map Edge.tgt ++ D.boxes.map Prod.fst

/-- A vertex of the configuration of a diagram belongs to the list of its vertices. -/
private theorem mem_vertexList_of_isVertex (D : Diagram S) {q : ℝ × ℝ} (h : D.cfg.IsVertex q) :
    q ∈ D.vertexList := by
  rcases h with ⟨e, he, rfl | rfl⟩ | hp
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  · exact List.mem_append_right _ hp

/-- An event of a diagram is one of its vertices. -/
private theorem mem_vertexList_of_mem_events (D : Diagram S) {q : ℝ × ℝ} (h : q ∈ D.events) :
    q ∈ D.vertexList := by
  rcases List.mem_append.1 (mem_of_genAt_isSome (Autonomous.mem_events.1 h)) with h | h
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (List.mem_append_right _ h)

open Classical in
/-- **The strands of a diagram on a vertical line.**  At a point strictly between the left and
the right side of a diagram that is not a vertex, the list of strands reached after the events
passed before the point has as many members as there are edges met by the vertical line through
the point.  This is the count for a valid configuration and a generic tilted sweep line: for a
small positive tilt the sweep lines pass the vertices of the diagram and the point in the same
order as the vertical lines. -/
theorem length_foldState_before (D : Diagram S) {p : ℝ × ℝ} (h₁ : D.left < p.1)
    (h₂ : p.1 < D.right) (h₃ : ¬ D.cfg.IsVertex p) :
    (foldState D.dom (skelOf 0 Edge.num D.edges D.boxes
      (D.events.filter fun q => Before 0 q p))).length =
      D.edges.countP fun e => e.Spans 0 p := by
  have hfin : {q | q ∈ p :: D.vertexList}.Finite := List.finite_toSet _
  have hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ {q | q ∈ p :: D.vertexList},
      ∀ w ∈ {q | q ∈ p :: D.vertexList}, (Before δ u w ↔ Before 0 u w) :=
    (eventually_all_finite hfin).2 fun u _ => (eventually_all_finite hfin).2 fun w _ =>
      eventually_gt_before_iff 0 u w
  have hB : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ {q | q ∈ p :: D.vertexList},
      ∀ w ∈ {q | q ∈ p :: D.vertexList}, u ≠ w → lev δ u ≠ lev δ w :=
    (eventually_all_finite hfin).2 fun u _ => (eventually_all_finite hfin).2 fun w _ => by
      by_cases h : u = w
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (eventually_gt_lev_ne 0 h).mono fun _ h' _ => h'
  obtain ⟨δ, ⟨hv, hg, -, -⟩, hA, hB⟩ := (D.eventually_tilt.and (hA.and hB)).exists
  have hpm : p ∈ p :: D.vertexList := List.mem_cons_self
  have hvm : ∀ q, D.cfg.IsVertex q → q ∈ p :: D.vertexList := fun q hq =>
    List.mem_cons_of_mem _ (D.mem_vertexList_of_isVertex hq)
  have hem : ∀ q, q ∈ D.events → q ∈ p :: D.vertexList := fun q hq =>
    List.mem_cons_of_mem _ (D.mem_vertexList_of_mem_events hq)
  -- the inputs are passed before the point and the outputs after it
  have hin : ∀ x ∈ D.cfg.ins, lev δ x.1 < lev δ p := by
    intro x hx
    obtain ⟨e, he, hxe, -⟩ := hv.ins_edge x hx
    have hxW := hvm x.1 (Or.inl ⟨e, he, hxe⟩)
    have hx1 : x.1.1 = D.left := by
      simp only [Diagram.cfg, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      rfl
    have hb : Before 0 x.1 p := before_zero.2 (Or.inl (by rw [hx1]; exact h₁))
    have hne : x.1 ≠ p := fun h => by rw [← h, hx1] at h₁; exact lt_irrefl _ h₁
    rcases (hA x.1 hxW p hpm).2 hb with h | ⟨h, -⟩
    · exact h
    · exact absurd h (hB x.1 hxW p hpm hne)
  have hout : ∀ x ∈ D.cfg.outs, lev δ p < lev δ x.1 := by
    intro x hx
    obtain ⟨e, he, hxe, -⟩ := hv.outs_edge x hx
    have hxW := hvm x.1 (Or.inl ⟨e, he, hxe⟩)
    have hx1 : x.1.1 = D.right := by
      simp only [Diagram.cfg, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      rfl
    have hb : Before 0 p x.1 := before_zero.2 (Or.inl (by rw [hx1]; exact h₂))
    have hne : p ≠ x.1 := fun h => by rw [h, hx1] at h₂; exact lt_irrefl _ h₂
    rcases (hA p hpm x.1 hxW).2 hb with h | ⟨h, -⟩
    · exact h
    · exact absurd h (hB p hpm x.1 hxW hne)
  have hinner : ∀ q, D.cfg.IsInner q → lev δ q ≠ lev δ p := fun q hq =>
    hB q (hvm q hq.1) p hpm fun h => h₃ (h ▸ hq.1)
  have key : (foldState D.cfg.dom (skelOf δ Edge.num D.edges D.boxes
      ((Autonomous.events δ Edge.num D.edges D.boxes).filter fun q => Before δ q p))).length =
      D.edges.countP fun e => e.Spans δ p := hv.length_foldState hg p hin hout hinner
  -- back to vertical sweep lines
  have hdom : D.cfg.dom = D.dom := by
    simp [Cfg.dom, Diagram.cfg, Diagram.dom, List.map_map, Function.comp_def]
  have hev : Autonomous.events δ Edge.num D.edges D.boxes = D.events :=
    events_eq_of ((pairwise_events (δ := 0) (ν := Edge.num) (es := D.edges)
      (bs := D.boxes)).imp_of_mem fun {a b} ha hb hab => (hA a (hem a ha) b (hem b hb)).2 hab)
      fun q => Autonomous.mem_events
  have hfil : (D.events.filter fun q => Before δ q p) = D.events.filter fun q => Before 0 q p :=
    List.filter_congr fun q hq => decide_eq_decide.2 (hA q (hem q hq) p hpm)
  have hsk : ∀ l : List (ℝ × ℝ), (∀ q ∈ l, q ∈ D.events) →
      skelOf δ Edge.num D.edges D.boxes l = skelOf 0 Edge.num D.edges D.boxes l := by
    intro l hl
    refine List.filterMap_congr fun q hq => ?_
    have hqe := hem q (hl q hq)
    rw [above_congr_tilt (δ := 0) (δ' := δ) (es := D.edges) (p := q) fun w hw =>
      ⟨hA q hqe w (hvm w (Or.inl hw)), hA w (hvm w (Or.inl hw)) q hqe⟩]
  have hcount : (D.edges.countP fun e => e.Spans δ p) = D.edges.countP fun e => e.Spans 0 p := by
    refine List.countP_congr fun e he => ?_
    have hs := hvm e.src (Or.inl ⟨e, he, Or.inl rfl⟩)
    have ht := hvm e.tgt (Or.inl ⟨e, he, Or.inr rfl⟩)
    rw [decide_eq_true_eq, decide_eq_true_eq]
    unfold Edge.Spans
    rw [hA e.src hs p hpm, hA p hpm e.tgt ht, hA e.tgt ht p hpm, hA p hpm e.src hs]
  rw [hdom, hev, hfil, hsk _ fun q hq => (List.mem_filter.1 hq).1, hcount] at key
  exact key

/-- For finitely many points and a point `q`, the points that lie on the vertical line of `q`
below `q` lie below a point of that line just below `q`. -/
private theorem exists_pos_forall_lt_sub_of_lt (l : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    ∃ η > 0, ∀ w ∈ l, w.1 = q.1 → w.2 < q.2 → w.2 < q.2 - η := by
  induction l with
  | nil => exact ⟨1, one_pos, fun w hw => absurd hw List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨η, hη, h⟩ := ih
    by_cases ha : a.2 < q.2
    · refine ⟨min η ((q.2 - a.2) / 2), lt_min hη (by linarith), fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · have := min_le_right η ((q.2 - w.2) / 2)
        linarith
      · have := h w hw hw1 hw2
        have := min_le_left η ((q.2 - a.2) / 2)
        linarith
    · refine ⟨η, hη, fun w hw hw1 hw2 => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact absurd hw2 ha
      · exact h w hw hw1 hw2

open Classical in
/-- **The slab of an event fits.**  The edges of a diagram that pass above an event are at most
as many as the strands reached after the events passed before it: they all meet the vertical
line through a point just below the event, and no vertex is passed between that point and the
event. -/
theorem above_le_length_foldState (D : Diagram S) {q : ℝ × ℝ} (hq : q ∈ D.events) :
    D.above q ≤ (foldState D.dom (skelOf 0 Edge.num D.edges D.boxes
      (D.events.filter fun q' => Before 0 q' q))).length := by
  obtain ⟨η, hη, hW⟩ := exists_pos_forall_lt_sub_of_lt D.vertexList q
  obtain ⟨hl, hr⟩ := D.left_lt_and_lt_right_of_mem_events hq
  have hp3 : ¬ D.cfg.IsVertex (q.1, q.2 - η) := fun hv => by
    have := hW _ (D.mem_vertexList_of_isVertex hv) rfl (by simp only; linarith)
    exact lt_irrefl _ this
  have hiff : ∀ u ∈ D.vertexList, (Before 0 u (q.1, q.2 - η) ↔ Before 0 u q) := by
    intro u hu
    rw [before_zero, before_zero]
    refine or_congr Iff.rfl (and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 => hW u hu h1 h2⟩)
    simp only at h2
    linarith
  have hfil : (D.events.filter fun q' => Before 0 q' (q.1, q.2 - η)) =
      D.events.filter fun q' => Before 0 q' q :=
    List.filter_congr fun u hu => decide_eq_decide.2 (hiff u (D.mem_vertexList_of_mem_events hu))
  have hbelow : Before 0 (q.1, q.2 - η) q := before_zero.2 (Or.inr ⟨rfl, by simp only; linarith⟩)
  rw [← hfil, D.length_foldState_before (p := (q.1, q.2 - η)) hl hr hp3]
  show Autonomous.above 0 D.edges q ≤ _
  unfold Autonomous.above
  refine List.countP_mono_left fun e he hP => ?_
  have hs := List.mem_append_left (D.boxes.map Prod.fst)
    (List.mem_append_left (D.edges.map Edge.tgt) (List.mem_map_of_mem (f := Edge.src) he))
  have ht := List.mem_append_left (D.boxes.map Prod.fst)
    (List.mem_append_right (D.edges.map Edge.src) (List.mem_map_of_mem (f := Edge.tgt) he))
  rw [decide_eq_true_eq] at hP ⊢
  rcases hP with ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩
  · exact Or.inl ⟨(hiff e.src hs).2 ha, hbelow.trans hb⟩
  · exact Or.inr ⟨(hiff e.tgt ht).2 ha, hbelow.trans hb⟩

namespace IsTensor

variable {F D E : Diagram S}

/-- **The sweep of one diagram drawn above another.**  The sweep of a tensor product of two
diagrams has the same class in the word category as the sweep of the upper diagram, with the
inputs of the lower diagram behind it, followed by the sweep of the lower diagram, with the
outputs of the upper diagram in front of it. -/
theorem eqv_sweep (h : F.IsTensor D E) :
    Eqv (D.dom ++ E.dom) (D.cod ++ E.cod)
      (D.sweep.map (Slab.addRight E.dom) ++ E.sweep.map (Slab.addLeft D.cod)) F.sweep := by
  have hD := D.isPath_sweep
  have hE := E.isPath_sweep
  refine Eqv.of_steps (h.steps_sweep hD hE (fun q hq => D.above_le_length_foldState hq)
    fun p hp => ?_) ((hD.addRight E.dom).append (hE.addLeft D.cod))
  obtain ⟨hl, hr⟩ := E.left_lt_and_lt_right_of_mem_events hp
  have hp2 : p.2 < E.top := (E.bottom_lt_of_genAt_isSome (Autonomous.mem_events.1 hp)).2
  have h3 : E.top ≤ D.bottom := h.2.2.1
  refine D.length_foldState_before (h.1 ▸ hl) (h.2.1 ▸ hr) ?_
  rintro (⟨e, he, hep⟩ | hbox)
  · have := (D.edge_mem e he p hep).2.2.1
    linarith
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hbox
    have := (D.box_mem b hb).2.2.1
    linarith

end IsTensor

end Diagram

end Autonomous
