/-
The events of a diagram and the sweep of a composite diagram.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Autonomous.DiagramCategory

/-!
# The events of a diagram and the sweep of a composite

The events of a diagram are its boxes and its turning points: the generator at a box is its
morphism variable and the generator at a turning point is a cup or a cap.  So the sweep of a
diagram without boxes and turning points is the empty word and the sweep of a diagram with one
box or turning point is a single slab.

When a diagram consists of a diagram followed by another one, the sweep line first passes the
events of the first diagram and then those of the second, and no point of the common side is
an event.  Hence the sweep of the composite is the sweep of the first diagram followed by the
sweep of the second.
-/

namespace Autonomous

universe u

open WordCat

variable {S : Signature.{u}}

namespace Diagram

/-- The generator of a diagram at a box is the morphism variable of the box. -/
theorem genAt_box (D : Diagram S) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) :
    D.genAt b.1 = some (Gen.box b.2) :=
  genAt_of_box hb rfl D.boxes_nodup

/-- The generator of a diagram at a point that is not a box, where an edge ends and an edge
starts: nothing when the two edges have the same winding number; otherwise a cap when the first
number is even and a cup when it is odd, on the strand of the smaller number. -/
theorem genAt_of_mem_edges (D : Diagram S) {p : ℝ × ℝ} {e e' : Edge S.Obj}
    (hp : p ∉ D.boxes.map Prod.fst) (he : e ∈ D.edges) (he' : e' ∈ D.edges) (h : e.tgt = p)
    (h' : e'.src = p) :
    D.genAt p = if e.num = e'.num then none
      else if Even e.num then some (Gen.cap (e.obj, min e.num e'.num))
      else some (Gen.cup (e.obj, min e.num e'.num)) :=
  genAt_of_joint hp he he' h h'
    (fun f hf hfp => D.tgt_inj f hf e he (hfp.trans h.symm) (hfp ▸ hp))
    (fun f hf hfp => D.src_inj f hf e' he' (hfp.trans h'.symm) (hfp ▸ hp))

/-- The generator of a diagram at a turning point is a cup or a cap. -/
theorem genAt_turn (D : Diagram S) {p : ℝ × ℝ} (h : D.IsTurn p) :
    ∃ x, D.genAt p = some (Gen.cup x) ∨ D.genAt p = some (Gen.cap x) := by
  obtain ⟨hp, e, he, e', he', h1, h2, hne⟩ := h
  refine ⟨(e.obj, min e.num e'.num), ?_⟩
  rw [D.genAt_of_mem_edges hp he he' h1 h2, if_neg hne]
  by_cases hev : Even e.num
  · rw [if_pos hev]
    exact Or.inr rfl
  · rw [if_neg hev]
    exact Or.inl rfl

/-- The points of a diagram that carry a generator are its boxes and its turning points. -/
theorem genAt_isSome_iff (D : Diagram S) (p : ℝ × ℝ) :
    (D.genAt p).isSome ↔ p ∈ D.boxes.map Prod.fst ∨ D.IsTurn p := by
  constructor
  · intro h
    by_cases hp : p ∈ D.boxes.map Prod.fst
    · exact Or.inl hp
    · refine Or.inr ⟨hp, ?_⟩
      by_contra hno
      have hnone : D.genAt p = none := by
        by_cases ht : ∃ e ∈ D.edges, e.tgt = p
        · obtain ⟨e, he, h1⟩ := ht
          by_cases hs : ∃ e' ∈ D.edges, e'.src = p
          · obtain ⟨e', he', h2⟩ := hs
            rw [D.genAt_of_mem_edges hp he he' h1 h2, if_pos]
            by_contra hne
            exact hno ⟨e, he, e', he', h1, h2, hne⟩
          · exact genAt_eq_none_of_forall_src_ne hp fun e' he' h2 => hs ⟨e', he', h2⟩
        · exact genAt_eq_none_of_forall_tgt_ne hp fun e he h1 => ht ⟨e, he, h1⟩
      rw [hnone] at h
      simp at h
  · rintro (hp | ht)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      rw [D.genAt_box hb]
      rfl
    · obtain ⟨x, hx | hx⟩ := D.genAt_turn ht <;> rw [hx] <;> rfl

/-- The events of a diagram are its boxes and its turning points. -/
theorem mem_events (D : Diagram S) (p : ℝ × ℝ) :
    p ∈ D.events ↔ p ∈ D.boxes.map Prod.fst ∨ D.IsTurn p :=
  Autonomous.mem_events.trans (D.genAt_isSome_iff p)

/-- The sweep of a diagram without boxes and without turning points is the empty word. -/
theorem sweep_eq_nil (D : Diagram S) (hb : D.boxes = []) (ht : ∀ p, ¬ D.IsTurn p) :
    D.sweep = [] := by
  have h1 : Autonomous.events 0 Edge.num D.edges D.boxes = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun p hp => by
      rcases (D.mem_events p).1 hp with h | h
      · rw [hb] at h
        simp at h
      · exact ht p h
  unfold sweep sweepAt skel
  rw [h1]
  rfl

/-- The sweep of a diagram with exactly one box or turning point is the slab of its generator,
between the strands above the point and the strands below it. -/
theorem sweep_eq_singleton (D : Diagram S) {p : ℝ × ℝ}
    (h : ∀ q, q ∈ D.boxes.map Prod.fst ∨ D.IsTurn q ↔ q = p) :
    ∃ g, D.genAt p = some g ∧
      D.sweep = [⟨D.dom.take (D.above p), g, D.dom.drop (D.above p + g.dom.length)⟩] := by
  have hp : (D.genAt p).isSome := (D.genAt_isSome_iff p).2 ((h p).2 rfl)
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hp
  have h1 : Autonomous.events 0 Edge.num D.edges D.boxes = [p] :=
    events_eq_of (List.pairwise_singleton _ _) fun q => by
      rw [List.mem_singleton, ← h q]
      exact (D.genAt_isSome_iff q).symm
  have hg' : Autonomous.genAt Edge.num D.edges D.boxes p = some g := hg
  refine ⟨g, hg, ?_⟩
  unfold sweep sweepAt skel
  rw [h1]
  simp only [List.filterMap_cons, List.filterMap_nil, hg', Option.map_some]
  rfl

/-- A turning point of a diagram lies strictly between its left and right sides. -/
theorem IsTurn.left_lt_and_lt_right {D : Diagram S} {p : ℝ × ℝ} (h : D.IsTurn p) :
    D.left < p.1 ∧ p.1 < D.right := by
  obtain ⟨-, e, he, e', he', h1, h2, -⟩ := h
  have h3 := D.joint_mem e he e' he' (h1.trans h2.symm)
  rwa [h1] at h3

/-- An event of a diagram lies strictly between its left and right sides. -/
theorem left_lt_and_lt_right_of_mem_events (D : Diagram S) {p : ℝ × ℝ} (h : p ∈ D.events) :
    D.left < p.1 ∧ p.1 < D.right := by
  rcases (D.mem_events p).1 h with h | h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨(D.box_mem b hb).1, (D.box_mem b hb).2.1⟩
  · exact h.left_lt_and_lt_right

/-- An edge of a diagram does not pass above a point on the left of the left side. -/
theorem not_passesAbove_of_lt_left (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : p.1 < D.left) : ¬ e.PassesAbove 0 p := by
  have h1 := (D.edge_mem e he e.src (Or.inl rfl)).1
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).1
  rintro (⟨hb, -, -⟩ | ⟨hb, -, -⟩) <;> rcases before_zero.1 hb with hb | ⟨hb, -⟩ <;> linarith

/-- An edge of a diagram does not pass above a point on the right of the right side. -/
theorem not_passesAbove_of_right_lt (D : Diagram S) {e : Edge S.Obj} (he : e ∈ D.edges)
    {p : ℝ × ℝ} (hp : D.right < p.1) : ¬ e.PassesAbove 0 p := by
  have h1 := (D.edge_mem e he e.src (Or.inl rfl)).2.1
  have h2 := (D.edge_mem e he e.tgt (Or.inr rfl)).2.1
  rintro (⟨-, hb, -⟩ | ⟨-, hb, -⟩) <;> rcases before_zero.1 hb with hb | ⟨hb, -⟩ <;> linarith

/-- In a list of heights with labels that is strictly decreasing in the heights, a height
has only one label. -/
private theorem eq_of_mem_of_pairwise_lt {α : Type*} {l : List (ℝ × α)}
    (hl : l.Pairwise fun a b => b.1 < a.1) {y : ℝ} {x x' : α} (h : (y, x) ∈ l)
    (h' : (y, x') ∈ l) : x = x' := by
  by_contra hne
  have h1 : l.Pairwise fun a b => a.1 ≠ b.1 := hl.imp fun hab => ne_of_gt hab
  have : Std.Symm fun a b : ℝ × α => a.1 ≠ b.1 := ⟨fun a b hab => hab.symm⟩
  exact h1.forall h h' (fun heq => hne (Prod.ext_iff.1 heq).2) rfl

namespace IsComp

variable {F D E : Diagram S}

/-- The boxes of a composite diagram are the boxes of its two parts. -/
theorem mem_boxes_map_fst (h : F.IsComp D E) (p : ℝ × ℝ) :
    p ∈ F.boxes.map Prod.fst ↔ p ∈ D.boxes.map Prod.fst ∨ p ∈ E.boxes.map Prod.fst := by
  simp only [List.mem_map, h.2.2.2.2.2.2.1]
  constructor
  · rintro ⟨b, hb | hb, rfl⟩
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨b, Or.inl hb, rfl⟩
    · exact ⟨b, Or.inr hb, rfl⟩

/-- An edge of the first part and an edge of the second part of a composite diagram that have
a common end point have the same winding number: the point lies on the common side, where it
is an output of the first part and an input of the second. -/
theorem num_eq_of_endsAt (h : F.IsComp D E) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ E.edges) {p : ℝ × ℝ} (hp : e.EndsAt p) (hp' : e'.EndsAt p) : e.num = e'.num := by
  have h1 := (D.edge_mem e he p hp).2.1
  have h2 := (E.edge_mem e' he' p hp').1
  have h3 : p.1 = D.right := le_antisymm h1 (h.1 ▸ h2)
  have h4 := (D.edge_outs e he p hp h3).1
  have h5 := (E.edge_ins e' he' p hp' (h3.trans h.1)).1
  rw [← h.2.1] at h5
  exact congrArg Prod.snd (eq_of_mem_of_pairwise_lt D.outs_sorted h4 h5)

/-- The turning points of a composite diagram are the turning points of its two parts: no
point of the common side is a turning point. -/
theorem isTurn_iff (h : F.IsComp D E) (p : ℝ × ℝ) : F.IsTurn p ↔ D.IsTurn p ∨ E.IsTurn p := by
  have hedges := h.2.2.2.2.2.2.2
  constructor
  · rintro ⟨hp, e, he, e', he', h1, h2, hne⟩
    have hpD : p ∉ D.boxes.map Prod.fst := fun hb => hp ((h.mem_boxes_map_fst p).2 (Or.inl hb))
    have hpE : p ∉ E.boxes.map Prod.fst := fun hb => hp ((h.mem_boxes_map_fst p).2 (Or.inr hb))
    rcases (hedges e).1 he with he | he <;> rcases (hedges e').1 he' with he' | he'
    · exact Or.inl ⟨hpD, e, he, e', he', h1, h2, hne⟩
    · exact (hne (h.num_eq_of_endsAt he he' (Or.inr h1) (Or.inl h2))).elim
    · exact (hne (h.num_eq_of_endsAt he' he (Or.inl h2) (Or.inr h1)).symm).elim
    · exact Or.inr ⟨hpE, e, he, e', he', h1, h2, hne⟩
  · rintro (⟨hp, e, he, e', he', h1, h2, hne⟩ | ⟨hp, e, he, e', he', h1, h2, hne⟩)
    · refine ⟨fun hb => ?_, e, (hedges e).2 (Or.inl he), e', (hedges e').2 (Or.inl he'), h1, h2,
        hne⟩
      rcases (h.mem_boxes_map_fst p).1 hb with hb | hb
      · exact hp hb
      · obtain ⟨b, hbE, rfl⟩ := List.mem_map.1 hb
        have h3 := (E.box_mem b hbE).1
        have h4 := (D.edge_mem e he b.1 (Or.inr h1)).2.1
        rw [h.1] at h4
        exact absurd h3 (not_lt.2 h4)
    · refine ⟨fun hb => ?_, e, (hedges e).2 (Or.inr he), e', (hedges e').2 (Or.inr he'), h1, h2,
        hne⟩
      rcases (h.mem_boxes_map_fst p).1 hb with hb | hb
      · obtain ⟨b, hbD, rfl⟩ := List.mem_map.1 hb
        have h3 := (D.box_mem b hbD).2.1
        have h4 := (E.edge_mem e he b.1 (Or.inr h1)).1
        rw [← h.1] at h4
        exact absurd h3 (not_lt.2 h4)
      · exact hp hb

/-- The generator of a composite diagram at an event of a part is the generator of
that part. -/
private theorem genAt_eq_of_subset {F D : Diagram S} (hb : ∀ b, b ∈ D.boxes → b ∈ F.boxes)
    (he : ∀ e, e ∈ D.edges → e ∈ F.edges) (ht : ∀ p, D.IsTurn p → F.IsTurn p) {p : ℝ × ℝ}
    (hp : p ∈ D.events) : F.genAt p = D.genAt p := by
  rcases (D.mem_events p).1 hp with hp | hp
  · obtain ⟨b, hbD, rfl⟩ := List.mem_map.1 hp
    rw [D.genAt_box hbD, F.genAt_box (hb b hbD)]
  · have hpF := (ht p hp).1
    obtain ⟨hpD, e, heD, e', heD', h1, h2, -⟩ := hp
    rw [D.genAt_of_mem_edges hpD heD heD' h1 h2,
      F.genAt_of_mem_edges hpF (he e heD) (he e' heD') h1 h2]

/-- The generator of a composite diagram at an event of its first part is the generator of the
first part. -/
theorem genAt_left (h : F.IsComp D E) {p : ℝ × ℝ} (hp : p ∈ D.events) :
    F.genAt p = D.genAt p :=
  genAt_eq_of_subset (fun b hb => (h.2.2.2.2.2.2.1 b).2 (Or.inl hb))
    (fun e he => (h.2.2.2.2.2.2.2 e).2 (Or.inl he)) (fun p hp => (h.isTurn_iff p).2 (Or.inl hp)) hp

/-- The generator of a composite diagram at an event of its second part is the generator of
the second part. -/
theorem genAt_right (h : F.IsComp D E) {p : ℝ × ℝ} (hp : p ∈ E.events) :
    F.genAt p = E.genAt p :=
  genAt_eq_of_subset (fun b hb => (h.2.2.2.2.2.2.1 b).2 (Or.inr hb))
    (fun e he => (h.2.2.2.2.2.2.2 e).2 (Or.inr he)) (fun p hp => (h.isTurn_iff p).2 (Or.inr hp)) hp

/-- Two lists of edges without repetition, the first of which consists of the second and of
edges that do not pass above the point `p`, have the same number of edges passing
above `p`. -/
private theorem above_eq_of_forall {α : Type u} {es es' : List (Edge α)} (hnd : es.Nodup)
    (hnd' : es'.Nodup) {p : ℝ × ℝ}
    (h : ∀ e, e.PassesAbove 0 p → (e ∈ es ↔ e ∈ es')) :
    Autonomous.above 0 es p = Autonomous.above 0 es' p := by
  classical
  unfold Autonomous.above
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hnd.filter _) (hnd'.filter _)).2
    fun e => ?_)
  rw [List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨he, hP⟩
    exact ⟨(h e (by simpa using hP)).1 he, hP⟩
  · rintro ⟨he, hP⟩
    exact ⟨(h e (by simpa using hP)).2 he, hP⟩

/-- Above a point on the left of the common side, the edges of a composite diagram are those of
its first part. -/
theorem above_left (h : F.IsComp D E) {p : ℝ × ℝ} (hp : p.1 < D.right) :
    F.above p = D.above p :=
  above_eq_of_forall F.edges_nodup D.edges_nodup fun e hP => by
    rw [h.2.2.2.2.2.2.2 e]
    exact or_iff_left fun he => E.not_passesAbove_of_lt_left he (h.1 ▸ hp) hP

/-- Above a point on the right of the common side, the edges of a composite diagram are those
of its second part. -/
theorem above_right (h : F.IsComp D E) {p : ℝ × ℝ} (hp : E.left < p.1) :
    F.above p = E.above p :=
  above_eq_of_forall F.edges_nodup E.edges_nodup fun e hP => by
    rw [h.2.2.2.2.2.2.2 e]
    exact or_iff_right fun he => D.not_passesAbove_of_right_lt he (h.1 ▸ hp) hP

/-- The events of a composite diagram are the events of its first part followed by the events
of its second part. -/
theorem events_eq (h : F.IsComp D E) : F.events = D.events ++ E.events := by
  refine events_eq_of ?_ fun p => ?_
  · refine List.pairwise_append.2 ⟨pairwise_events, pairwise_events, fun p hp q hq => ?_⟩
    have h1 := (D.left_lt_and_lt_right_of_mem_events hp).2
    have h2 := (E.left_lt_and_lt_right_of_mem_events hq).1
    refine Or.inl ?_
    rw [lev_zero, lev_zero]
    exact h1.trans (h.1 ▸ h2)
  · rw [List.mem_append, D.mem_events, E.mem_events]
    refine Iff.trans ?_ (F.genAt_isSome_iff p).symm
    rw [h.mem_boxes_map_fst, h.isTurn_iff]
    tauto

/-- The sweep of a composite diagram is the sweep of its first part followed by the sweep of
its second part. -/
theorem sweep_eq (h : F.IsComp D E) (hD : IsPath D.dom D.sweep D.cod) :
    F.sweep = D.sweep ++ E.sweep := by
  have hdom : F.dom = D.dom := by
    unfold dom
    rw [h.2.2.2.2.1]
  have hcod : D.cod = E.dom := by
    unfold dom cod
    rw [h.2.1]
  have hskel : skel 0 Edge.num F.edges F.boxes =
      skel 0 Edge.num D.edges D.boxes ++ skel 0 Edge.num E.edges E.boxes := by
    have hev : Autonomous.events 0 Edge.num F.edges F.boxes = D.events ++ E.events := h.events_eq
    unfold skel
    rw [hev, List.filterMap_append]
    congr 1
    · refine List.filterMap_congr fun p hp => ?_
      have h1 : Autonomous.genAt Edge.num F.edges F.boxes p =
          Autonomous.genAt Edge.num D.edges D.boxes p := h.genAt_left hp
      have h2 : Autonomous.above 0 F.edges p = Autonomous.above 0 D.edges p :=
        h.above_left (D.left_lt_and_lt_right_of_mem_events hp).2
      rw [h1, h2]
    · refine List.filterMap_congr fun p hp => ?_
      have h1 : Autonomous.genAt Edge.num F.edges F.boxes p =
          Autonomous.genAt Edge.num E.edges E.boxes p := h.genAt_right hp
      have h2 : Autonomous.above 0 F.edges p = Autonomous.above 0 E.edges p :=
        h.above_right (E.left_lt_and_lt_right_of_mem_events hp).1
      rw [h1, h2]
  have hst : foldState D.dom (skel 0 Edge.num D.edges D.boxes) = D.cod := IsPath.foldState_eq hD
  unfold sweep sweepAt
  rw [hskel, hdom]
  refine (foldWord_append (T := S.wordSig) D.dom _ _).trans ?_
  rw [hst, hcod]

end IsComp

end Diagram

end Autonomous
