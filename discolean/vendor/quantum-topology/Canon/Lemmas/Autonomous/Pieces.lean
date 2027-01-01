/-
Atomic pieces of diagrams of the graphical language of autonomous categories: a single wire, a
single node, the empty diagram.
-/
import Canon.Autonomous.Isotopy
import Canon.Lemmas.Autonomous.Segment

/-!
# Atomic pieces of diagrams

Explicit diagrams from which standard diagrams are assembled.

* `Autonomous.mkEdge w p q`: the straight edge with label `w` between a point `p` and a point
  `q` to its right, directed as the parity of the winding number requires.
* `Autonomous.Diagram.wireD`: one straight wire from the left side to the right side.
* `Autonomous.Diagram.nodeD`: one node joined by straight legs to points of the two sides; the
  node is a box, or the turning point of a cap or of a cup, or a bend of one wire
  (`Autonomous.Diagram.NodeOK`).
* `Autonomous.Diagram.emptyD`: the empty diagram.
-/

namespace Autonomous

universe u

/-- The edge with label `w` between the point `p`, on the left, and the point `q`, on the right:
it is directed from `p` to `q` when the winding number is even and from `q` to `p` when it
is odd. -/
def mkEdge {α : Type u} (w : α × ℤ) (p q : ℝ × ℝ) : Edge α :=
  if Even w.2 then (p, q, w.1, w.2) else (q, p, w.1, w.2)

section MkEdge

variable {α : Type u} (w : α × ℤ) (p q : ℝ × ℝ)

/-- An edge with an even winding number is directed from the left point to the right point. -/
theorem mkEdge_of_even (hw : Even w.2) : mkEdge w p q = (p, q, w.1, w.2) :=
  if_pos hw

/-- An edge with an odd winding number is directed from the right point to the left point. -/
theorem mkEdge_of_not_even (hw : ¬ Even w.2) : mkEdge w p q = (q, p, w.1, w.2) :=
  if_neg hw

/-- The object variable of `mkEdge w p q`. -/
@[simp]
theorem mkEdge_obj : (mkEdge w p q).obj = w.1 := by
  unfold mkEdge; split_ifs <;> rfl

/-- The winding number of `mkEdge w p q`. -/
@[simp]
theorem mkEdge_num : (mkEdge w p q).num = w.2 := by
  unfold mkEdge; split_ifs <;> rfl

/-- The label of `mkEdge w p q`. -/
@[simp]
theorem mkEdge_label : (mkEdge w p q).label = w := by
  unfold mkEdge; split_ifs <;> rfl

/-- The source of an edge with an even winding number is the left point. -/
@[simp]
theorem mkEdge_src_of_even (hw : Even w.2) : (mkEdge w p q).src = p := by
  rw [mkEdge_of_even w p q hw]; rfl

/-- The target of an edge with an even winding number is the right point. -/
@[simp]
theorem mkEdge_tgt_of_even (hw : Even w.2) : (mkEdge w p q).tgt = q := by
  rw [mkEdge_of_even w p q hw]; rfl

/-- The source of an edge with an odd winding number is the right point. -/
@[simp]
theorem mkEdge_src_of_not_even (hw : ¬ Even w.2) : (mkEdge w p q).src = q := by
  rw [mkEdge_of_not_even w p q hw]; rfl

/-- The target of an edge with an odd winding number is the left point. -/
@[simp]
theorem mkEdge_tgt_of_not_even (hw : ¬ Even w.2) : (mkEdge w p q).tgt = p := by
  rw [mkEdge_of_not_even w p q hw]; rfl

/-- The edge `mkEdge w p q` joins `p` and `q`. -/
theorem mkEdge_joins : (mkEdge w p q).Joins p q := by
  by_cases hw : Even w.2
  · exact Or.inl ⟨mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw⟩
  · exact Or.inr ⟨mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw⟩

/-- The end points of `mkEdge w p q` are `p` and `q`. -/
theorem mkEdge_endsAt_iff {r : ℝ × ℝ} : (mkEdge w p q).EndsAt r ↔ p = r ∨ q = r := by
  by_cases hw : Even w.2
  · rw [Edge.EndsAt, mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw]
  · rw [Edge.EndsAt, mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw, or_comm]

/-- If `mkEdge w p q` joins `p` and `r`, and `p ≠ q`, then `r = q`. -/
theorem eq_of_mkEdge_joins_left {r : ℝ × ℝ} (hpq : p ≠ q) (h : (mkEdge w p q).Joins p r) :
    r = q := by
  by_cases hw : Even w.2
  · rw [Edge.Joins, mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw] at h
    rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h.symm
    · exact absurd (h2.symm) hpq
  · rw [Edge.Joins, mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw] at h
    rcases h with ⟨h1, h2⟩ | ⟨h, -⟩
    · exact absurd h1.symm hpq
    · exact h.symm

/-- If `mkEdge w p q` joins `q` and `r`, and `p ≠ q`, then `r = p`. -/
theorem eq_of_mkEdge_joins_right {r : ℝ × ℝ} (hpq : p ≠ q) (h : (mkEdge w p q).Joins q r) :
    r = p := by
  by_cases hw : Even w.2
  · rw [Edge.Joins, mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw] at h
    rcases h with ⟨h1, h2⟩ | ⟨h, -⟩
    · exact absurd h1 hpq
    · exact h.symm
  · rw [Edge.Joins, mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw] at h
    rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h.symm
    · exact absurd h2 hpq

/-- The segment of `mkEdge w p q` is the segment from `p` to `q`. -/
@[simp]
theorem segment_mkEdge :
    segment ℝ (mkEdge w p q).src (mkEdge w p q).tgt = segment ℝ p q := by
  by_cases hw : Even w.2
  · rw [mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw]
  · rw [mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw, segment_symm]

/-- The two end points of `mkEdge w p q` are distinct when `p` and `q` are. -/
theorem mkEdge_src_ne_tgt (hpq : p ≠ q) : (mkEdge w p q).src ≠ (mkEdge w p q).tgt := by
  by_cases hw : Even w.2
  · rwa [mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw]
  · rw [mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw]
    exact hpq.symm

/-- The edge `mkEdge w p q` is not vertical when `p` and `q` have distinct abscissas. -/
theorem mkEdge_src_fst_ne_tgt_fst (hpq : p.1 ≠ q.1) :
    (mkEdge w p q).src.1 ≠ (mkEdge w p q).tgt.1 := by
  by_cases hw : Even w.2
  · rwa [mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw]
  · rw [mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw]
    exact hpq.symm

/-- When `p` lies to the left of `q`, the direction of `mkEdge w p q` agrees with its winding
number. -/
theorem mkEdge_runs (hpq : p.1 < q.1) :
    Runs ((mkEdge w p q).tgt - (mkEdge w p q).src) (mkEdge w p q).num := by
  rw [mkEdge_num]
  by_cases hw : Even w.2
  · rw [mkEdge_src_of_even w p q hw, mkEdge_tgt_of_even w p q hw]
    exact Or.inl ⟨hw, Or.inl (by simpa using hpq)⟩
  · rw [mkEdge_src_of_not_even w p q hw, mkEdge_tgt_of_not_even w p q hw]
    exact Or.inr ⟨Int.not_even_iff_odd.1 hw, Or.inl (by simpa using hpq)⟩

variable {w p q}

/-- The label and the two points of `mkEdge w p q` are determined by the edge. -/
theorem mkEdge_injective {w' : α × ℤ} {p' q' : ℝ × ℝ} (h : mkEdge w p q = mkEdge w' p' q') :
    w = w' ∧ p = p' ∧ q = q' := by
  have hw : w = w' := by
    have := congrArg Edge.label h
    rwa [mkEdge_label, mkEdge_label] at this
  subst hw
  refine ⟨rfl, ?_⟩
  by_cases hw : Even w.2
  · rw [mkEdge_of_even w p q hw, mkEdge_of_even w p' q' hw] at h
    simp only [Prod.mk.injEq, and_true] at h
    exact h
  · rw [mkEdge_of_not_even w p q hw, mkEdge_of_not_even w p' q' hw] at h
    simp only [Prod.mk.injEq, and_true] at h
    exact ⟨h.2, h.1⟩

end MkEdge

/-- The fold of a list of real numbers by `min` from `c` is a lower bound of `c` and of the
entries of the list. -/
theorem foldr_min_le (l : List ℝ) (c : ℝ) : l.foldr min c ≤ c ∧ ∀ x ∈ l, l.foldr min c ≤ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(min_le_right _ _).trans ih.1, min_le_left _ _,
      fun x hx => (min_le_right _ _).trans (ih.2 x hx)⟩

/-- The fold of a list of real numbers by `max` from `c` is an upper bound of `c` and of the
entries of the list. -/
theorem le_foldr_max (l : List ℝ) (c : ℝ) : c ≤ l.foldr max c ∧ ∀ x ∈ l, x ≤ l.foldr max c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨ih.1.trans (le_max_right _ _), le_max_left _ _,
      fun x hx => (ih.2 x hx).trans (le_max_right _ _)⟩

/-- In a list whose second components are strictly decreasing, an entry is determined by its
second component. -/
theorem eq_of_snd_eq_of_pairwise {β : Type*} {L : List (β × ℝ)}
    (hL : (L.map Prod.snd).Pairwise fun a b => b < a) {a b : β × ℝ} (ha : a ∈ L) (hb : b ∈ L)
    (h : a.2 = b.2) : a = b :=
  List.inj_on_of_nodup_map (hL.imp fun hab => (ne_of_gt hab)) ha hb h

section Node

variable {α : Type u} {x₀ x₁ : ℝ} {v : ℝ × ℝ} {L R : List ((α × ℤ) × ℝ)}

/-- The edges of a node piece: straight legs from points of the left side `x = x₀` to the node
`v` and from `v` to points of the right side `x = x₁`. -/
def nodeEdges (x₀ x₁ : ℝ) (v : ℝ × ℝ) (L R : List ((α × ℤ) × ℝ)) : List (Edge α) :=
  L.map (fun a => mkEdge a.1 (x₀, a.2) v) ++ R.map (fun a => mkEdge a.1 v (x₁, a.2))

/-- An edge of a node piece is a left leg or a right leg. -/
theorem mem_nodeEdges {e : Edge α} :
    e ∈ nodeEdges x₀ x₁ v L R ↔
      (∃ a ∈ L, mkEdge a.1 (x₀, a.2) v = e) ∨ ∃ a ∈ R, mkEdge a.1 v (x₁, a.2) = e := by
  simp [nodeEdges]

/-- Every edge of a node piece ends at the node. -/
theorem endsAt_node_of_mem_nodeEdges {e : Edge α} (he : e ∈ nodeEdges x₀ x₁ v L R) :
    e.EndsAt v := by
  rcases mem_nodeEdges.1 he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · exact (mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl)
  · exact (mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl)

/-- An end point of an edge of a node piece is the node, or the far end of a left leg, or the
far end of a right leg. -/
theorem endsAt_of_mem_nodeEdges {e : Edge α} (he : e ∈ nodeEdges x₀ x₁ v L R) {p : ℝ × ℝ}
    (hp : e.EndsAt p) :
    p = v ∨ (∃ a ∈ L, p = (x₀, a.2) ∧ e = mkEdge a.1 (x₀, a.2) v) ∨
      ∃ a ∈ R, p = (x₁, a.2) ∧ e = mkEdge a.1 v (x₁, a.2) := by
  rcases mem_nodeEdges.1 he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact Or.inr (Or.inl ⟨a, ha, rfl, rfl⟩)
    · exact Or.inl rfl
  · rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨a, ha, rfl, rfl⟩)

/-- Two edges of a node piece with a common end point other than the node are equal. -/
theorem eq_of_endsAt_of_mem_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁)
    (hL : (L.map Prod.snd).Pairwise fun a b => b < a)
    (hR : (R.map Prod.snd).Pairwise fun a b => b < a) {e e' : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) (he' : e' ∈ nodeEdges x₀ x₁ v L R) {p : ℝ × ℝ}
    (hp : p ≠ v) (h : e.EndsAt p) (h' : e'.EndsAt p) : e = e' := by
  rcases endsAt_of_mem_nodeEdges he h with h2 | ⟨a, ha, h2, rfl⟩ | ⟨a, ha, h2, rfl⟩
  · exact absurd h2 hp
  · rcases endsAt_of_mem_nodeEdges he' h' with h3 | ⟨b, hb, h3, rfl⟩ | ⟨b, hb, h3, rfl⟩
    · exact absurd h3 hp
    · rw [h2] at h3
      rw [eq_of_snd_eq_of_pairwise hL ha hb (Prod.mk.inj h3).2]
    · rw [h2] at h3
      have := congrArg Prod.fst h3
      simp only at this
      linarith
  · rcases endsAt_of_mem_nodeEdges he' h' with h3 | ⟨b, hb, h3, rfl⟩ | ⟨b, hb, h3, rfl⟩
    · exact absurd h3 hp
    · rw [h2] at h3
      have := congrArg Prod.fst h3
      simp only at this
      linarith
    · rw [h2] at h3
      rw [eq_of_snd_eq_of_pairwise hR ha hb (Prod.mk.inj h3).2]

/-- The edges of a node piece are pairwise distinct. -/
theorem nodup_nodeEdges (h₀ : x₀ < v.1)
    (hL : (L.map Prod.snd).Pairwise fun a b => b < a)
    (hR : (R.map Prod.snd).Pairwise fun a b => b < a) : (nodeEdges x₀ x₁ v L R).Nodup := by
  have hLn : L.Nodup := List.Nodup.of_map _ (hL.imp fun hab => (ne_of_gt hab))
  have hRn : R.Nodup := List.Nodup.of_map _ (hR.imp fun hab => (ne_of_gt hab))
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hLn
    intro a _ b _ hab
    obtain ⟨h1, h2, -⟩ := mkEdge_injective hab
    exact Prod.ext h1 (Prod.mk.inj h2).2
  · refine List.Nodup.map_on ?_ hRn
    intro a _ b _ hab
    obtain ⟨h1, -, h2⟩ := mkEdge_injective hab
    exact Prod.ext h1 (Prod.mk.inj h2).2
  · intro e he e' he' hee'
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 he'
    obtain ⟨-, h2, -⟩ := mkEdge_injective hee'
    have := congrArg Prod.fst h2
    simp only at this
    linarith

/-- The two end points of an edge of a node piece are distinct. -/
theorem src_ne_tgt_of_mem_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {e : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) : e.src ≠ e.tgt := by
  rcases mem_nodeEdges.1 he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · exact mkEdge_src_ne_tgt _ _ _ fun h => h₀.ne (congrArg Prod.fst h)
  · exact mkEdge_src_ne_tgt _ _ _ fun h => h₁.ne (congrArg Prod.fst h)

/-- No edge of a node piece is vertical. -/
theorem src_fst_ne_tgt_fst_of_mem_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {e : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) : e.src.1 ≠ e.tgt.1 := by
  rcases mem_nodeEdges.1 he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · exact mkEdge_src_fst_ne_tgt_fst _ _ _ h₀.ne
  · exact mkEdge_src_fst_ne_tgt_fst _ _ _ h₁.ne

/-- The direction of every edge of a node piece agrees with its winding number. -/
theorem runs_of_mem_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {e : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) : Runs (e.tgt - e.src) e.num := by
  rcases mem_nodeEdges.1 he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · exact mkEdge_runs _ _ _ h₀
  · exact mkEdge_runs _ _ _ h₁

/-- The end points of the edges of a node piece lie in its rectangle. -/
theorem mem_rectangle_of_mem_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {e : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    x₀ ≤ p.1 ∧ p.1 ≤ x₁ ∧ (L.map Prod.snd ++ R.map Prod.snd).foldr min v.2 - 1 < p.2 ∧
      p.2 < (L.map Prod.snd ++ R.map Prod.snd).foldr max v.2 + 1 := by
  have hmin := foldr_min_le (L.map Prod.snd ++ R.map Prod.snd) v.2
  have hmax := le_foldr_max (L.map Prod.snd ++ R.map Prod.snd) v.2
  rcases endsAt_of_mem_nodeEdges he hp with rfl | ⟨a, ha, rfl, -⟩ | ⟨a, ha, rfl, -⟩
  · exact ⟨h₀.le, h₁.le, by linarith [hmin.1], by linarith [hmax.1]⟩
  · have hmem : a.2 ∈ L.map Prod.snd ++ R.map Prod.snd :=
      List.mem_append_left _ (List.mem_map_of_mem ha)
    have h2 := hmin.2 _ hmem
    have h3 := hmax.2 _ hmem
    exact ⟨le_refl _, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  · have hmem : a.2 ∈ L.map Prod.snd ++ R.map Prod.snd :=
      List.mem_append_right _ (List.mem_map_of_mem ha)
    have h2 := hmin.2 _ hmem
    have h3 := hmax.2 _ hmem
    exact ⟨by simp only; linarith, le_refl _, by simp only; linarith, by simp only; linarith⟩

/-- The node of a node piece lies in the open rectangle of the piece. -/
theorem node_mem_rectangle :
    (L.map Prod.snd ++ R.map Prod.snd).foldr min v.2 - 1 < v.2 ∧
      v.2 < (L.map Prod.snd ++ R.map Prod.snd).foldr max v.2 + 1 := by
  have hmin := foldr_min_le (L.map Prod.snd ++ R.map Prod.snd) v.2
  have hmax := le_foldr_max (L.map Prod.snd ++ R.map Prod.snd) v.2
  exact ⟨by linarith [hmin.1], by linarith [hmax.1]⟩

/-- Two legs of a node piece on the same side, with far ends at different heights, meet only at
the node. -/
theorem eq_node_of_mem_segment_of_ne {x : ℝ} (hx : x ≠ v.1) {a b : ℝ} (hab : a ≠ b) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (x, a) v) (hp' : p ∈ segment ℝ (x, b) v) : p = v := by
  rw [segment_symm] at hp'
  refine eq_of_mem_segment_of_bend (Or.inl ?_) hp hp'
  simp only [orient]
  intro h
  have h2 : (v.1 - x) * (b - a) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hx (by linarith)
  · exact hab (by linarith)

/-- A left leg and a right leg of a node piece meet only at the node. -/
theorem eq_node_of_mem_segment_left_right (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (x₀, a) v) (hp' : p ∈ segment ℝ v (x₁, b)) : p = v := by
  rw [segment_symm] at hp
  exact eq_of_mem_segment_of_separated 1 0 (-v.1) (by ring) (by simp only; linarith)
    (by simp only; linarith) hp hp'

/-- Distinct edges of a node piece meet only at the node. -/
theorem eq_node_of_mem_segment_of_mem_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁)
    (hL : (L.map Prod.snd).Pairwise fun a b => b < a)
    (hR : (R.map Prod.snd).Pairwise fun a b => b < a) {e e' : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) (he' : e' ∈ nodeEdges x₀ x₁ v L R) (hne : e ≠ e')
    {p : ℝ × ℝ} (hp : p ∈ segment ℝ e.src e.tgt) (hp' : p ∈ segment ℝ e'.src e'.tgt) : p = v := by
  rcases mem_nodeEdges.1 he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases mem_nodeEdges.1 he' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    rw [segment_mkEdge] at hp hp'
  · by_cases hab : a.2 = b.2
    · rw [eq_of_snd_eq_of_pairwise hL ha hb hab] at hne
      exact absurd rfl hne
    · exact eq_node_of_mem_segment_of_ne h₀.ne hab hp hp'
  · exact eq_node_of_mem_segment_left_right h₀ h₁ hp hp'
  · exact eq_node_of_mem_segment_left_right h₀ h₁ hp' hp
  · by_cases hab : a.2 = b.2
    · rw [eq_of_snd_eq_of_pairwise hR ha hb hab] at hne
      exact absurd rfl hne
    · rw [segment_symm] at hp hp'
      exact eq_node_of_mem_segment_of_ne h₁.ne' hab hp hp'

/-- The far ends of the left legs of a node piece, from top to bottom, form the fan of edges on
the left of the node. -/
theorem isFan_left_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁)
    (hL : (L.map Prod.snd).Pairwise fun a b => b < a) :
    IsFan (nodeEdges x₀ x₁ v L R) v (-1) (L.map Prod.fst) := by
  refine ⟨L.map fun a => ((x₀, a.2), a.1), ?_, ?_, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · rw [List.pairwise_map] at hL ⊢
    refine hL.imp ?_
    intro a b hab
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine ⟨by simp only; linarith, _, mem_nodeEdges.2 (Or.inl ⟨a, ha, rfl⟩), ?_,
      mkEdge_label _ _ _⟩
    rcases mkEdge_joins a.1 (x₀, a.2) v with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro e he q hq hpos
    rcases mem_nodeEdges.1 he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have hq' := eq_of_mkEdge_joins_right _ _ _ (fun h => h₀.ne (congrArg Prod.fst h)) hq
      subst hq'
      rw [mkEdge_label]
      exact List.mem_map.2 ⟨a, ha, rfl⟩
    · have hq' := eq_of_mkEdge_joins_left _ _ _ (fun h => h₁.ne (congrArg Prod.fst h)) hq
      subst hq'
      simp only at hpos
      linarith

/-- The far ends of the right legs of a node piece, from top to bottom, form the fan of edges
on the right of the node. -/
theorem isFan_right_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁)
    (hR : (R.map Prod.snd).Pairwise fun a b => b < a) :
    IsFan (nodeEdges x₀ x₁ v L R) v 1 (R.map Prod.fst) := by
  refine ⟨R.map fun a => ((x₁, a.2), a.1), ?_, ?_, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · rw [List.pairwise_map] at hR ⊢
    refine hR.imp ?_
    intro a b hab
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨by simp only; linarith, _, mem_nodeEdges.2 (Or.inr ⟨a, ha, rfl⟩),
      mkEdge_joins _ _ _, mkEdge_label _ _ _⟩
  · intro e he q hq hpos
    rcases mem_nodeEdges.1 he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have hq' := eq_of_mkEdge_joins_right _ _ _ (fun h => h₀.ne (congrArg Prod.fst h)) hq
      subst hq'
      simp only at hpos
      linarith
    · have hq' := eq_of_mkEdge_joins_left _ _ _ (fun h => h₁.ne (congrArg Prod.fst h)) hq
      subst hq'
      rw [mkEdge_label]
      exact List.mem_map.2 ⟨a, ha, rfl⟩

/-- In a node piece that is a cap, a cup or a bend there are exactly two edges, one arriving at
the node and one leaving it; they carry the same object variable, and their winding numbers
differ as the turn at the node requires. -/
theorem exists_in_out_nodeEdges (h₀ : x₀ < v.1) (h₁ : v.1 < x₁)
    (hL : (L.map Prod.snd).Pairwise fun a b => b < a)
    (hR : (R.map Prod.snd).Pairwise fun a b => b < a)
    (h : (∃ (w : α × ℤ) (a b : ℝ), L = [((w.1, w.2 + 1), a), (w, b)] ∧ R = []) ∨
      (∃ (w : α × ℤ) (a b : ℝ), L = [] ∧ R = [(w, a), ((w.1, w.2 + 1), b)]) ∨
      ∃ (w : α × ℤ) (a b : ℝ), L = [(w, a)] ∧ R = [(w, b)]) :
    ∃ ein eout : Edge α, (∀ e, e ∈ nodeEdges x₀ x₁ v L R ↔ e = ein ∨ e = eout) ∧
      ein.tgt = v ∧ eout.src = v ∧ ein.src ≠ v ∧ eout.tgt ≠ v ∧ ein.obj = eout.obj ∧
      Turn (ein.tgt - ein.src) ein.num (eout.tgt - eout.src) eout.num := by
  have hx₀ : ∀ a : ℝ, (x₀, a) ≠ v := fun a h => h₀.ne (congrArg Prod.fst h)
  have hx₁ : ∀ a : ℝ, (x₁, a) ≠ v := fun a h => h₁.ne' (congrArg Prod.fst h)
  rcases h with ⟨w, a, b, rfl, rfl⟩ | ⟨w, a, b, rfl, rfl⟩ | ⟨w, a, b, rfl, rfl⟩
  · have hab : b < a := by simpa using hL
    by_cases hw : Even w.2
    · have hw' : ¬ Even (w.1, w.2 + 1).2 := by
        simp only [Int.even_add_one, not_not]; exact hw
      refine ⟨mkEdge w (x₀, b) v, mkEdge (w.1, w.2 + 1) (x₀, a) v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        simp only [nodeEdges, List.map_cons, List.map_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        exact or_comm
      · exact mkEdge_tgt_of_even _ _ _ hw
      · exact mkEdge_src_of_not_even _ _ _ hw'
      · rw [mkEdge_src_of_even _ _ _ hw]; exact hx₀ b
      · rw [mkEdge_tgt_of_not_even _ _ _ hw']; exact hx₀ a
      · rw [mkEdge_obj, mkEdge_obj]
      · rw [mkEdge_src_of_even _ _ _ hw, mkEdge_tgt_of_even _ _ _ hw,
          mkEdge_src_of_not_even _ _ _ hw', mkEdge_tgt_of_not_even _ _ _ hw', mkEdge_num,
          mkEdge_num]
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        nlinarith
    · have hw' : Even (w.1, w.2 + 1).2 := by
        simp only [Int.even_add_one]; exact hw
      refine ⟨mkEdge (w.1, w.2 + 1) (x₀, a) v, mkEdge w (x₀, b) v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        simp only [nodeEdges, List.map_cons, List.map_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false]
      · exact mkEdge_tgt_of_even _ _ _ hw'
      · exact mkEdge_src_of_not_even _ _ _ hw
      · rw [mkEdge_src_of_even _ _ _ hw']; exact hx₀ a
      · rw [mkEdge_tgt_of_not_even _ _ _ hw]; exact hx₀ b
      · rw [mkEdge_obj, mkEdge_obj]
      · rw [mkEdge_src_of_even _ _ _ hw', mkEdge_tgt_of_even _ _ _ hw',
          mkEdge_src_of_not_even _ _ _ hw, mkEdge_tgt_of_not_even _ _ _ hw, mkEdge_num,
          mkEdge_num]
        refine Or.inr (Or.inr ⟨by simp, ?_⟩)
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        nlinarith
  · have hab : b < a := by simpa using hR
    by_cases hw : Even w.2
    · have hw' : ¬ Even (w.1, w.2 + 1).2 := by
        simp only [Int.even_add_one, not_not]; exact hw
      refine ⟨mkEdge (w.1, w.2 + 1) v (x₁, b), mkEdge w v (x₁, a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        simp only [nodeEdges, List.map_cons, List.map_nil, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false]
        exact or_comm
      · exact mkEdge_tgt_of_not_even _ _ _ hw'
      · exact mkEdge_src_of_even _ _ _ hw
      · rw [mkEdge_src_of_not_even _ _ _ hw']; exact hx₁ b
      · rw [mkEdge_tgt_of_even _ _ _ hw]; exact hx₁ a
      · rw [mkEdge_obj, mkEdge_obj]
      · rw [mkEdge_src_of_even _ _ _ hw, mkEdge_tgt_of_even _ _ _ hw,
          mkEdge_src_of_not_even _ _ _ hw', mkEdge_tgt_of_not_even _ _ _ hw', mkEdge_num,
          mkEdge_num]
        refine Or.inr (Or.inr ⟨by simp, ?_⟩)
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        nlinarith
    · have hw' : Even (w.1, w.2 + 1).2 := by
        simp only [Int.even_add_one]; exact hw
      refine ⟨mkEdge w v (x₁, a), mkEdge (w.1, w.2 + 1) v (x₁, b), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        simp only [nodeEdges, List.map_cons, List.map_nil, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false]
      · exact mkEdge_tgt_of_not_even _ _ _ hw
      · exact mkEdge_src_of_even _ _ _ hw'
      · rw [mkEdge_src_of_not_even _ _ _ hw]; exact hx₁ a
      · rw [mkEdge_tgt_of_even _ _ _ hw']; exact hx₁ b
      · rw [mkEdge_obj, mkEdge_obj]
      · rw [mkEdge_src_of_even _ _ _ hw', mkEdge_tgt_of_even _ _ _ hw',
          mkEdge_src_of_not_even _ _ _ hw, mkEdge_tgt_of_not_even _ _ _ hw, mkEdge_num,
          mkEdge_num]
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        nlinarith
  · by_cases hw : Even w.2
    · refine ⟨mkEdge w (x₀, a) v, mkEdge w v (x₁, b), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        simp only [nodeEdges, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false]
      · exact mkEdge_tgt_of_even _ _ _ hw
      · exact mkEdge_src_of_even _ _ _ hw
      · rw [mkEdge_src_of_even _ _ _ hw]; exact hx₀ a
      · rw [mkEdge_tgt_of_even _ _ _ hw]; exact hx₁ b
      · rw [mkEdge_obj, mkEdge_obj]
      · rw [mkEdge_num, mkEdge_num]
        exact Or.inl rfl
    · refine ⟨mkEdge w v (x₁, b), mkEdge w (x₀, a) v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        simp only [nodeEdges, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false]
        exact or_comm
      · exact mkEdge_tgt_of_not_even _ _ _ hw
      · exact mkEdge_src_of_not_even _ _ _ hw
      · rw [mkEdge_src_of_not_even _ _ _ hw]; exact hx₁ b
      · rw [mkEdge_tgt_of_not_even _ _ _ hw]; exact hx₀ a
      · rw [mkEdge_obj, mkEdge_obj]
      · rw [mkEdge_num, mkEdge_num]
        exact Or.inl rfl

/-- An end point of an edge of a node piece that lies strictly between the two sides is the
node. -/
theorem eq_node_of_endsAt_of_lt {e : Edge α} (he : e ∈ nodeEdges x₀ x₁ v L R) {p : ℝ × ℝ}
    (hp : e.EndsAt p) (h1 : x₀ < p.1) (h2 : p.1 < x₁) : p = v := by
  rcases endsAt_of_mem_nodeEdges he hp with h3 | ⟨a, -, rfl, -⟩ | ⟨a, -, rfl, -⟩
  · exact h3
  · exact absurd h1 (lt_irrefl _)
  · exact absurd h2 (lt_irrefl _)

/-- An end point on the left side of an edge of a node piece is the far end of a left leg. -/
theorem exists_of_endsAt_of_fst_eq_left (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {e : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) {p : ℝ × ℝ} (hp : e.EndsAt p) (h1 : p.1 = x₀) :
    ∃ a ∈ L, p = (x₀, a.2) ∧ e = mkEdge a.1 (x₀, a.2) v := by
  rcases endsAt_of_mem_nodeEdges he hp with rfl | h3 | ⟨a, -, rfl, -⟩
  · exact absurd h1 h₀.ne'
  · exact h3
  · simp only at h1
    linarith

/-- An end point on the right side of an edge of a node piece is the far end of a right leg. -/
theorem exists_of_endsAt_of_fst_eq_right (h₀ : x₀ < v.1) (h₁ : v.1 < x₁) {e : Edge α}
    (he : e ∈ nodeEdges x₀ x₁ v L R) {p : ℝ × ℝ} (hp : e.EndsAt p) (h1 : p.1 = x₁) :
    ∃ a ∈ R, p = (x₁, a.2) ∧ e = mkEdge a.1 v (x₁, a.2) := by
  rcases endsAt_of_mem_nodeEdges he hp with rfl | ⟨a, -, rfl, -⟩ | h3
  · exact absurd h1 h₁.ne
  · simp only at h1
    linarith
  · exact h3

end Node

namespace Diagram

variable {S : Signature.{u}}

/-- The conditions on a node piece: the node `v` lies strictly between the two sides, the legs on
each side are listed from top to bottom, and the node is a box with the legs of its domain and
codomain, or a cap, or a cup, or a bend of one wire. -/
def NodeOK (S : Signature.{u}) (x₀ x₁ : ℝ) (v : ℝ × ℝ) (L R : List ((S.Obj × ℤ) × ℝ))
    (bx : List ((ℝ × ℝ) × S.Mor)) : Prop :=
  x₀ < v.1 ∧ v.1 < x₁ ∧ (L.map Prod.snd).Pairwise (fun a b => b < a) ∧
  (R.map Prod.snd).Pairwise (fun a b => b < a) ∧
  ((∃ f, bx = [(v, f)] ∧ L.map Prod.fst = (S.dom f).wires ∧ R.map Prod.fst = (S.cod f).wires) ∨
   (bx = [] ∧ ∃ (w : S.Obj × ℤ) (h₁ h₂ : ℝ), L = [((w.1, w.2 + 1), h₁), (w, h₂)] ∧ R = []) ∨
   (bx = [] ∧ ∃ (w : S.Obj × ℤ) (h₁ h₂ : ℝ), L = [] ∧ R = [(w, h₁), ((w.1, w.2 + 1), h₂)]) ∨
   (bx = [] ∧ ∃ (w : S.Obj × ℤ) (h h' : ℝ), L = [(w, h)] ∧ R = [(w, h')]))

section NodeOK

variable {x₀ x₁ : ℝ} {v : ℝ × ℝ} {L R : List ((S.Obj × ℤ) × ℝ)} {bx : List ((ℝ × ℝ) × S.Mor)}

/-- A box of a node piece sits at the node, and the legs carry the labels of the wires of its
domain and of its codomain. -/
theorem NodeOK.of_mem_boxes (h : NodeOK S x₀ x₁ v L R bx) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ bx) :
    b.1 = v ∧ L.map Prod.fst = (S.dom b.2).wires ∧ R.map Prod.fst = (S.cod b.2).wires := by
  rcases h.2.2.2.2 with ⟨f, rfl, h1, h2⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [List.mem_singleton] at hb
    subst hb
    exact ⟨rfl, h1, h2⟩
  · exact absurd hb List.not_mem_nil
  · exact absurd hb List.not_mem_nil
  · exact absurd hb List.not_mem_nil

/-- The boxes of a node piece have distinct positions. -/
theorem NodeOK.nodup_boxes (h : NodeOK S x₀ x₁ v L R bx) : (bx.map Prod.fst).Nodup := by
  rcases h.2.2.2.2 with ⟨f, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact List.nodup_singleton _
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil

/-- In a node piece without a box at the node there are exactly two edges, one arriving at the
node and one leaving it; they carry the same object variable, and their winding numbers differ
as the turn at the node requires. -/
theorem NodeOK.exists_in_out (h : NodeOK S x₀ x₁ v L R bx) (hv : v ∉ bx.map Prod.fst) :
    ∃ ein eout : Edge S.Obj, (∀ e, e ∈ nodeEdges x₀ x₁ v L R ↔ e = ein ∨ e = eout) ∧
      ein.tgt = v ∧ eout.src = v ∧ ein.src ≠ v ∧ eout.tgt ≠ v ∧ ein.obj = eout.obj ∧
      Turn (ein.tgt - ein.src) ein.num (eout.tgt - eout.src) eout.num := by
  refine exists_in_out_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 ?_
  rcases h.2.2.2.2 with ⟨f, rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · exact absurd (List.mem_singleton_self _) hv
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

end NodeOK

/-- A node piece: one node `v` joined by straight legs to points of the left side `x = x₀` and
of the right side `x = x₁`. -/
def nodeD (x₀ x₁ : ℝ) (v : ℝ × ℝ) (L R : List ((S.Obj × ℤ) × ℝ))
    (bx : List ((ℝ × ℝ) × S.Mor)) (h : NodeOK S x₀ x₁ v L R bx) : Diagram S where
  left := x₀
  right := x₁
  bottom := ((L.map Prod.snd ++ R.map Prod.snd).foldr min v.2) - 1
  top := ((L.map Prod.snd ++ R.map Prod.snd).foldr max v.2) + 1
  edges := L.map (fun a => mkEdge a.1 (x₀, a.2) v) ++ R.map (fun a => mkEdge a.1 v (x₁, a.2))
  boxes := bx
  ins := L.map fun a => (a.2, a.1)
  outs := R.map fun a => (a.2, a.1)
  left_lt_right := h.1.trans h.2.1
  bottom_lt_top := node_mem_rectangle.1.trans node_mem_rectangle.2
  edges_nodup := nodup_nodeEdges h.1 h.2.2.1 h.2.2.2.1
  boxes_nodup := h.nodup_boxes
  edge_ne := fun _ he => src_ne_tgt_of_mem_nodeEdges h.1 h.2.1 he
  edge_runs := fun _ he => runs_of_mem_nodeEdges h.1 h.2.1 he
  edge_mem := fun _ he _ hp => mem_rectangle_of_mem_nodeEdges h.1 h.2.1 he hp
  box_mem := by
    intro b hb
    rw [(h.of_mem_boxes hb).1]
    exact ⟨h.1, h.2.1, node_mem_rectangle⟩
  planar := by
    intro e he e' he' hne p hp hp'
    have hpv := eq_node_of_mem_segment_of_mem_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 he he' hne
      hp hp'
    rw [hpv]
    exact ⟨endsAt_node_of_mem_nodeEdges he, endsAt_node_of_mem_nodeEdges he'⟩
  box_planar := by
    intro b hb e he _
    rw [(h.of_mem_boxes hb).1]
    exact endsAt_node_of_mem_nodeEdges he
  joint_tgt := by
    intro e he h1 h2 hbox
    have hv : e.tgt = v := eq_node_of_endsAt_of_lt he (Or.inr rfl) h1 h2
    rw [hv] at hbox
    obtain ⟨ein, eout, hmem, hin, hout, -, hout', hobj, hturn⟩ := h.exists_in_out hbox
    rcases (hmem e).1 he with rfl | rfl
    · exact ⟨eout, (hmem eout).2 (Or.inr rfl), hout.trans hin.symm, hobj.symm, hturn⟩
    · exact absurd hv hout'
  joint_src := by
    intro e he h1 h2 hbox
    have hv : e.src = v := eq_node_of_endsAt_of_lt he (Or.inl rfl) h1 h2
    rw [hv] at hbox
    obtain ⟨ein, eout, hmem, hin, hout, hin', -, -, -⟩ := h.exists_in_out hbox
    rcases (hmem e).1 he with rfl | rfl
    · exact absurd hv hin'
    · exact ⟨ein, (hmem ein).2 (Or.inl rfl), hin.trans hout.symm⟩
  tgt_inj := by
    intro e he e' he' htt hbox
    by_cases hv : e.tgt = v
    · rw [hv] at hbox
      obtain ⟨ein, eout, hmem, -, -, -, hout', -, -⟩ := h.exists_in_out hbox
      have h1 : e = ein := by
        rcases (hmem e).1 he with h1 | rfl
        · exact h1
        · exact absurd hv hout'
      have h2 : e' = ein := by
        rcases (hmem e').1 he' with h2 | rfl
        · exact h2
        · exact absurd (htt.symm.trans hv) hout'
      rw [h1, h2]
    · exact eq_of_endsAt_of_mem_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 he he' hv (Or.inr rfl)
        (Or.inr htt.symm)
  src_inj := by
    intro e he e' he' hss hbox
    by_cases hv : e.src = v
    · rw [hv] at hbox
      obtain ⟨ein, eout, hmem, -, -, hin', -, -, -⟩ := h.exists_in_out hbox
      have h1 : e = eout := by
        rcases (hmem e).1 he with rfl | h1
        · exact absurd hv hin'
        · exact h1
      have h2 : e' = eout := by
        rcases (hmem e').1 he' with rfl | h2
        · exact absurd (hss.symm.trans hv) hin'
        · exact h2
      rw [h1, h2]
    · exact eq_of_endsAt_of_mem_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 he he' hv (Or.inl rfl)
        (Or.inl hss.symm)
  joint_mem := by
    intro e he e' he' h1
    by_cases hv : e.tgt = v
    · rw [hv]
      exact ⟨h.1, h.2.1⟩
    · have h2 := eq_of_endsAt_of_mem_nodeEdges h.1 h.2.1 h.2.2.1 h.2.2.2.1 he he' hv (Or.inr rfl)
        (Or.inl h1.symm)
      subst h2
      exact absurd h1.symm (src_ne_tgt_of_mem_nodeEdges h.1 h.2.1 he)
  ins_sorted := by
    have hL := h.2.2.1
    rw [List.pairwise_map] at hL ⊢
    exact hL
  outs_sorted := by
    have hR := h.2.2.2.1
    rw [List.pairwise_map] at hR ⊢
    exact hR
  ins_edge := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, mem_nodeEdges.2 (Or.inl ⟨a, ha, rfl⟩), (mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl),
      mkEdge_label _ _ _⟩
  outs_edge := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, mem_nodeEdges.2 (Or.inr ⟨a, ha, rfl⟩), (mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl),
      mkEdge_label _ _ _⟩
  edge_ins := by
    intro e he p hp hp1
    obtain ⟨a, ha, rfl, rfl⟩ := exists_of_endsAt_of_fst_eq_left h.1 h.2.1 he hp hp1
    rw [mkEdge_label]
    exact ⟨List.mem_map.2 ⟨a, ha, rfl⟩, src_fst_ne_tgt_fst_of_mem_nodeEdges h.1 h.2.1 he⟩
  edge_outs := by
    intro e he p hp hp1
    obtain ⟨a, ha, rfl, rfl⟩ := exists_of_endsAt_of_fst_eq_right h.1 h.2.1 he hp hp1
    rw [mkEdge_label]
    exact ⟨List.mem_map.2 ⟨a, ha, rfl⟩, src_fst_ne_tgt_fst_of_mem_nodeEdges h.1 h.2.1 he⟩
  box_side := fun _ _ _ he _ => src_fst_ne_tgt_fst_of_mem_nodeEdges h.1 h.2.1 he
  box_dom := by
    intro b hb
    obtain ⟨h1, h2, -⟩ := h.of_mem_boxes hb
    rw [h1, ← h2]
    exact isFan_left_nodeEdges h.1 h.2.1 h.2.2.1
  box_cod := by
    intro b hb
    obtain ⟨h1, -, h2⟩ := h.of_mem_boxes hb
    rw [h1, ← h2]
    exact isFan_right_nodeEdges h.1 h.2.1 h.2.2.2.1

/-- A single straight wire with label `w` from the height `a` on the left side `x = x₀` to the
height `b` on the right side `x = x₁`. -/
def wireD (x₀ x₁ : ℝ) (w : S.Obj × ℤ) (a b : ℝ) (h : x₀ < x₁) : Diagram S where
  left := x₀
  right := x₁
  bottom := min a b - 1
  top := max a b + 1
  edges := [mkEdge w (x₀, a) (x₁, b)]
  boxes := []
  ins := [(a, w)]
  outs := [(b, w)]
  left_lt_right := h
  bottom_lt_top := by
    have h1 := min_le_left a b
    have h2 := le_max_left a b
    linarith
  edges_nodup := List.nodup_singleton _
  boxes_nodup := List.nodup_nil
  edge_ne := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact mkEdge_src_ne_tgt _ _ _ fun h' => h.ne (congrArg Prod.fst h')
  edge_runs := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact mkEdge_runs _ _ _ h
  edge_mem := by
    intro e he p hp
    rw [List.mem_singleton] at he
    subst he
    have h1 := min_le_left a b
    have h2 := le_max_left a b
    have h3 := min_le_right a b
    have h4 := le_max_right a b
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact ⟨le_refl _, h.le, by simp only; linarith, by simp only; linarith⟩
    · exact ⟨h.le, le_refl _, by simp only; linarith, by simp only; linarith⟩
  box_mem := by simp
  planar := by
    intro e he e' he' hne
    rw [List.mem_singleton] at he he'
    exact absurd (he.trans he'.symm) hne
  box_planar := by simp
  joint_tgt := by
    intro e he h1 h2
    rw [List.mem_singleton] at he
    subst he
    have h3 : (mkEdge w (x₀, a) (x₁, b)).EndsAt (mkEdge w (x₀, a) (x₁, b)).tgt := Or.inr rfl
    rcases (mkEdge_endsAt_iff _ _ _).1 h3 with h4 | h4
    · rw [← h4] at h1; exact absurd h1 (lt_irrefl _)
    · rw [← h4] at h2; exact absurd h2 (lt_irrefl _)
  joint_src := by
    intro e he h1 h2
    rw [List.mem_singleton] at he
    subst he
    have h3 : (mkEdge w (x₀, a) (x₁, b)).EndsAt (mkEdge w (x₀, a) (x₁, b)).src := Or.inl rfl
    rcases (mkEdge_endsAt_iff _ _ _).1 h3 with h4 | h4
    · rw [← h4] at h1; exact absurd h1 (lt_irrefl _)
    · rw [← h4] at h2; exact absurd h2 (lt_irrefl _)
  tgt_inj := by
    intro e he e' he' _ _
    rw [List.mem_singleton] at he he'
    exact he.trans he'.symm
  src_inj := by
    intro e he e' he' _ _
    rw [List.mem_singleton] at he he'
    exact he.trans he'.symm
  joint_mem := by
    intro e he e' he' h1
    rw [List.mem_singleton] at he he'
    subst he he'
    exact absurd h1.symm (mkEdge_src_ne_tgt _ _ _ fun h' => h.ne (congrArg Prod.fst h'))
  ins_sorted := List.pairwise_singleton _ _
  outs_sorted := List.pairwise_singleton _ _
  ins_edge := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_singleton_self _, (mkEdge_endsAt_iff _ _ _).2 (Or.inl rfl),
      mkEdge_label _ _ _⟩
  outs_edge := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_singleton_self _, (mkEdge_endsAt_iff _ _ _).2 (Or.inr rfl),
      mkEdge_label _ _ _⟩
  edge_ins := by
    intro e he p hp hp1
    rw [List.mem_singleton] at he
    subst he
    refine ⟨?_, mkEdge_src_fst_ne_tgt_fst _ _ _ h.ne⟩
    rw [mkEdge_label]
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact List.mem_singleton_self _
    · exact absurd hp1 h.ne'
  edge_outs := by
    intro e he p hp hp1
    rw [List.mem_singleton] at he
    subst he
    refine ⟨?_, mkEdge_src_fst_ne_tgt_fst _ _ _ h.ne⟩
    rw [mkEdge_label]
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · exact absurd hp1 h.ne
    · exact List.mem_singleton_self _
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The empty diagram in a rectangle. -/
def emptyD (S : Signature.{u}) (x₀ x₁ : ℝ) (h : x₀ < x₁) : Diagram S where
  left := x₀
  right := x₁
  bottom := 0
  top := 1
  edges := []
  boxes := []
  ins := []
  outs := []
  left_lt_right := h
  bottom_lt_top := by norm_num
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by simp
  edge_runs := by simp
  edge_mem := by simp
  box_mem := by simp
  planar := by simp
  box_planar := by simp
  joint_tgt := by simp
  joint_src := by simp
  tgt_inj := by simp
  src_inj := by simp
  joint_mem := by simp
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by simp
  outs_edge := by simp
  edge_ins := by simp
  edge_outs := by simp
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

end Diagram

end Autonomous
