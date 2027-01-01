/-
Rigidity of a motion of diagrams: near a time the incidences do not change.
-/
import Canon.Lemmas.Autonomous.Sweep.Cfg
import Canon.Lemmas.Autonomous.Sweep.Tilt
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Separation.Hausdorff

/-!
# Rigidity of a motion

In a motion of diagrams the ends of the edges, the boxes, the input points and the output points
(the slots) move continuously.  Near a time `t₀` the slots that lie at one point at the time
`t₀` go on lying at one point:

* slots at different points stay at different points, by continuity;
* an edge that arrives at a joint is continued, at the time `t`, by an edge whose source was at
  the joint at the time `t₀`, and there is only one such edge;
* an input or output point is the end of an edge at every time, and at the time `t₀` of only
  one;
* at a box there are, at every time, as many edges as the domain and the codomain of its
  morphism variable have wires, and the edges at the box at the time `t` were at the box at the
  time `t₀`.

So the map that sends the position of every slot at the time `t₀` to its position at the time
`t`, and fixes all other points, is well defined, and it tends to the identity uniformly
(`Diagram.PointsMove.exists_map`).
-/

namespace Autonomous

universe u

open Filter Topology

variable {S : Signature.{u}}

/-- A list whose image under a map is the list of the values of a function is itself the list
of the values of a function. -/
private theorem rigid_exists_ofFn {β γ : Type*} {g : β → γ} {l : List β} {n : ℕ}
    {f : Fin n → γ} (h : l.map g = List.ofFn f) :
    ∃ E : Fin n → β, l = List.ofFn E ∧ ∀ k, g (E k) = f k := by
  have hlen : l.length = n := by simpa using congrArg List.length h
  subst hlen
  refine ⟨l.get, (List.ofFn_get l).symm, fun k => ?_⟩
  have h1 := congrArg (fun l' : List γ => l'[k.1]?) h
  simpa using h1

/-- Two edges of a diagram that join the same two distinct points are equal. -/
private theorem rigid_eq_of_joins (D : Diagram S) {e e' : Edge S.Obj} (he : e ∈ D.edges)
    (he' : e' ∈ D.edges) {p q : ℝ × ℝ} (hpq : p ≠ q) (h : e.Joins p q) (h' : e'.Joins p q) :
    e = e' := by
  by_contra hne
  have hm : ∀ f : Edge S.Obj, f.Joins p q → midpoint ℝ p q ∈ segment ℝ f.src f.tgt := by
    rintro f (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
      exact midpoint_mem_segment p q
    · rw [h1, h2, segment_symm]
      exact midpoint_mem_segment p q
  have hends := (D.planar e he e' he' hne _ (hm e h) (hm e' h')).1
  have hmp : midpoint ℝ p q ≠ p := fun hh => hpq ((midpoint_eq_left_iff ℝ).1 hh)
  have hmq : midpoint ℝ p q ≠ q := fun hh => hpq ((midpoint_eq_right_iff ℝ).1 hh)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hends with h3 | h3
  · exact hmp (h3.symm.trans h1)
  · exact hmq (h3.symm.trans h2)
  · exact hmq (h3.symm.trans h1)
  · exact hmp (h3.symm.trans h2)

/-- The far end of an edge that joins `p` and a point `q ≠ p`. -/
private theorem rigid_far_eq {α : Type u} {e : Edge α} {p q : ℝ × ℝ} (h : e.Joins p q)
    (hq : q ≠ p) [Decidable (e.src = p)] : (if e.src = p then e.tgt else e.src) = q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, h2]
  · rw [if_neg (h1 ▸ hq), h1]

open Classical in
/-- The edges of a fan at a point are as many as its labels. -/
private theorem rigid_card_fan (D : Diagram S) {n : ℕ} {E : Fin n → Edge S.Obj}
    (hE : D.edges = List.ofFn E) {p : ℝ × ℝ} {s : ℝ} {ws : List (S.Obj × ℤ)}
    (h : IsFan D.edges p s ws) :
    (Finset.univ.filter fun k => ∃ q, (E k).Joins p q ∧ 0 < s * (q.1 - p.1)).card =
      ws.length := by
  obtain ⟨l, hl, hpw, hmem, hall⟩ := h
  have hinj : Function.Injective E := List.nodup_ofFn.1 (hE ▸ D.edges_nodup)
  have hin : ∀ k, E k ∈ D.edges := fun k => hE ▸ List.mem_ofFn.2 ⟨k, rfl⟩
  have hnd : l.Nodup := by
    refine hpw.imp ?_
    intro a b hab heq
    subst heq
    simp [cross, mul_comm] at hab
  have hne : ∀ q : ℝ × ℝ, 0 < s * (q.1 - p.1) → q ≠ p := by
    rintro q hq rfl
    simp at hq
  rw [← hl, List.length_map, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun k _ => ((if (E k).src = p then (E k).tgt else (E k).src), (E k).label)) ?_ ?_ ?_
  · intro k hk
    obtain ⟨q, hj, hq⟩ := (Finset.mem_filter.1 hk).2
    rw [rigid_far_eq hj (hne q hq)]
    exact List.mem_toFinset.2 (hall (E k) (hin k) q hj hq)
  · intro k hk k' hk' heq
    obtain ⟨q, hj, hq⟩ := (Finset.mem_filter.1 hk).2
    obtain ⟨q', hj', hq'⟩ := (Finset.mem_filter.1 hk').2
    rw [rigid_far_eq hj (hne q hq), rigid_far_eq hj' (hne q' hq')] at heq
    have hqq : q = q' := congrArg Prod.fst heq
    subst hqq
    exact hinj (rigid_eq_of_joins D (hin k) (hin k') (hne q hq).symm hj hj')
  · intro x hx
    obtain ⟨hq, e, he, hj, hlab⟩ := hmem x (List.mem_toFinset.1 hx)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (hE ▸ he)
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, x.1, hj, hq⟩, ?_⟩
    rw [rigid_far_eq hj (hne x.1 hq), hlab]

open Classical in
/-- The edges that end at a box are as many as the wires of the domain and of the codomain of
its morphism variable. -/
private theorem rigid_card_box (D : Diagram S) {n : ℕ} {E : Fin n → Edge S.Obj}
    (hE : D.edges = List.ofFn E) {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ D.boxes) :
    (Finset.univ.filter fun k => (E k).EndsAt b.1).card =
      (S.dom b.2).wires.length + (S.cod b.2).wires.length := by
  have hin : ∀ k, E k ∈ D.edges := fun k => hE ▸ List.mem_ofFn.2 ⟨k, rfl⟩
  rw [← rigid_card_fan D hE (D.box_dom b hb), ← rigid_card_fan D hE (D.box_cod b hb),
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hk
      have hside := D.box_side b hb (E k) (hin k) hk
      rcases hk with hk | hk
      · rcases lt_or_gt_of_ne hside with h1 | h1
        · exact Or.inr ⟨(E k).tgt, Or.inl ⟨hk, rfl⟩, by rw [← hk]; linarith⟩
        · exact Or.inl ⟨(E k).tgt, Or.inl ⟨hk, rfl⟩, by rw [← hk]; linarith⟩
      · rcases lt_or_gt_of_ne hside with h1 | h1
        · exact Or.inl ⟨(E k).src, Or.inr ⟨rfl, hk⟩, by rw [← hk]; linarith⟩
        · exact Or.inr ⟨(E k).src, Or.inr ⟨rfl, hk⟩, by rw [← hk]; linarith⟩
    · rintro (⟨q, hj, -⟩ | ⟨q, hj, -⟩)
      · rcases hj with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases hj with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
  · rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨q, hj, hq⟩ := (Finset.mem_filter.1 hk).2
    obtain ⟨q', hj', hq'⟩ := (Finset.mem_filter.1 hk').2
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h2] at hq
      rw [← h4] at hq'
      linarith
    · rw [← h3, h1] at hq'
      simp at hq'
    · rw [← h1, h3] at hq
      simp at hq
    · rw [← h1] at hq
      rw [← h3] at hq'
      linarith


/-! ### A diagram with numbered edges, boxes, inputs and outputs -/

/-- The diagram `D` has the edges `E k`, the boxes `(y j, c j)`, the inputs `(hi i, li i)` and
the outputs `(ho i, lo i)`, in this order. -/
private def RigidFrame (D : Diagram S) {n m ni no : ℕ} (E : Fin n → Edge S.Obj)
    (y : Fin m → ℝ × ℝ) (c : Fin m → S.Mor) (hi : Fin ni → ℝ) (li : Fin ni → S.Obj × ℤ)
    (ho : Fin no → ℝ) (lo : Fin no → S.Obj × ℤ) : Prop :=
  D.edges = List.ofFn E ∧ D.boxes = List.ofFn (fun j => (y j, c j)) ∧
    D.ins = List.ofFn (fun i => (hi i, li i)) ∧ D.outs = List.ofFn (fun i => (ho i, lo i))

/-- The positions of the slots of a diagram with numbered edges, boxes, inputs and outputs: the
sources and the targets of the edges, the boxes, the input points and the output points. -/
private def rigidPos (D : Diagram S) {n m ni no : ℕ} (E : Fin n → Edge S.Obj)
    (y : Fin m → ℝ × ℝ) (hi : Fin ni → ℝ) (ho : Fin no → ℝ) :
    (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no → ℝ × ℝ :=
  Sum.elim (Sum.elim (fun k => (E k).src) (fun k => (E k).tgt))
    (Sum.elim y (Sum.elim (fun i => (D.left, hi i)) (fun i => (D.right, ho i))))

/-- The numbered edges are edges of the diagram. -/
private theorem rigid_mem_edges {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) (k : Fin n) : E k ∈ D.edges :=
  hF.1 ▸ List.mem_ofFn.2 ⟨k, rfl⟩

/-- Every edge of the diagram has a number. -/
private theorem rigid_exists_edge {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) {e : Edge S.Obj} (he : e ∈ D.edges) :
    ∃ k, E k = e :=
  List.mem_ofFn.1 (hF.1 ▸ he)

/-- Distinct numbers give distinct edges. -/
private theorem rigid_inj_edges {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) : Function.Injective E :=
  List.nodup_ofFn.1 (hF.1 ▸ D.edges_nodup)

/-- The numbered boxes are boxes of the diagram. -/
private theorem rigid_mem_boxes {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) (j : Fin m) : (y j, c j) ∈ D.boxes :=
  hF.2.1 ▸ List.mem_ofFn.2 ⟨j, rfl⟩

/-- The points of the boxes are the points `y j`. -/
private theorem rigid_box_iff {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) (p : ℝ × ℝ) :
    p ∈ D.boxes.map Prod.fst ↔ ∃ j, y j = p := by
  rw [hF.2.1, List.map_ofFn, List.mem_ofFn]
  rfl

/-- Distinct numbers give distinct boxes. -/
private theorem rigid_inj_boxes {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) : Function.Injective y := by
  have h := D.boxes_nodup
  rw [hF.2.1, List.map_ofFn] at h
  exact List.nodup_ofFn.1 h

/-- The numbered inputs are inputs of the diagram. -/
private theorem rigid_mem_ins {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) (i : Fin ni) : (hi i, li i) ∈ D.ins :=
  hF.2.2.1 ▸ List.mem_ofFn.2 ⟨i, rfl⟩

/-- The numbered outputs are outputs of the diagram. -/
private theorem rigid_mem_outs {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) (i : Fin no) : (ho i, lo i) ∈ D.outs :=
  hF.2.2.2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩

/-- Distinct numbers give inputs at distinct heights. -/
private theorem rigid_inj_ins {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) : Function.Injective hi := by
  have h := D.ins_sorted
  rw [hF.2.2.1, List.pairwise_ofFn] at h
  intro i i' hii
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd hii (ne_of_gt (h h1))
  · exact h1
  · exact absurd hii (ne_of_lt (h h1))

/-- Distinct numbers give outputs at distinct heights. -/
private theorem rigid_inj_outs {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) : Function.Injective ho := by
  have h := D.outs_sorted
  rw [hF.2.2.2, List.pairwise_ofFn] at h
  intro i i' hii
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd hii (ne_of_gt (h h1))
  · exact h1
  · exact absurd hii (ne_of_lt (h h1))

/-- A point of a side is no box. -/
private theorem rigid_not_box_of_side (D : Diagram S) {p : ℝ × ℝ}
    (hp : p.1 = D.left ∨ p.1 = D.right) : p ∉ D.boxes.map Prod.fst := by
  intro hmem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmem
  have := D.box_mem b hb
  rcases hp with hp | hp
  · exact absurd hp (ne_of_gt this.1)
  · exact absurd hp (ne_of_lt this.2.1)

/-- Two ends of edges at one point of a side are the same end of the same edge. -/
private theorem rigid_end_unique {D : Diagram S} {n m ni no : ℕ}
    {E : Fin n → Edge S.Obj} {y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor} {hi : Fin ni → ℝ}
    {li : Fin ni → S.Obj × ℤ} {ho : Fin no → ℝ} {lo : Fin no → S.Obj × ℤ}
    (hF : RigidFrame D E y c hi li ho lo) {s s' : Fin n ⊕ Fin n}
    (h : Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s =
      Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s')
    (hp : (Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s).1 = D.left ∨
      (Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s).1 = D.right) : s = s' := by
  have hside : ∀ q : ℝ × ℝ, (q.1 = D.left ∨ q.1 = D.right) →
      ¬ (D.left < q.1 ∧ q.1 < D.right) := by
    rintro q (hq | hq) ⟨k1, k2⟩
    · exact absurd hq (ne_of_gt k1)
    · exact absurd hq (ne_of_lt k2)
  rcases s with k | k <;> rcases s' with k' | k' <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at h hp
  · exact congrArg Sum.inl (rigid_inj_edges hF (D.src_inj _ (rigid_mem_edges hF k) _
      (rigid_mem_edges hF k') h (rigid_not_box_of_side D hp)))
  · exact absurd (D.joint_mem _ (rigid_mem_edges hF k') _ (rigid_mem_edges hF k) h.symm)
      (hside _ (h ▸ hp))
  · exact absurd (D.joint_mem _ (rigid_mem_edges hF k) _ (rigid_mem_edges hF k') h)
      (hside _ hp)
  · exact congrArg Sum.inr (rigid_inj_edges hF (D.tgt_inj _ (rigid_mem_edges hF k) _
      (rigid_mem_edges hF k') h (rigid_not_box_of_side D hp)))

/-! ### Incidences that persist

Two diagrams `D₀` and `D` with the same numbers of edges, boxes, inputs and outputs and the same
labels; slots that lie at one point in `D` lie at one point in `D₀` (hypothesis `G1`), and the
slots keep to the open strip between the two sides (`G2`, `G3`). -/

/-- An end of an edge that lies at an input point of `D₀` lies at this input point in `D`. -/
private theorem rigid_persist_in {D₀ D : Diagram S} {n m ni no : ℕ}
    {E₀ E : Fin n → Edge S.Obj} {y₀ y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor}
    {hi₀ hi : Fin ni → ℝ} {li : Fin ni → S.Obj × ℤ} {ho₀ ho : Fin no → ℝ}
    {lo : Fin no → S.Obj × ℤ}
    (hF₀ : RigidFrame D₀ E₀ y₀ c hi₀ li ho₀ lo) (hF : RigidFrame D E y c hi li ho lo)
    (G1 : ∀ σ τ, rigidPos D E y hi ho σ = rigidPos D E y hi ho τ →
      rigidPos D₀ E₀ y₀ hi₀ ho₀ σ = rigidPos D₀ E₀ y₀ hi₀ ho₀ τ)
    (s : Fin n ⊕ Fin n) (i : Fin ni)
    (h : Sum.elim (fun k => (E₀ k).src) (fun k => (E₀ k).tgt) s = (D₀.left, hi₀ i)) :
    Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s = (D.left, hi i) := by
  obtain ⟨e, he, hends, -⟩ := D.ins_edge _ (rigid_mem_ins hF i)
  obtain ⟨k', rfl⟩ := rigid_exists_edge hF he
  have key : ∃ s' : Fin n ⊕ Fin n,
      Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s' = (D.left, hi i) := by
    rcases hends with h1 | h1
    · exact ⟨Sum.inl k', h1⟩
    · exact ⟨Sum.inr k', h1⟩
  obtain ⟨s', hs'⟩ := key
  have h0 : Sum.elim (fun k => (E₀ k).src) (fun k => (E₀ k).tgt) s' = (D₀.left, hi₀ i) :=
    G1 (Sum.inl s') (Sum.inr (Sum.inr (Sum.inl i))) hs'
  have hss : s' = s := rigid_end_unique hF₀ (h0.trans h.symm) (Or.inl (by rw [h0]))
  rw [← hss]
  exact hs'

/-- An end of an edge that lies at an output point of `D₀` lies at this output point in `D`. -/
private theorem rigid_persist_out {D₀ D : Diagram S} {n m ni no : ℕ}
    {E₀ E : Fin n → Edge S.Obj} {y₀ y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor}
    {hi₀ hi : Fin ni → ℝ} {li : Fin ni → S.Obj × ℤ} {ho₀ ho : Fin no → ℝ}
    {lo : Fin no → S.Obj × ℤ}
    (hF₀ : RigidFrame D₀ E₀ y₀ c hi₀ li ho₀ lo) (hF : RigidFrame D E y c hi li ho lo)
    (G1 : ∀ σ τ, rigidPos D E y hi ho σ = rigidPos D E y hi ho τ →
      rigidPos D₀ E₀ y₀ hi₀ ho₀ σ = rigidPos D₀ E₀ y₀ hi₀ ho₀ τ)
    (s : Fin n ⊕ Fin n) (i : Fin no)
    (h : Sum.elim (fun k => (E₀ k).src) (fun k => (E₀ k).tgt) s = (D₀.right, ho₀ i)) :
    Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s = (D.right, ho i) := by
  obtain ⟨e, he, hends, -⟩ := D.outs_edge _ (rigid_mem_outs hF i)
  obtain ⟨k', rfl⟩ := rigid_exists_edge hF he
  have key : ∃ s' : Fin n ⊕ Fin n,
      Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s' = (D.right, ho i) := by
    rcases hends with h1 | h1
    · exact ⟨Sum.inl k', h1⟩
    · exact ⟨Sum.inr k', h1⟩
  obtain ⟨s', hs'⟩ := key
  have h0 : Sum.elim (fun k => (E₀ k).src) (fun k => (E₀ k).tgt) s' = (D₀.right, ho₀ i) :=
    G1 (Sum.inl s') (Sum.inr (Sum.inr (Sum.inr i))) hs'
  have hss : s' = s := rigid_end_unique hF₀ (h0.trans h.symm) (Or.inr (by rw [h0]))
  rw [← hss]
  exact hs'

open Classical in
/-- An end of an edge that lies at a box of `D₀` lies at this box in `D`: at a box there are as
many edges in `D` as in `D₀`, and those of `D` are among those of `D₀`. -/
private theorem rigid_persist_box {D₀ D : Diagram S} {n m ni no : ℕ}
    {E₀ E : Fin n → Edge S.Obj} {y₀ y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor}
    {hi₀ hi : Fin ni → ℝ} {li : Fin ni → S.Obj × ℤ} {ho₀ ho : Fin no → ℝ}
    {lo : Fin no → S.Obj × ℤ}
    (hF₀ : RigidFrame D₀ E₀ y₀ c hi₀ li ho₀ lo) (hF : RigidFrame D E y c hi li ho lo)
    (G1 : ∀ σ τ, rigidPos D E y hi ho σ = rigidPos D E y hi ho τ →
      rigidPos D₀ E₀ y₀ hi₀ ho₀ σ = rigidPos D₀ E₀ y₀ hi₀ ho₀ τ)
    (s : Fin n ⊕ Fin n) (j : Fin m)
    (h : Sum.elim (fun k => (E₀ k).src) (fun k => (E₀ k).tgt) s = y₀ j) :
    Sum.elim (fun k => (E k).src) (fun k => (E k).tgt) s = y j := by
  have hsub : (Finset.univ.filter fun k => (E k).EndsAt (y j)) ⊆
      Finset.univ.filter fun k => (E₀ k).EndsAt (y₀ j) := by
    intro k hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
    rcases (Finset.mem_filter.1 hk).2 with h1 | h1
    · exact Or.inl (G1 (Sum.inl (Sum.inl k)) (Sum.inr (Sum.inl j)) h1)
    · exact Or.inr (G1 (Sum.inl (Sum.inr k)) (Sum.inr (Sum.inl j)) h1)
  have hcard : (Finset.univ.filter fun k => (E₀ k).EndsAt (y₀ j)).card ≤
      (Finset.univ.filter fun k => (E k).EndsAt (y j)).card := by
    rw [rigid_card_box D₀ hF₀.1 (rigid_mem_boxes hF₀ j),
      rigid_card_box D hF.1 (rigid_mem_boxes hF j)]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hne : ∀ k, (E₀ k).src ≠ (E₀ k).tgt := fun k => D₀.edge_ne _ (rigid_mem_edges hF₀ k)
  rcases s with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
  · have hk : k ∈ Finset.univ.filter fun k => (E k).EndsAt (y j) :=
      heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, Or.inl h⟩
    rcases (Finset.mem_filter.1 hk).2 with h1 | h1
    · exact h1
    · have h2 : (E₀ k).tgt = y₀ j := G1 (Sum.inl (Sum.inr k)) (Sum.inr (Sum.inl j)) h1
      exact absurd (h.trans h2.symm) (hne k)
  · have hk : k ∈ Finset.univ.filter fun k => (E k).EndsAt (y j) :=
      heq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, Or.inr h⟩
    rcases (Finset.mem_filter.1 hk).2 with h1 | h1
    · have h2 : (E₀ k).src = y₀ j := G1 (Sum.inl (Sum.inl k)) (Sum.inr (Sum.inl j)) h1
      exact absurd (h2.trans h.symm) (hne k)
    · exact h1

/-- A joint of `D₀` strictly between the sides, at no box, is a joint of `D`: the edge that
arrives there is continued in `D` by the same edge as in `D₀`. -/
private theorem rigid_persist_joint {D₀ D : Diagram S} {n m ni no : ℕ}
    {E₀ E : Fin n → Edge S.Obj} {y₀ y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor}
    {hi₀ hi : Fin ni → ℝ} {li : Fin ni → S.Obj × ℤ} {ho₀ ho : Fin no → ℝ}
    {lo : Fin no → S.Obj × ℤ}
    (hF₀ : RigidFrame D₀ E₀ y₀ c hi₀ li ho₀ lo) (hF : RigidFrame D E y c hi li ho lo)
    (G1 : ∀ σ τ, rigidPos D E y hi ho σ = rigidPos D E y hi ho τ →
      rigidPos D₀ E₀ y₀ hi₀ ho₀ σ = rigidPos D₀ E₀ y₀ hi₀ ho₀ τ)
    (G2 : ∀ σ, D₀.left < (rigidPos D₀ E₀ y₀ hi₀ ho₀ σ).1 → D.left < (rigidPos D E y hi ho σ).1)
    (G3 : ∀ σ, (rigidPos D₀ E₀ y₀ hi₀ ho₀ σ).1 < D₀.right →
      (rigidPos D E y hi ho σ).1 < D.right)
    (k l : Fin n) (h : (E₀ k).tgt = (E₀ l).src) (hl : D₀.left < (E₀ k).tgt.1)
    (hr : (E₀ k).tgt.1 < D₀.right) (hb : ∀ j, y₀ j ≠ (E₀ k).tgt) : (E k).tgt = (E l).src := by
  have h1 : D.left < (E k).tgt.1 := G2 (Sum.inl (Sum.inr k)) hl
  have h2 : (E k).tgt.1 < D.right := G3 (Sum.inl (Sum.inr k)) hr
  have h3 : (E k).tgt ∉ D.boxes.map Prod.fst := by
    rw [rigid_box_iff hF]
    rintro ⟨j, hj⟩
    exact hb j (G1 (Sum.inr (Sum.inl j)) (Sum.inl (Sum.inr k)) hj)
  obtain ⟨e', he', hsrc, -⟩ := D.joint_tgt _ (rigid_mem_edges hF k) h1 h2 h3
  obtain ⟨l', rfl⟩ := rigid_exists_edge hF he'
  have h4 : (E₀ l').src = (E₀ k).tgt := G1 (Sum.inl (Sum.inl l')) (Sum.inl (Sum.inr k)) hsrc
  have h5 : (E₀ l').src ∉ D₀.boxes.map Prod.fst := by
    rw [rigid_box_iff hF₀, h4]
    rintro ⟨j, hj⟩
    exact hb j hj
  have h6 : l' = l := rigid_inj_edges hF₀ (D₀.src_inj _ (rigid_mem_edges hF₀ l') _
    (rigid_mem_edges hF₀ l) (h4.trans h) h5)
  rw [← h6]
  exact hsrc.symm

/-- Slots that lie at one point in `D₀` lie at one point in `D`. -/
private theorem rigid_persist {D₀ D : Diagram S} {n m ni no : ℕ}
    {E₀ E : Fin n → Edge S.Obj} {y₀ y : Fin m → ℝ × ℝ} {c : Fin m → S.Mor}
    {hi₀ hi : Fin ni → ℝ} {li : Fin ni → S.Obj × ℤ} {ho₀ ho : Fin no → ℝ}
    {lo : Fin no → S.Obj × ℤ}
    (hF₀ : RigidFrame D₀ E₀ y₀ c hi₀ li ho₀ lo) (hF : RigidFrame D E y c hi li ho lo)
    (G1 : ∀ σ τ, rigidPos D E y hi ho σ = rigidPos D E y hi ho τ →
      rigidPos D₀ E₀ y₀ hi₀ ho₀ σ = rigidPos D₀ E₀ y₀ hi₀ ho₀ τ)
    (G2 : ∀ σ, D₀.left < (rigidPos D₀ E₀ y₀ hi₀ ho₀ σ).1 → D.left < (rigidPos D E y hi ho σ).1)
    (G3 : ∀ σ, (rigidPos D₀ E₀ y₀ hi₀ ho₀ σ).1 < D₀.right →
      (rigidPos D E y hi ho σ).1 < D.right)
    (σ τ : (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no)
    (h : rigidPos D₀ E₀ y₀ hi₀ ho₀ σ = rigidPos D₀ E₀ y₀ hi₀ ho₀ τ) :
    rigidPos D E y hi ho σ = rigidPos D E y hi ho τ := by
  have hboxin : ∀ j, D₀.left < (y₀ j).1 ∧ (y₀ j).1 < D₀.right := fun j =>
    ⟨(D₀.box_mem _ (rigid_mem_boxes hF₀ j)).1, (D₀.box_mem _ (rigid_mem_boxes hF₀ j)).2.1⟩
  have hlr := D₀.left_lt_right
  -- the slots at a box
  have cbox : ∀ (j : Fin m) (ρ : (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no),
      rigidPos D₀ E₀ y₀ hi₀ ho₀ ρ = y₀ j → rigidPos D E y hi ho ρ = y j := by
    rintro j (s | j' | i | i) hρ
    · exact rigid_persist_box hF₀ hF G1 s j hρ
    · have hjj : j' = j := rigid_inj_boxes hF₀ hρ
      rw [hjj]
      rfl
    · have h1 : D₀.left = (y₀ j).1 := congrArg Prod.fst hρ
      exact absurd h1 (ne_of_lt (hboxin j).1)
    · have h1 : D₀.right = (y₀ j).1 := congrArg Prod.fst hρ
      exact absurd h1 (ne_of_gt (hboxin j).2)
  -- the slots at an input point
  have cin : ∀ (i : Fin ni) (ρ : (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no),
      rigidPos D₀ E₀ y₀ hi₀ ho₀ ρ = (D₀.left, hi₀ i) → rigidPos D E y hi ho ρ = (D.left, hi i) := by
    rintro i (s | j | i' | i') hρ
    · exact rigid_persist_in hF₀ hF G1 s i hρ
    · have h1 : (y₀ j).1 = D₀.left := congrArg Prod.fst hρ
      exact absurd h1 (ne_of_gt (hboxin j).1)
    · have hii : i' = i := rigid_inj_ins hF₀ (congrArg Prod.snd hρ)
      rw [hii]
      rfl
    · have h1 : D₀.right = D₀.left := congrArg Prod.fst hρ
      exact absurd h1 (ne_of_gt hlr)
  -- the slots at an output point
  have cout : ∀ (i : Fin no) (ρ : (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no),
      rigidPos D₀ E₀ y₀ hi₀ ho₀ ρ = (D₀.right, ho₀ i) →
        rigidPos D E y hi ho ρ = (D.right, ho i) := by
    rintro i (s | j | i' | i') hρ
    · exact rigid_persist_out hF₀ hF G1 s i hρ
    · have h1 : (y₀ j).1 = D₀.right := congrArg Prod.fst hρ
      exact absurd h1 (ne_of_lt (hboxin j).2)
    · have h1 : D₀.left = D₀.right := congrArg Prod.fst hρ
      exact absurd h1 (ne_of_lt hlr)
    · have hii : i' = i := rigid_inj_outs hF₀ (congrArg Prod.snd hρ)
      rw [hii]
      rfl
  by_cases hb : ∃ j, y₀ j = rigidPos D₀ E₀ y₀ hi₀ ho₀ σ
  · obtain ⟨j, hj⟩ := hb
    rw [cbox j σ hj.symm, cbox j τ (h.symm.trans hj.symm)]
  by_cases hin : ∃ i, (D₀.left, hi₀ i) = rigidPos D₀ E₀ y₀ hi₀ ho₀ σ
  · obtain ⟨i, hi'⟩ := hin
    rw [cin i σ hi'.symm, cin i τ (h.symm.trans hi'.symm)]
  by_cases hout : ∃ i, (D₀.right, ho₀ i) = rigidPos D₀ E₀ y₀ hi₀ ho₀ σ
  · obtain ⟨i, hi'⟩ := hout
    rw [cout i σ hi'.symm, cout i τ (h.symm.trans hi'.symm)]
  -- the remaining slots are ends of edges at a joint
  have hends : ∀ ρ : (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no,
      rigidPos D₀ E₀ y₀ hi₀ ho₀ ρ = rigidPos D₀ E₀ y₀ hi₀ ho₀ σ → ∃ s, ρ = Sum.inl s := by
    rintro (s | j | i | i) hρ
    · exact ⟨s, rfl⟩
    · exact absurd ⟨j, hρ⟩ hb
    · exact absurd ⟨i, hρ⟩ hin
    · exact absurd ⟨i, hρ⟩ hout
  obtain ⟨s, rfl⟩ := hends σ rfl
  obtain ⟨s', rfl⟩ := hends τ h.symm
  -- the point is strictly between the sides
  have hmem : ∀ (k : Fin n) (p : ℝ × ℝ), (E₀ k).EndsAt p →
      p = rigidPos D₀ E₀ y₀ hi₀ ho₀ (Sum.inl s) → D₀.left < p.1 ∧ p.1 < D₀.right := by
    intro k p hp hps
    have h1 := D₀.edge_mem _ (rigid_mem_edges hF₀ k) p hp
    refine ⟨lt_of_le_of_ne h1.1 fun h2 => ?_, lt_of_le_of_ne h1.2.1 fun h2 => ?_⟩
    · have h3 := (D₀.edge_ins _ (rigid_mem_edges hF₀ k) p hp h2.symm).1
      rw [hF₀.2.2.1] at h3
      obtain ⟨i, hi'⟩ := List.mem_ofFn.1 h3
      exact hin ⟨i, hps ▸ Prod.ext h2 (congrArg Prod.fst hi')⟩
    · have h3 := (D₀.edge_outs _ (rigid_mem_edges hF₀ k) p hp h2).1
      rw [hF₀.2.2.2] at h3
      obtain ⟨i, hi'⟩ := List.mem_ofFn.1 h3
      exact hout ⟨i, hps ▸ Prod.ext h2.symm (congrArg Prod.fst hi')⟩
  have hnb : ∀ p : ℝ × ℝ, p = rigidPos D₀ E₀ y₀ hi₀ ho₀ (Sum.inl s) →
      p ∉ D₀.boxes.map Prod.fst := by
    intro p hps hmemb
    obtain ⟨j, hj⟩ := (rigid_box_iff hF₀ p).1 hmemb
    exact hb ⟨j, hj.trans hps⟩
  rcases s with k | k <;> rcases s' with k' | k'
  · have hkk : k = k' := rigid_inj_edges hF₀ (D₀.src_inj _ (rigid_mem_edges hF₀ k) _
      (rigid_mem_edges hF₀ k') h (hnb _ rfl))
    rw [hkk]
  · have h1 : (E₀ k').tgt = (E₀ k).src := h.symm
    have h2 := hmem k' _ (Or.inr rfl) h1
    exact (rigid_persist_joint hF₀ hF G1 G2 G3 k' k h1 h2.1 h2.2
      fun j hj => hb ⟨j, hj.trans h1⟩).symm
  · have h1 : (E₀ k).tgt = (E₀ k').src := h
    have h2 := hmem k _ (Or.inr rfl) rfl
    exact rigid_persist_joint hF₀ hF G1 G2 G3 k k' h1 h2.1 h2.2 fun j hj => hb ⟨j, hj⟩
  · have hkk : k = k' := rigid_inj_edges hF₀ (D₀.tgt_inj _ (rigid_mem_edges hF₀ k) _
      (rigid_mem_edges hF₀ k') h (hnb _ rfl))
    rw [hkk]

/-! ### The motion -/

/-- The points of a family of diagrams `γ t`, for `t ∈ [0, 1]`, move continuously: the sides, the
ends of the edges, the boxes and the input and output points depend continuously on `t`, and the
object variables and the other labels do not change.  Nothing is said about the winding numbers
of the edges. -/
def Diagram.PointsMove (γ : ℝ → Diagram S) : Prop :=
  ContinuousOn (fun t => (γ t).left) (Set.Icc 0 1) ∧
  ContinuousOn (fun t => (γ t).right) (Set.Icc 0 1) ∧
  ContinuousOn (fun t => (γ t).bottom) (Set.Icc 0 1) ∧
  ContinuousOn (fun t => (γ t).top) (Set.Icc 0 1) ∧
  ContinuousFamily (fun t => (γ t).edges.map fun e => ((e.src, e.tgt), e.obj)) ∧
  ContinuousFamily (fun t => (γ t).boxes) ∧
  ContinuousFamily (fun t => (γ t).ins) ∧
  ContinuousFamily (fun t => (γ t).outs)

/-- The points of a motion move continuously. -/
theorem Diagram.IsMotion.pointsMove {γ : ℝ → Diagram S} (hγ : Diagram.IsMotion γ) :
    Diagram.PointsMove γ :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, hγ.2.2.2.2.1, hγ.2.2.2.2.2.1, hγ.2.2.2.2.2.2.1,
    hγ.2.2.2.2.2.2.2.1⟩

/-- Rigidity of a motion: near a time `t₀` the diagram at the time `t` is obtained from the
diagram at the time `t₀` by moving its points, up to the winding numbers of the edges, by a map
of the plane that tends to the identity uniformly as `t` tends to `t₀`.  The map sends the
position at the time `t₀` of every end of an edge, box, input point and output point to its
position at the time `t`; this is possible because near `t₀` points that coincide at the time
`t₀` go on coinciding. -/
theorem Diagram.PointsMove.exists_map {γ : ℝ → Diagram S} (hγ : Diagram.PointsMove γ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ × ℝ → ℝ × ℝ, Tendsto φ (𝓝[Set.Icc 0 1] t₀) nearId ∧
      ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ((γ t₀).cfg.map (φ t)).SameShape (γ t).cfg := by
  obtain ⟨hL, hR, -, -, ⟨n, x, b, hx, hxe⟩, ⟨m, y, c, hy, hye⟩, ⟨ni, hi, li, hhi, hie⟩,
    ⟨no, ho, lo, hho, hoe⟩⟩ := hγ
  -- the positions of the slots
  let P : ℝ → (Fin n ⊕ Fin n) ⊕ Fin m ⊕ Fin ni ⊕ Fin no → ℝ × ℝ := fun t =>
    Sum.elim (Sum.elim (fun k => (x t k).1) (fun k => (x t k).2))
      (Sum.elim (y t) (Sum.elim (fun i => ((γ t).left, hi t i)) (fun i => ((γ t).right, ho t i))))
  have hP : ∀ σ, ContinuousOn (fun t => P t σ) (Set.Icc 0 1) := by
    rintro ((k | k) | j | i | i)
    · exact continuous_fst.comp_continuousOn (hx k)
    · exact continuous_snd.comp_continuousOn (hx k)
    · exact hy j
    · exact hL.prodMk (hhi i)
    · exact hR.prodMk (hho i)
  have hPt : ∀ σ, Tendsto (fun t => P t σ) (𝓝[Set.Icc 0 1] t₀) (𝓝 (P t₀ σ)) :=
    fun σ => hP σ t₀ ht₀
  -- the diagrams of the motion with numbered edges
  have hframe : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ E : Fin n → Edge S.Obj,
      RigidFrame (γ t) E (y t) c (hi t) li (ho t) lo ∧
        rigidPos (γ t) E (y t) (hi t) (ho t) = P t ∧ ∀ k, (E k).obj = b k := by
    intro t ht
    obtain ⟨E, hE, hEx⟩ := rigid_exists_ofFn (hxe t ht)
    refine ⟨E, ⟨hE, hye t ht, hie t ht, hoe t ht⟩, ?_, fun k => congrArg Prod.snd (hEx k)⟩
    have h1 : ∀ k, (E k).src = (x t k).1 := fun k => congrArg (fun z => z.1.1) (hEx k)
    have h2 : ∀ k, (E k).tgt = (x t k).2 := fun k => congrArg (fun z => z.1.2) (hEx k)
    funext σ
    rcases σ with (k | k) | j | i | i
    · exact h1 k
    · exact h2 k
    · rfl
    · rfl
    · rfl
  classical
  let φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => if h : ∃ σ, P t₀ σ = p then P t h.choose else p
  refine ⟨φ, ?_, ?_⟩
  · rw [nearId]
    refine tendsto_iInf.2 fun ε => tendsto_iInf.2 fun hε => tendsto_principal.2 ?_
    have hε' : (0 : ℝ) < ε := hε
    have h1 : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ∀ σ, dist (P t σ) (P t₀ σ) < ε := by
      rw [eventually_all]
      intro σ
      exact (hPt σ).eventually (Metric.ball_mem_nhds _ hε')
    filter_upwards [h1] with t ht p
    by_cases h : ∃ σ, P t₀ σ = p
    · have h2 := ht h.choose
      rw [h.choose_spec] at h2
      simpa only [φ, dif_pos h] using h2
    · simpa only [φ, dif_neg h, dist_self] using hε'
  · have hG1 : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ∀ σ τ, P t σ = P t τ → P t₀ σ = P t₀ τ := by
      rw [eventually_all]
      intro σ
      rw [eventually_all]
      intro τ
      by_cases hστ : P t₀ σ = P t₀ τ
      · exact Eventually.of_forall fun _ _ => hστ
      · have h1 := ((hPt σ).prodMk_nhds (hPt τ)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hστ)
        exact h1.mono fun t ht h => absurd h ht
    have hG2 : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ∀ σ, (γ t₀).left < (P t₀ σ).1 →
        (γ t).left < (P t σ).1 := by
      rw [eventually_all]
      intro σ
      by_cases h : (γ t₀).left < (P t₀ σ).1
      · have h1 : Tendsto (fun t => (γ t).left) (𝓝[Set.Icc 0 1] t₀) (𝓝 (γ t₀).left) :=
          hL t₀ ht₀
        have h2 : Tendsto (fun t => (P t σ).1) (𝓝[Set.Icc 0 1] t₀) (𝓝 (P t₀ σ).1) :=
          (continuous_fst.tendsto _).comp (hPt σ)
        exact (h1.eventually_lt h2 h).mono fun t ht _ => ht
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have hG3 : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ∀ σ, (P t₀ σ).1 < (γ t₀).right →
        (P t σ).1 < (γ t).right := by
      rw [eventually_all]
      intro σ
      by_cases h : (P t₀ σ).1 < (γ t₀).right
      · have h1 : Tendsto (fun t => (γ t).right) (𝓝[Set.Icc 0 1] t₀) (𝓝 (γ t₀).right) :=
          hR t₀ ht₀
        have h2 : Tendsto (fun t => (P t σ).1) (𝓝[Set.Icc 0 1] t₀) (𝓝 (P t₀ σ).1) :=
          (continuous_fst.tendsto _).comp (hPt σ)
        exact (h2.eventually_lt h1 h).mono fun t ht _ => ht
      · exact Eventually.of_forall fun _ h' => absurd h' h
    filter_upwards [hG1, hG2, hG3, self_mem_nhdsWithin] with t h1 h2 h3 ht
    obtain ⟨E₀, hF₀, hP₀, hb₀⟩ := hframe t₀ ht₀
    obtain ⟨E, hF, hPE, hb⟩ := hframe t ht
    have hpers : ∀ σ τ, P t₀ σ = P t₀ τ → P t σ = P t τ := by
      intro σ τ hστ
      have h4 := rigid_persist hF₀ hF (by rw [hPE, hP₀]; exact h1) (by rw [hPE, hP₀]; exact h2)
        (by rw [hPE, hP₀]; exact h3) σ τ (by rw [hP₀]; exact hστ)
      rw [hPE] at h4
      exact h4
    have key : ∀ σ, φ t (P t₀ σ) = P t σ := by
      intro σ
      have h : ∃ τ, P t₀ τ = P t₀ σ := ⟨σ, rfl⟩
      simp only [φ, dif_pos h]
      exact hpers _ _ h.choose_spec
    have hs₀ : ∀ k, (E₀ k).src = P t₀ (Sum.inl (Sum.inl k)) := fun k =>
      congrFun hP₀ (Sum.inl (Sum.inl k))
    have ht₀' : ∀ k, (E₀ k).tgt = P t₀ (Sum.inl (Sum.inr k)) := fun k =>
      congrFun hP₀ (Sum.inl (Sum.inr k))
    have hs : ∀ k, (E k).src = P t (Sum.inl (Sum.inl k)) := fun k =>
      congrFun hPE (Sum.inl (Sum.inl k))
    have ht' : ∀ k, (E k).tgt = P t (Sum.inl (Sum.inr k)) := fun k =>
      congrFun hPE (Sum.inl (Sum.inr k))
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((γ t₀).edges.map (Edge.map (φ t))).map Edge.shape = (γ t).edges.map Edge.shape
      rw [hF₀.1, hF.1, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      refine congrArg List.ofFn (funext fun k => ?_)
      show (φ t (E₀ k).src, φ t (E₀ k).tgt, (E₀ k).obj) = ((E k).src, (E k).tgt, (E k).obj)
      rw [hs₀, ht₀', key, key, hs, ht', hb₀, hb]
    · show (γ t₀).boxes.map (Prod.map (φ t) id) = (γ t).boxes
      rw [hF₀.2.1, hF.2.1, List.map_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      show (φ t (P t₀ (Sum.inr (Sum.inl j))), c j) = (P t (Sum.inr (Sum.inl j)), c j)
      rw [key]
    · show ((γ t₀).ins.map fun x => (((γ t₀).left, x.1), x.2)).map (Prod.map (φ t) id) =
        (γ t).ins.map fun x => (((γ t).left, x.1), x.2)
      rw [hF₀.2.2.1, hF.2.2.1, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      refine congrArg List.ofFn (funext fun i => ?_)
      show (φ t (P t₀ (Sum.inr (Sum.inr (Sum.inl i)))), li i) =
        (P t (Sum.inr (Sum.inr (Sum.inl i))), li i)
      rw [key]
    · show ((γ t₀).outs.map fun x => (((γ t₀).right, x.1), x.2)).map (Prod.map (φ t) id) =
        (γ t).outs.map fun x => (((γ t).right, x.1), x.2)
      rw [hF₀.2.2.2, hF.2.2.2, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      refine congrArg List.ofFn (funext fun i => ?_)
      show (φ t (P t₀ (Sum.inr (Sum.inr (Sum.inr i)))), lo i) =
        (P t (Sum.inr (Sum.inr (Sum.inr i))), lo i)
      rw [key]

end Autonomous
