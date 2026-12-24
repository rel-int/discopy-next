/-
Uniqueness of the winding numbers of a valid configuration.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.Autonomous.Sweep.Tilt
import Canon.Lemmas.Autonomous.Sweep.Arcs
import Canon.Lemmas.Autonomous.Sweep.Retilt
import Canon.Lemmas.Autonomous.Sweep.Static

/-!
# Uniqueness of the winding numbers

Two valid configurations with the same edges, boxes, inputs and outputs, up to the winding
numbers of the edges, have the same winding numbers.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

variable {S : Signature.{u}}

/-! ### Directions -/

/-- A vector and its opposite do not both run forward. -/
private theorem unique_not_fwd_neg {δ : ℝ} {v : ℝ × ℝ} (h : Fwd δ v) : ¬ Fwd δ (-v) := by
  intro h'
  have e : lev δ (-v) = -lev δ v := by simp [lev]; ring
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h3, h4⟩
  · rw [e] at h'; linarith
  · rw [e] at h3; linarith
  · rw [e] at h'; linarith
  · simp at h4; linarith

/-- A piece of wire whose direction agrees with a winding number is not a point. -/
private theorem unique_ne_of_runsAt {δ : ℝ} {p q : ℝ × ℝ} {n : ℤ} (h : RunsAt δ (q - p) n) :
    p ≠ q := by
  rintro rfl
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [Fwd, lev] at h

/-- The parity of the winding number of a piece of wire is determined by its direction. -/
private theorem unique_even_iff {δ : ℝ} {v : ℝ × ℝ} {n m : ℤ} (h : RunsAt δ v n)
    (h' : RunsAt δ v m) : Even n ↔ Even m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact iff_of_true h1 h3
  · exact (unique_not_fwd_neg h2 h4).elim
  · exact (unique_not_fwd_neg h4 h2).elim
  · exact iff_of_false (Int.not_even_iff_odd.2 h1) (Int.not_even_iff_odd.2 h3)

/-- The change of the winding number at a joint is determined by the two directions. -/
private theorem unique_turn {δ : ℝ} {u v : ℝ × ℝ} {n m n' m' : ℤ} (hu : RunsAt δ u n)
    (hu' : RunsAt δ u n') (hv : RunsAt δ v m) (hv' : RunsAt δ v m') (ht : Turn u n v m)
    (ht' : Turn u n' v m') : m - n = m' - n' := by
  have p1 := unique_even_iff hu hu'
  have p2 := unique_even_iff hv hv'
  rw [Int.even_iff, Int.even_iff] at p1 p2
  rcases ht with rfl | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rcases ht' with rfl | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ <;>
    first
      | omega
      | (exfalso; linarith)

/-! ### Edges of the same shape -/

/-- Two edges of the same shape have the same ends and the same object variable. -/
private theorem unique_shape {α : Type u} {e e' : Edge α} (h : e.shape = e'.shape) :
    e.src = e'.src ∧ e.tgt = e'.tgt ∧ e.obj = e'.obj := by
  simpa [Edge.shape, Prod.ext_iff] using h

/-- An edge of a list has a partner of the same shape in a list with the same shapes. -/
private theorem unique_partner {α : Type u} {es es' : List (Edge α)}
    (h : es.map Edge.shape = es'.map Edge.shape) {e : Edge α} (he : e ∈ es) :
    ∃ e' ∈ es', e.shape = e'.shape := by
  have h1 : e.shape ∈ es'.map Edge.shape := h ▸ List.mem_map_of_mem he
  obtain ⟨e', he', h2⟩ := List.mem_map.1 h1
  exact ⟨e', he', h2.symm⟩

/-- An edge that ends at a point joins it to its other end. -/
private theorem unique_exists_joins {α : Type u} {e : Edge α} {p : ℝ × ℝ} (h : e.EndsAt p) :
    ∃ q, e.Joins p q := by
  rcases h with h | h
  · exact ⟨e.tgt, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨e.src, Or.inr ⟨rfl, h⟩⟩

/-- A list of pairs is determined by the lists of its first and of its second components. -/
private theorem unique_list_ext {α β : Type*} : ∀ {l l' : List (α × β)},
    l.map Prod.fst = l'.map Prod.fst → l.map Prod.snd = l'.map Prod.snd → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h'
    rw [unique_list_ext h.2 h'.2, Prod.ext h.1 h'.1]

/-- In two fans at the same point and on the same side with the same labels, over lists of
edges of the same shapes, edges of the same shape carry the same winding number. -/
private theorem unique_fan {δ : ℝ} {ν ν' : Edge S.Obj → ℤ} {es es' : List (Edge S.Obj)}
    {p : ℝ × ℝ} {s : ℝ} {ws : List (S.Obj × ℤ)}
    (hsh : es.map Edge.shape = es'.map Edge.shape) (hF : IsFanAt δ ν es p s ws)
    (hF' : IsFanAt δ ν' es' p s ws) {e e' : Edge S.Obj} (he : e ∈ es) (he' : e' ∈ es')
    (hee : e.shape = e'.shape) {q : ℝ × ℝ} (hj : e.Joins p q) (hq : 0 < s * lev δ (q - p)) :
    ν e = ν' e' := by
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := hF
  obtain ⟨l', hl1', hl2', hl3', hl4'⟩ := hF'
  have hirr : Std.Irrefl (fun a b : ℝ × ℝ => s * cross (a - p) (b - p) < 0) :=
    ⟨fun a h => by simp [cross, mul_comm] at h⟩
  have hanti : Std.Antisymm (fun a b : ℝ × ℝ => s * cross (a - p) (b - p) < 0) :=
    ⟨fun a b hab hba => by
      have : cross (b - p) (a - p) = -cross (a - p) (b - p) := by simp [cross]; ring
      rw [this] at hba
      nlinarith⟩
  have P1 : (l.map Prod.fst).Pairwise (fun a b : ℝ × ℝ => s * cross (a - p) (b - p) < 0) :=
    List.pairwise_map.2 hl2
  have P1' : (l'.map Prod.fst).Pairwise (fun a b : ℝ × ℝ => s * cross (a - p) (b - p) < 0) :=
    List.pairwise_map.2 hl2'
  have hm : ∀ a, a ∈ l.map Prod.fst ↔ a ∈ l'.map Prod.fst := by
    intro a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hpos, f, hf, hfj, -⟩ := hl3 x hx
      obtain ⟨f', hf', hff⟩ := unique_partner hsh hf
      obtain ⟨h1, h2, -⟩ := unique_shape hff
      have hfj' : f'.Joins p x.1 := by
        unfold Edge.Joins at hfj ⊢
        rwa [← h1, ← h2]
      exact List.mem_map.2 ⟨_, hl4' f' hf' x.1 hfj' hpos, rfl⟩
    · intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hpos, f, hf, hfj, -⟩ := hl3' x hx
      obtain ⟨f', hf', hff⟩ := unique_partner hsh.symm hf
      obtain ⟨h1, h2, -⟩ := unique_shape hff
      have hfj' : f'.Joins p x.1 := by
        unfold Edge.Joins at hfj ⊢
        rwa [← h1, ← h2]
      exact List.mem_map.2 ⟨_, hl4 f' hf' x.1 hfj' hpos, rfl⟩
  have E1 : l.map Prod.fst = l'.map Prod.fst := P1.eq_of_mem_iff P1' hm
  have E2 : l = l' := unique_list_ext E1 (hl1.trans hl1'.symm)
  have hnd : (l.map Prod.fst).Nodup := by
    refine List.Pairwise.imp ?_ P1
    intro a b hab hne
    subst hne
    exact hirr.irrefl a hab
  obtain ⟨h1, h2, h3⟩ := unique_shape hee
  have hj' : e'.Joins p q := by
    unfold Edge.Joins at hj ⊢
    rwa [← h1, ← h2]
  have m1 := hl4 e he q hj hq
  have m2 := hl4' e' he' q hj' hq
  rw [← E2] at m2
  have := List.inj_on_of_nodup_map hnd m1 m2 rfl
  simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2

/-! ### Two numberings of one shape -/

section Pair

variable {C C' : Cfg S} {δ : ℝ} {ν ν' : Edge S.Obj → ℤ}

/-- The input points of a valid configuration are distinct. -/
private theorem unique_ins_nodup (h : C.Valid δ ν) : (C.ins.map Prod.fst).Nodup := by
  refine List.pairwise_map.2 (h.ins_order.imp_of_mem ?_)
  intro a b ha hb hab heq
  obtain ⟨e, he, hend, -⟩ := h.ins_edge a ha
  obtain ⟨f, hf, hend', -⟩ := h.ins_edge b hb
  obtain ⟨a', ha'⟩ := unique_exists_joins hend
  obtain ⟨b', hb'⟩ := unique_exists_joins hend'
  have := (hab a' b' ⟨e, he, ha'⟩ ⟨f, hf, hb'⟩).1
  simp [heq, cross] at this

/-- The output points of a valid configuration are distinct. -/
private theorem unique_outs_nodup (h : C.Valid δ ν) : (C.outs.map Prod.fst).Nodup := by
  refine List.pairwise_map.2 (h.outs_order.imp_of_mem ?_)
  intro a b ha hb hab heq
  obtain ⟨e, he, hend, -⟩ := h.outs_edge a ha
  obtain ⟨f, hf, hend', -⟩ := h.outs_edge b hb
  obtain ⟨a', ha'⟩ := unique_exists_joins hend
  obtain ⟨b', hb'⟩ := unique_exists_joins hend'
  have := (hab a' b' ⟨e, he, ha'⟩ ⟨f, hf, hb'⟩).1
  simp [heq, cross, mul_comm] at this

/-- Edges of the same shape that end at an input point carry the same winding number. -/
private theorem unique_at_in (h : C.Valid δ ν) (h' : C'.Valid δ ν') (hs : C.SameShape C')
    {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C'.edges) (hee : e.shape = e'.shape)
    {p : ℝ × ℝ} (hend : e.EndsAt p) (hp : C.IsIn p) : ν e = ν' e' := by
  obtain ⟨h1, h2, h3⟩ := unique_shape hee
  have hend' : e'.EndsAt p := by
    unfold Edge.EndsAt at hend ⊢
    rwa [← h1, ← h2]
  have hp' : C'.IsIn p := by
    unfold Cfg.IsIn at hp ⊢
    rwa [← hs.2.2.1]
  have m1 := h.edge_ins e he p hend hp
  have m2 := h'.edge_ins e' he' p hend' hp'
  rw [← hs.2.2.1] at m2
  have := List.inj_on_of_nodup_map (unique_ins_nodup h) m1 m2 rfl
  simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2

/-- Edges of the same shape that end at an output point carry the same winding number. -/
private theorem unique_at_out (h : C.Valid δ ν) (h' : C'.Valid δ ν') (hs : C.SameShape C')
    {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C'.edges) (hee : e.shape = e'.shape)
    {p : ℝ × ℝ} (hend : e.EndsAt p) (hp : C.IsOut p) : ν e = ν' e' := by
  obtain ⟨h1, h2, h3⟩ := unique_shape hee
  have hend' : e'.EndsAt p := by
    unfold Edge.EndsAt at hend ⊢
    rwa [← h1, ← h2]
  have hp' : C'.IsOut p := by
    unfold Cfg.IsOut at hp ⊢
    rwa [← hs.2.2.2]
  have m1 := h.edge_outs e he p hend hp
  have m2 := h'.edge_outs e' he' p hend' hp'
  rw [← hs.2.2.2] at m2
  have := List.inj_on_of_nodup_map (unique_outs_nodup h) m1 m2 rfl
  simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2

/-- Edges of the same shape that end at a box carry the same winding number. -/
private theorem unique_at_box (h : C.Valid δ ν) (h' : C'.Valid δ ν') (hs : C.SameShape C')
    {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C'.edges) (hee : e.shape = e'.shape)
    {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ C.boxes) (hend : e.EndsAt b.1) : ν e = ν' e' := by
  have hb' : b ∈ C'.boxes := hs.2.1 ▸ hb
  have hside := h.box_side b hb e he hend
  have key : ∀ q, e.Joins b.1 q → lev δ (q - b.1) ≠ 0 → ν e = ν' e' := by
    intro q hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact unique_fan hs.1 (h.box_dom b hb) (h'.box_dom b hb') he he' hee hj (by linarith)
    · exact unique_fan hs.1 (h.box_cod b hb) (h'.box_cod b hb') he he' hee hj (by linarith)
  rcases hend with hsrc | htgt
  · exact key e.tgt (Or.inl ⟨hsrc, rfl⟩) (by rw [← hsrc]; exact hside)
  · refine key e.src (Or.inr ⟨rfl, htgt⟩) ?_
    rw [← htgt]
    intro h0
    apply hside
    have : lev δ (e.tgt - e.src) = -lev δ (e.src - e.tgt) := by simp [lev]; ring
    rw [this, h0, neg_zero]

/-- Across a joint, the winding numbers of two numberings of one shape change by the same
amount. -/
private theorem unique_joint (h : C.Valid δ ν) (h' : C'.Valid δ ν') (hs : C.SameShape C')
    {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C'.edges) (hee : e.shape = e'.shape)
    (hb : ¬ C.IsBox e.tgt) (hi : ¬ C.IsIn e.tgt) (ho : ¬ C.IsOut e.tgt) :
    ∃ f ∈ C.edges, ∃ f' ∈ C'.edges, f.shape = f'.shape ∧ f.src = e.tgt ∧
      ν f - ν e = ν' f' - ν' e' := by
  obtain ⟨h1, h2, h3⟩ := unique_shape hee
  obtain ⟨f, hf, hfs, -, hT⟩ := h.joint_tgt e he hb hi ho
  obtain ⟨f', hf', hff⟩ := unique_partner hs.1 hf
  obtain ⟨k1, k2, k3⟩ := unique_shape hff
  have hb' : ¬ C'.IsBox e'.tgt := by
    unfold Cfg.IsBox at hb ⊢
    rwa [← hs.2.1, ← h2]
  have hi' : ¬ C'.IsIn e'.tgt := by
    unfold Cfg.IsIn at hi ⊢
    rwa [← hs.2.2.1, ← h2]
  have ho' : ¬ C'.IsOut e'.tgt := by
    unfold Cfg.IsOut at ho ⊢
    rwa [← hs.2.2.2, ← h2]
  obtain ⟨g, hg, hgs, -, hT'⟩ := h'.joint_tgt e' he' hb' hi' ho'
  have hgf : g = f' := h'.src_inj g hg f' hf' (by rw [hgs, ← h2, ← hfs, k1]) (hgs ▸ hb')
  subst hgf
  refine ⟨f, hf, g, hf', hff, hfs, ?_⟩
  have r1 := h.runs e he
  have r2 := h'.runs e' he'
  have r3 := h.runs f hf
  have r4 := h'.runs g hf'
  rw [← h1, ← h2] at r2 hT'
  rw [← k1, ← k2] at r4 hT'
  exact unique_turn r1 r2 r3 r4 hT hT'

end Pair

/-! ### Closed wires -/

/-- A family of edges of a valid configuration that stays away from the boxes, the inputs and
the outputs and that is closed under passing to the next and to the previous edge of a wire
is, without boxes, inputs and outputs, a valid configuration. -/
private theorem unique_sub_valid {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    (P : Edge S.Obj → Prop) [DecidablePred P]
    (hend : ∀ e ∈ C.edges, P e → ∀ p, e.EndsAt p → ¬ C.IsBox p ∧ ¬ C.IsIn p ∧ ¬ C.IsOut p)
    (hnext : ∀ e ∈ C.edges, P e → ∀ f ∈ C.edges, f.src = e.tgt → P f)
    (hprev : ∀ e ∈ C.edges, P e → ∀ f ∈ C.edges, f.tgt = e.src → P f) :
    (⟨C.edges.filter P, [], [], []⟩ : Cfg S).Valid δ ν := by
  have hm : ∀ {e : Edge S.Obj}, e ∈ C.edges.filter P → e ∈ C.edges ∧ P e := by
    intro e he
    simpa using List.mem_filter.1 he
  have hm' : ∀ {e : Edge S.Obj}, e ∈ C.edges → P e → e ∈ C.edges.filter P := by
    intro e he hP
    exact List.mem_filter.2 ⟨he, by simpa using hP⟩
  refine
    { edges_nodup := h.edges_nodup.filter _
      boxes_nodup := List.nodup_nil
      runs := fun e he => h.runs e (hm he).1
      planar := fun e he e' he' => h.planar e (hm he).1 e' (hm he').1
      box_planar := fun b hb => absurd hb List.not_mem_nil
      joint_tgt := ?_
      joint_src := ?_
      tgt_inj := fun e he e' he' heq _ =>
        h.tgt_inj e (hm he).1 e' (hm he').1 heq
          (hend e (hm he).1 (hm he).2 e.tgt (Or.inr rfl)).1
      src_inj := fun e he e' he' heq _ =>
        h.src_inj e (hm he).1 e' (hm he').1 heq
          (hend e (hm he).1 (hm he).2 e.src (Or.inl rfl)).1
      joint_inner := fun e _ e' _ _ => by simp [Cfg.IsIn, Cfg.IsOut]
      box_inner := fun b hb => absurd hb List.not_mem_nil
      ins_edge := fun x hx => absurd hx List.not_mem_nil
      outs_edge := fun x hx => absurd hx List.not_mem_nil
      edge_ins := fun e _ p _ hp => absurd hp (by simp [Cfg.IsIn])
      edge_outs := fun e _ p _ hp => absurd hp (by simp [Cfg.IsOut])
      ins_before := fun x hx => absurd hx List.not_mem_nil
      outs_after := fun x hx => absurd hx List.not_mem_nil
      ins_order := List.Pairwise.nil
      outs_order := List.Pairwise.nil
      box_side := fun b hb => absurd hb List.not_mem_nil
      box_dom := fun b hb => absurd hb List.not_mem_nil
      box_cod := fun b hb => absurd hb List.not_mem_nil }
  · intro e he _ _ _
    have hE := hend e (hm he).1 (hm he).2 e.tgt (Or.inr rfl)
    obtain ⟨f, hf, hfs, hfo, hT⟩ := h.joint_tgt e (hm he).1 hE.1 hE.2.1 hE.2.2
    exact ⟨f, hm' hf (hnext e (hm he).1 (hm he).2 f hf hfs), hfs, hfo, hT⟩
  · intro e he _ _ _
    have hE := hend e (hm he).1 (hm he).2 e.src (Or.inl rfl)
    obtain ⟨f, hf, hft⟩ := h.joint_src e (hm he).1 hE.1 hE.2.1 hE.2.2
    exact ⟨f, hm' hf (hprev e (hm he).1 (hm he).2 f hf hft), hft⟩

/-- A real function on a nonempty list has a smallest value. -/
private theorem unique_exists_min {α : Type*} (f : α → ℝ) :
    ∀ {l : List α}, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hmin⟩ := unique_exists_min f (l := b :: l) (by simp)
    by_cases hc : f a ≤ f m
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact hc.trans (hmin x hx)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (not_le.1 hc).le
      · exact hmin x hx

/-- Every configuration has a generic tilt. -/
private theorem unique_exists_generic (C : Cfg S) : ∃ δ₁, C.Generic δ₁ := by
  classical
  let V : List (ℝ × ℝ) :=
    C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst
  have hV : ∀ p, C.IsInner p → p ∈ V := by
    rintro p ⟨(⟨e, he, hsrc | htgt⟩ | hb), -, -⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, hsrc⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, htgt⟩))
    · exact List.mem_append_right _ hb
  have hfin : ({x : (ℝ × ℝ) × (ℝ × ℝ) | x.1 ∈ V ∧ x.2 ∈ V}).Finite :=
    (List.finite_toSet V).prod (List.finite_toSet V)
  have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ x ∈ {x : (ℝ × ℝ) × (ℝ × ℝ) | x.1 ∈ V ∧ x.2 ∈ V},
      x.1 ≠ x.2 → lev δ' x.1 ≠ lev δ' x.2 := by
    rw [Filter.eventually_all_finite hfin]
    intro x _
    by_cases hx : x.1 = x.2
    · exact Filter.Eventually.of_forall fun δ' h => (h hx).elim
    · exact (eventually_gt_lev_ne 0 hx).mono fun δ' h _ => h
  obtain ⟨δ₁, hδ₁⟩ := hev.exists
  refine ⟨δ₁, fun p q hp hq hl => ?_⟩
  by_contra hne
  exact hδ₁ (p, q) ⟨hV p hp, hV q hq⟩ hne hl

/-- The generators of a word given by positions and generators are those of the list. -/
private theorem unique_gen_of_mem_foldWord {T : Sig.{u}} :
    ∀ {l : List (ℕ × Gen T)} {X : List T.Label} {s : Slab T}, s ∈ foldWord X l →
      ∃ k, (k, s.gen) ∈ l
  | [], _, _, h => by simp [foldWord] at h
  | (k, g) :: l, X, s, h => by
    rw [foldWord, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk'⟩ := unique_gen_of_mem_foldWord h
      exact ⟨k', List.mem_cons_of_mem _ hk'⟩

/-- Without boxes no point carries the generator of a box. -/
private theorem unique_genAt_ne_box {ν : Edge S.Obj → ℤ} {es : List (Edge S.Obj)} {p : ℝ × ℝ}
    (f : S.Mor) : genAt ν es ([] : List ((ℝ × ℝ) × S.Mor)) p ≠ some (Gen.box f) := by
  unfold genAt
  simp only [List.find?_nil]
  split
  · split_ifs <;> simp
  · simp

/-- A valid configuration without boxes, inputs and outputs has no edges: there is no closed
wire.  The sweep of such a configuration at a generic tilt would be a word of cups and caps
from the empty list of strands to itself, hence empty, while the first vertex that the sweep
line passes is a cup.  That the sweep is a path is a hypothesis here. -/
private theorem unique_closed_nil
    (hstatic : ∀ {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}, C.Valid δ ν → C.Generic δ →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ} (h : C.Valid δ ν) (hb : C.boxes = [])
    (hi : C.ins = []) (ho : C.outs = []) : C.edges = [] := by
  by_contra hne
  obtain ⟨δ₁, hgen⟩ := unique_exists_generic C
  have h1 : C.Valid δ₁ (fun e => ν e + corr δ δ₁ (e.tgt - e.src)) :=
    h.retilt (by simp [hi]) (by simp [ho]) (by simp [hb])
  generalize (fun e : Edge S.Obj => ν e + corr δ δ₁ (e.tgt - e.src)) = ν₁ at h1
  have hpath := hstatic h1 hgen
  have hdom : C.dom = [] := by simp [Cfg.dom, hi]
  have hcod : C.cod = [] := by simp [Cfg.cod, ho]
  rw [hdom, hcod, hb] at hpath
  have hnil : sweepAt δ₁ ν₁ C.edges ([] : List ((ℝ × ℝ) × S.Mor)) [] = [] := by
    refine eq_nil_of_isPath_nil (fun s hs f hsf => ?_) hpath
    obtain ⟨k, hk⟩ := unique_gen_of_mem_foldWord hs
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hk
    rw [hsf] at hp
    cases hg : genAt ν₁ C.edges ([] : List ((ℝ × ℝ) × S.Mor)) p with
    | none => simp [hg] at hp
    | some g =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      exact unique_genAt_ne_box f (hp.2 ▸ hg)
  have hnb : ∀ p, ¬ C.IsBox p := fun p => by simp [Cfg.IsBox, hb]
  have hni : ∀ p, ¬ C.IsIn p := fun p => by simp [Cfg.IsIn, hi]
  have hno : ∀ p, ¬ C.IsOut p := fun p => by simp [Cfg.IsOut, ho]
  have hinner : ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsInner p := fun e he p hp =>
    ⟨Or.inl ⟨e, he, hp⟩, hni p, hno p⟩
  obtain ⟨e, he, hmin⟩ := unique_exists_min (fun e : Edge S.Obj => lev δ₁ e.tgt) hne
  obtain ⟨e', he', hs', -, -⟩ := h1.joint_tgt e he (hnb _) (hni _) (hno _)
  obtain ⟨e₀, he₀, ht₀⟩ := h1.joint_src e he (hnb _) (hni _) (hno _)
  have hne1 : e.src ≠ e.tgt := unique_ne_of_runsAt (h1.runs e he)
  have hne2 : e'.src ≠ e'.tgt := unique_ne_of_runsAt (h1.runs e' he')
  have hl1 : lev δ₁ e.tgt < lev δ₁ e.src := by
    refine lt_of_le_of_ne (ht₀ ▸ hmin e₀ he₀) fun heq => hne1 ?_
    exact (hgen e.tgt e.src (hinner e he _ (Or.inr rfl)) (hinner e he _ (Or.inl rfl)) heq).symm
  have hl2 : lev δ₁ e.tgt < lev δ₁ e'.tgt := by
    refine lt_of_le_of_ne (hmin e' he') fun heq => hne2 ?_
    exact hs'.trans
      (hgen e.tgt e'.tgt (hinner e he _ (Or.inr rfl)) (hinner e' he' _ (Or.inr rfl)) heq)
  have ho1 : ¬ Even (ν₁ e) := by
    rcases h1.runs e he with ⟨-, hf⟩ | ⟨hodd, -⟩
    · rw [fwd_sub_iff_before] at hf
      exact absurd hf (Before.asymm (Or.inl hl1))
    · exact Int.not_even_iff_odd.2 hodd
  have he2 : Even (ν₁ e') := by
    rcases h1.runs e' he' with ⟨hev, -⟩ | ⟨-, hf⟩
    · exact hev
    · rw [neg_sub, fwd_sub_iff_before] at hf
      exact absurd hf (Before.asymm (Or.inl (hs' ▸ hl2)))
  have hne3 : ν₁ e ≠ ν₁ e' := fun heq => ho1 (heq ▸ he2)
  have hg : (genAt ν₁ C.edges C.boxes e.tgt).isSome := by
    rw [genAt_of_joint (p := e.tgt) (by simp [hb]) he he' rfl hs'
      (fun f hf hft => h1.tgt_inj f hf e he hft (hnb _))
      (fun f hf hfs => h1.src_inj f hf e' he' (hfs.trans hs'.symm) (hnb _))]
    simp [hne3, ho1]
  have hmem : e.tgt ∈ events δ₁ ν₁ C.edges C.boxes := mem_events.2 hg
  obtain ⟨g, hg'⟩ := Option.isSome_iff_exists.1 hg
  have hsk : (above δ₁ C.edges e.tgt, g) ∈ skel δ₁ ν₁ C.edges C.boxes :=
    List.mem_filterMap.2 ⟨e.tgt, hmem, by simp [hg']⟩
  rw [hb] at hsk
  unfold sweepAt at hnil
  cases hcase : skel δ₁ ν₁ C.edges ([] : List ((ℝ × ℝ) × S.Mor)) with
  | nil => simp [hcase] at hsk
  | cons a l => simp [hcase, foldWord] at hnil

/-! ### Uniqueness -/

/-- Edges of the same shape in two valid configurations of the same shape carry the same
winding number, given that valid configurations sweep to paths at generic tilts.  Where two
numberings differ they differ along whole wires, which avoid the boxes, the
inputs and the outputs; these wires would form a valid configuration of closed wires. -/
theorem Cfg.Valid.num_eq_of_shape_eq
    (hstatic : ∀ {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}, C.Valid δ ν → C.Generic δ →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    {C C' : Cfg S} {δ : ℝ} {ν ν' : Edge S.Obj → ℤ} (h : C.Valid δ ν) (h' : C'.Valid δ ν')
    (hs : C.SameShape C') {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C'.edges)
    (hee : e.shape = e'.shape) : ν e = ν' e' := by
  classical
  let P : Edge S.Obj → Prop := fun e => ∃ e' ∈ C'.edges, e.shape = e'.shape ∧ ν e ≠ ν' e'
  have hend : ∀ e ∈ C.edges, P e → ∀ p, e.EndsAt p →
      ¬ C.IsBox p ∧ ¬ C.IsIn p ∧ ¬ C.IsOut p := by
    rintro e he ⟨e', he', hee, hne⟩ p hp
    refine ⟨fun hb => hne ?_, fun hi => hne (unique_at_in h h' hs he he' hee hp hi),
      fun ho => hne (unique_at_out h h' hs he he' hee hp ho)⟩
    obtain ⟨b, hb1, rfl⟩ := List.mem_map.1 hb
    exact unique_at_box h h' hs he he' hee hb1 hp
  have hnext : ∀ e ∈ C.edges, P e → ∀ f ∈ C.edges, f.src = e.tgt → P f := by
    rintro e he ⟨e', he', hee, hne⟩ f hf hfs
    have hE := hend e he ⟨e', he', hee, hne⟩ e.tgt (Or.inr rfl)
    obtain ⟨g, hg, g', hg', hgg, hgs, hd⟩ := unique_joint h h' hs he he' hee hE.1 hE.2.1 hE.2.2
    have hgf : g = f := h.src_inj g hg f hf (hgs.trans hfs.symm) (hgs ▸ hE.1)
    subst hgf
    exact ⟨g', hg', hgg, fun heq => hne (by omega)⟩
  have hprev : ∀ e ∈ C.edges, P e → ∀ f ∈ C.edges, f.tgt = e.src → P f := by
    rintro e he ⟨e', he', hee, hne⟩ f hf hft
    obtain ⟨f', hf', hff⟩ := unique_partner hs.1 hf
    by_contra hPf
    have hfeq : ν f = ν' f' := by
      by_contra hn
      exact hPf ⟨f', hf', hff, hn⟩
    have hE := hend e he ⟨e', he', hee, hne⟩ e.src (Or.inl rfl)
    obtain ⟨g, hg, g', hg', hgg, hgs, hd⟩ :=
      unique_joint h h' hs hf hf' hff (hft ▸ hE.1) (hft ▸ hE.2.1) (hft ▸ hE.2.2)
    have hge : g = e := h.src_inj g hg e he (hgs.trans hft) (by rw [hgs, hft]; exact hE.1)
    subst hge
    have hb' : ¬ C'.IsBox g'.src := by
      have := hE.1
      unfold Cfg.IsBox at this ⊢
      rwa [← hs.2.1, ← (unique_shape hgg).1]
    have hge' : g' = e' :=
      h'.src_inj g' hg' e' he' ((unique_shape hgg).1.symm.trans (unique_shape hee).1) hb'
    subst hge'
    exact hne (by omega)
  have hvalid := unique_sub_valid h P hend hnext hprev
  have hnil := unique_closed_nil hstatic hvalid rfl rfl rfl
  by_contra hne
  have hmem : e ∈ C.edges.filter P := List.mem_filter.2 ⟨he, by simpa using ⟨e', he', hee, hne⟩⟩
  have hnil' : C.edges.filter P = [] := hnil
  rw [hnil'] at hmem
  exact List.not_mem_nil hmem

/-- Two valid configurations of the same shape have the same winding numbers, given that valid
configurations sweep to paths at generic tilts. -/
theorem Cfg.Valid.setNum_eq_of
    (hstatic : ∀ {C : Cfg S} {δ : ℝ} {ν : Edge S.Obj → ℤ}, C.Valid δ ν → C.Generic δ →
      IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    {C C' : Cfg S} {δ : ℝ} {ν ν' : Edge S.Obj → ℤ} (h : C.Valid δ ν) (h' : C'.Valid δ ν')
    (hs : C.SameShape C') :
    C.edges.map (Edge.setNum ν) = C'.edges.map (Edge.setNum ν') := by
  have hF : List.Forall₂ (fun e e' : Edge S.Obj => e.shape = e'.shape) C.edges C'.edges := by
    have := hs.1
    rwa [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  rw [List.forall₂_iff_zip] at hF ⊢
  refine ⟨hF.1, fun {a b} hab => ?_⟩
  have hsh := hF.2 hab
  have hnum := Cfg.Valid.num_eq_of_shape_eq hstatic h h' hs (List.of_mem_zip hab).1
    (List.of_mem_zip hab).2 hsh
  obtain ⟨h1, h2, h3⟩ := unique_shape hsh
  simp only [Edge.setNum, h1, h2, h3, hnum]

/-- **Uniqueness of the winding numbers.**  Two valid configurations with the same edges, boxes,
inputs and outputs, up to the winding numbers of the edges, have the same winding numbers: the
edges on which they differ form closed wires without boxes, and the sweep of such a
configuration is a path from the empty list of strands to itself without cups or caps of equal
strands, which is impossible unless there is no edge at all. -/
theorem Cfg.Valid.setNum_eq {C C' : Cfg S} {δ : ℝ} {ν ν' : Edge S.Obj → ℤ} (h : C.Valid δ ν)
    (h' : C'.Valid δ ν') (hs : C.SameShape C') :
    C.edges.map (Edge.setNum ν) = C'.edges.map (Edge.setNum ν') :=
  Cfg.Valid.setNum_eq_of (fun h hg => h.isPath_sweepAt hg) h h' hs

end Autonomous
