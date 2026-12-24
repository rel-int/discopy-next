/-
Two vertices on one sweep line: the sweeps for the two orders have the same class.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.Autonomous.Sweep.Tilt
import Canon.Lemmas.Autonomous.Sweep.Perturb
import Canon.Lemmas.Autonomous.Sweep.Static

/-!
# Two vertices on one sweep line

Two inner vertices `p` (below) and `q` of a configuration lie on one sweep line of tilt `δ`, and
the sweep lines of a smaller tilt `δ'` pass all other pairs of points in the same order; at the
tilt `δ` the vertex `p` is passed first, at the tilt `δ'` the vertex `q`.  The sweeps at the two
tilts then have the same class in the word category (`Cfg.Valid.eqv_sweepAt_of_tie`).

The file has three parts.

* The setup: the two sweeps agree before and after the two vertices
  (`Cfg.Valid.eqv_sweepAt_of_tie_of_mid`).
* An edge joins `p` and `q`: the two middle parts are the same slab or differ by a zig-zag
  (`Cfg.Valid.eqv_skelOf_of_tie_of_joins`).
* No edge joins `p` and `q`: the two slabs are interchanged; this part ends with the theorem.
-/

section

/-!
## The setup: the skeletons of the sweep for the two orders

Two inner vertices `p` (below) and `q` of a configuration lie on one sweep line of tilt `δ`, and
the sweep lines of a smaller tilt `δ'` pass all other pairs of points in the same order.  Then
the skeletons of the sweeps at the two tilts agree before and after the two vertices: they are
`SA ++ skelOf [p, q] ++ SB` and `SA ++ skelOf [q, p] ++ SB` with the same lists `SA` and `SB`
(`Cfg.Valid.tie_skel_eq_filter`).  So the two sweeps have the same class as soon as the two
words read at the two vertices have the same class (`Cfg.Valid.eqv_sweepAt_of_tie_of_mid`).
-/

namespace Autonomous

universe u

open WordCat

variable {S : Signature.{u}}

/-- A point that carries a generator is a box, or the target of an edge and the source of an
edge. -/
private theorem tie0_genAt_isSome_cases {ν : Edge S.Obj → ℤ} {es : List (Edge S.Obj)}
    {bs : List ((ℝ × ℝ) × S.Mor)} {p : ℝ × ℝ} (h : (genAt ν es bs p).isSome) :
    p ∈ bs.map Prod.fst ∨ ∃ e ∈ es, ∃ e' ∈ es, e.tgt = p ∧ e'.src = p := by
  unfold genAt at h
  split at h
  · rename_i b hb
    have h1 := List.mem_of_find?_eq_some hb
    have h2 : b.1 = p := by simpa using List.find?_some hb
    exact Or.inl (List.mem_map.2 ⟨b, h1, h2⟩)
  · split at h
    · rename_i e e' he he'
      have h1 := List.mem_of_find?_eq_some he
      have h2 : e.tgt = p := by simpa using List.find?_some he
      have h3 := List.mem_of_find?_eq_some he'
      have h4 : e'.src = p := by simpa using List.find?_some he'
      exact Or.inr ⟨e, h1, e', h3, h2, h4⟩
    · simp at h

/-- The generator at a point only depends on the winding numbers of the edges that end at the
point. -/
private theorem tie0_genAt_congr {ν ν' : Edge S.Obj → ℤ} {es : List (Edge S.Obj)}
    {bs : List ((ℝ × ℝ) × S.Mor)} {u : ℝ × ℝ} (h : ∀ e ∈ es, e.EndsAt u → ν e = ν' e) :
    genAt ν es bs u = genAt ν' es bs u := by
  unfold genAt
  split
  · rfl
  · split
    · rename_i e e' he he'
      have h1 := List.mem_of_find?_eq_some he
      have h2 : e.tgt = u := by simpa using List.find?_some he
      have h3 := List.mem_of_find?_eq_some he'
      have h4 : e'.src = u := by simpa using List.find?_some he'
      rw [h e h1 (Or.inr h2), h e' h3 (Or.inl h4)]
    · rfl

/-- The skeleton along a list of points that carry a generator, among two given points, is the
skeleton along the two points. -/
private theorem tie0_skelOf_filter (δ : ℝ) (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) (l : List (ℝ × ℝ)) :
    skelOf δ ν es bs (l.filter fun u => (genAt ν es bs u).isSome) = skelOf δ ν es bs l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold skelOf at ih ⊢
    cases hx : genAt ν es bs x with
    | none => simp [hx, ih]
    | some g => simp [hx, ih]

/-- Two typed words of slabs that are read from skeletons with the same beginning and the same
end have the same class as soon as the words of the two middle pieces, read from the strands
reached after the beginning, have the same class. -/
private theorem tie0_eqv_of_mid {T : Sig.{u}} {X Y : List T.Label}
    {a m m' b : List (ℕ × Gen T)} (hty : IsPath X (foldWord X (a ++ m ++ b)) Y)
    (hty' : IsPath X (foldWord X (a ++ m' ++ b)) Y)
    (hmid : ∀ X₂ X₂', IsPath (foldState X a) (foldWord (foldState X a) m) X₂ →
      IsPath (foldState X a) (foldWord (foldState X a) m') X₂' →
      Eqv (foldState X a) X₂ (foldWord (foldState X a) m') (foldWord (foldState X a) m)) :
    Eqv X Y (foldWord X (a ++ m' ++ b)) (foldWord X (a ++ m ++ b)) := by
  obtain ⟨h1, h2⟩ := isPath_foldWord_append.1 hty
  obtain ⟨h3, h4⟩ := isPath_foldWord_append.1 h1
  obtain ⟨h1', h2'⟩ := isPath_foldWord_append.1 hty'
  obtain ⟨h3', h4'⟩ := isPath_foldWord_append.1 h1'
  have hm := hmid _ _ h4 h4'
  have hX : foldState X (a ++ m') = foldState X (a ++ m) := by
    rw [foldState_append, hm.isPath_left.foldState_eq]
  rw [foldWord_append, foldWord_append, foldWord_append X (a ++ m) b, foldWord_append X a m, hX]
  exact ((Eqv.refl h3).append hm).append (Eqv.refl h2)

namespace Cfg

variable {C : Cfg S} {δ δ' : ℝ} {ν : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- In a valid configuration the points that carry a generator are inner vertices. -/
private theorem Valid.tie0_isInner {ν' : Edge S.Obj → ℤ} (h : C.Valid δ ν) {u : ℝ × ℝ}
    (hu : (genAt ν' C.edges C.boxes u).isSome) : C.IsInner u := by
  rcases tie0_genAt_isSome_cases hu with hb | ⟨e, he, e', he', h1, h2⟩
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    exact ⟨Or.inr hb, h.box_inner b hb'⟩
  · subst h1
    exact ⟨Or.inl ⟨e, he, Or.inr rfl⟩, h.joint_inner e he e' he' h2.symm⟩

section Tie

variable (hlt : δ' < δ) (hpq : lev δ p = lev δ q) (hy : p.2 < q.2)
  (hord : ∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
    (Before δ' u w ↔ Before δ u w))

include hord in
/-- The sweep lines of the two tilts pass an inner vertex other than the two tied ones and any
vertex in the same order. -/
theorem tie_before_iff {u w : ℝ × ℝ} (hu : C.IsInner u) (hup : u ≠ p) (huq : u ≠ q)
    (hw : C.IsVertex w) :
    (Before δ' u w ↔ Before δ u w) ∧ (Before δ' w u ↔ Before δ w u) := by
  have h1 : Before δ' u w ↔ Before δ u w :=
    hord u w hu hw (fun h => hup h.1) (fun h => huq h.1)
  refine ⟨h1, ?_⟩
  by_cases hwu : w = u
  · subst hwu
    exact ⟨fun h => absurd h (Before.irrefl δ' w), fun h => absurd h (Before.irrefl δ w)⟩
  · constructor
    · intro h
      rcases before_trichotomy δ w u with h2 | h2 | h2
      · exact h2
      · exact absurd h2 hwu
      · exact absurd (h1.2 h2) h.asymm
    · intro h
      rcases before_trichotomy δ' w u with h2 | h2 | h2
      · exact h2
      · exact absurd h2 hwu
      · exact absurd (h1.1 h2) h.asymm

include hlt hpq hy in
/-- At the smaller tilt the upper one of the two tied vertices is passed first. -/
theorem tie_before : Before δ' q p := before_of_lt_of_lev_eq hlt hpq hy

include hpq hy in
/-- At the larger tilt the lower one of the two tied vertices is passed first. -/
theorem tie_before' : Before δ p q := Or.inr ⟨hpq, hy⟩

include hlt hpq hy hord in
/-- An inner vertex other than the two tied ones is passed before both of them or after both of
them. -/
theorem tie_before_or {u : ℝ × ℝ} (hu : C.IsInner u) (hup : u ≠ p) (huq : u ≠ q)
    (hp : C.IsVertex p) (hq : C.IsVertex q) : Before δ u p ∨ Before δ q u := by
  rcases before_trichotomy δ u p with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 hup
  · rcases before_trichotomy δ u q with h2 | h2 | h2
    · exfalso
      have h3 : Before δ' p u := ((tie_before_iff hord hu hup huq hp).2).2 h1
      have h4 : Before δ' u q := ((tie_before_iff hord hu hup huq hq).1).2 h2
      exact (h3.trans h4).asymm (tie_before hlt hpq hy)
    · exact absurd h2 huq
    · exact Or.inr h2

include hord in
/-- An edge with an end point at an inner vertex other than the two tied ones runs the same way
for the two tilts: its winding number does not change. -/
theorem tie_corr_eq_zero {u : ℝ × ℝ} (hu : C.IsInner u) (hup : u ≠ p) (huq : u ≠ q)
    {e : Edge S.Obj} (he : e ∈ C.edges) (heu : e.EndsAt u) :
    corr δ δ' (e.tgt - e.src) = 0 := by
  have hiff : Fwd δ (e.tgt - e.src) ↔ Fwd δ' (e.tgt - e.src) := by
    rw [fwd_sub_iff_before, fwd_sub_iff_before]
    rcases heu with rfl | rfl
    · exact ((tie_before_iff hord hu hup huq (Or.inl ⟨e, he, Or.inr rfl⟩)).1).symm
    · exact ((tie_before_iff hord hu hup huq (Or.inl ⟨e, he, Or.inl rfl⟩)).2).symm
  unfold corr
  rw [if_pos hiff]

include hord in
/-- The generator at an inner vertex other than the two tied ones is the same for the two
tilts. -/
theorem tie_genAt_eq (ν : Edge S.Obj → ℤ) {u : ℝ × ℝ} (hu : C.IsInner u) (hup : u ≠ p)
    (huq : u ≠ q) :
    genAt (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes u =
      genAt ν C.edges C.boxes u :=
  tie0_genAt_congr fun e he heu => by
    show ν e + corr δ δ' (e.tgt - e.src) = ν e
    rw [tie_corr_eq_zero hord hu hup huq he heu, add_zero]

include hord in
/-- The number of edges passing above an inner vertex other than the two tied ones is the same
for the two tilts. -/
theorem tie_above_eq {u : ℝ × ℝ} (hu : C.IsInner u) (hup : u ≠ p) (huq : u ≠ q) :
    above δ' C.edges u = above δ C.edges u :=
  above_congr_tilt fun _ hw => tie_before_iff hord hu hup huq (Or.inl hw)

include hord in
/-- Along a list of inner vertices other than the two tied ones the skeletons of the sweep at
the two tilts agree. -/
theorem tie_skelOf_eq (ν : Edge S.Obj → ℤ) {l : List (ℝ × ℝ)}
    (hl : ∀ u ∈ l, C.IsInner u ∧ u ≠ p ∧ u ≠ q) :
    skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes l =
      skelOf δ ν C.edges C.boxes l := by
  unfold skelOf
  refine List.filterMap_congr fun u hu => ?_
  obtain ⟨h1, h2, h3⟩ := hl u hu
  rw [tie_genAt_eq hord ν h1 h2 h3, tie_above_eq hord h1 h2 h3]

open Classical in
include hpq hy in
/-- The events passed before the lower one of the two tied vertices are inner vertices other
than the two tied ones. -/
theorem Valid.tie_of_mem_filter_before (h : C.Valid δ ν) {u : ℝ × ℝ}
    (hu : u ∈ (events δ ν C.edges C.boxes).filter fun u => Before δ u p) :
    C.IsInner u ∧ u ≠ p ∧ u ≠ q := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
  have h2' : Before δ u p := by simpa using h2
  refine ⟨h.tie0_isInner (mem_events.1 h1), ?_, ?_⟩
  · rintro rfl
    exact Before.irrefl δ u h2'
  · rintro rfl
    exact h2'.asymm (tie_before' hpq hy)

open Classical in
include hpq hy in
/-- The events passed after the upper one of the two tied vertices are inner vertices other
than the two tied ones. -/
theorem Valid.tie_of_mem_filter_after (h : C.Valid δ ν) {u : ℝ × ℝ}
    (hu : u ∈ (events δ ν C.edges C.boxes).filter fun u => Before δ q u) :
    C.IsInner u ∧ u ≠ p ∧ u ≠ q := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
  have h2' : Before δ q u := by simpa using h2
  refine ⟨h.tie0_isInner (mem_events.1 h1), ?_, ?_⟩
  · rintro rfl
    exact h2'.asymm (tie_before' hpq hy)
  · rintro rfl
    exact Before.irrefl δ u h2'

open Classical in
include hlt hpq hy hord in
/-- Two inner vertices `p` (below) and `q` on one sweep line of tilt `δ`, the other pairs of
points being passed in the same order at the smaller tilt `δ'`: the events at the tilt `δ` are
those before `p`, then `p` and `q`, then those after `q`; at the tilt `δ'` the two vertices are
exchanged. -/
theorem Valid.tie_events_eq (h : C.Valid δ ν) (hp : C.IsInner p) (hq : C.IsInner q) :
    events δ ν C.edges C.boxes =
        ((events δ ν C.edges C.boxes).filter fun u => Before δ u p) ++
          ([p, q].filter fun u => (genAt ν C.edges C.boxes u).isSome) ++
          ((events δ ν C.edges C.boxes).filter fun u => Before δ q u) ∧
      events δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes =
        ((events δ ν C.edges C.boxes).filter fun u => Before δ u p) ++
          ([q, p].filter fun u =>
            (genAt (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes u).isSome) ++
          ((events δ ν C.edges C.boxes).filter fun u => Before δ q u) := by
  have hpq' : Before δ p q := tie_before' hpq hy
  have hqp' : Before δ' q p := tie_before hlt hpq hy
  have hE := pairwise_events (δ := δ) (ν := ν) (es := C.edges) (bs := C.boxes)
  -- members of the first and of the last block
  have hA : ∀ u, u ∈ (events δ ν C.edges C.boxes).filter (fun u => Before δ u p) →
      (genAt ν C.edges C.boxes u).isSome ∧ Before δ u p ∧ C.IsInner u ∧ u ≠ p ∧ u ≠ q := by
    intro u hu
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
    have h2' : Before δ u p := by simpa using h2
    have h3 := mem_events.1 h1
    refine ⟨h3, h2', h.tie0_isInner h3, ?_, ?_⟩
    · rintro rfl
      exact Before.irrefl δ u h2'
    · rintro rfl
      exact h2'.asymm hpq'
  have hB : ∀ u, u ∈ (events δ ν C.edges C.boxes).filter (fun u => Before δ q u) →
      (genAt ν C.edges C.boxes u).isSome ∧ Before δ q u ∧ C.IsInner u ∧ u ≠ p ∧ u ≠ q := by
    intro u hu
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
    have h2' : Before δ q u := by simpa using h2
    have h3 := mem_events.1 h1
    refine ⟨h3, h2', h.tie0_isInner h3, ?_, ?_⟩
    · rintro rfl
      exact h2'.asymm hpq'
    · rintro rfl
      exact Before.irrefl δ u h2'
  have hM : ∀ u, u ∈ [p, q].filter (fun u => (genAt ν C.edges C.boxes u).isSome) →
      (genAt ν C.edges C.boxes u).isSome ∧ (u = p ∨ u = q) := by
    intro u hu
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
    exact ⟨h2, by simpa using h1⟩
  have hM' : ∀ u, u ∈ [q, p].filter (fun u =>
      (genAt (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes u).isSome) →
      (genAt (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes u).isSome ∧
        (u = p ∨ u = q) := by
    intro u hu
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
    exact ⟨h2, by simpa [or_comm] using h1⟩
  constructor
  · refine events_eq_of ?_ fun u => ?_
    · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hE.sublist List.filter_sublist,
        ?_, ?_⟩, hE.sublist List.filter_sublist, ?_⟩
      · refine List.Pairwise.sublist List.filter_sublist ?_
        exact List.pairwise_pair.2 hpq'
      · intro a ha m hm
        obtain ⟨-, ha2, -⟩ := hA a ha
        rcases (hM m hm).2 with rfl | rfl
        · exact ha2
        · exact ha2.trans hpq'
      · intro x hx b hb
        obtain ⟨-, hb2, -⟩ := hB b hb
        rcases List.mem_append.1 hx with hx | hx
        · exact ((hA x hx).2.1.trans hpq').trans hb2
        · rcases (hM x hx).2 with rfl | rfl
          · exact hpq'.trans hb2
          · exact hb2
    · constructor
      · intro hu
        rcases List.mem_append.1 hu with hu | hu
        · rcases List.mem_append.1 hu with hu | hu
          · exact (hA u hu).1
          · exact (hM u hu).1
        · exact (hB u hu).1
      · intro hu
        by_cases hup : u = p
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_filter.2 ⟨by simp [hup], hu⟩))
        by_cases huq : u = q
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_filter.2 ⟨by simp [huq], hu⟩))
        rcases tie_before_or hlt hpq hy hord (h.tie0_isInner hu) hup huq hp.1 hq.1 with h1 | h1
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_filter.2 ⟨mem_events.2 hu, by simpa using h1⟩))
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨mem_events.2 hu, by simpa using h1⟩)
  · refine events_eq_of ?_ fun u => ?_
    · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · refine (hE.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_
        obtain ⟨-, -, ha3, ha4, ha5⟩ := hA a ha
        exact ((tie_before_iff hord ha3 ha4 ha5 (hA b hb).2.2.1.1).1).2 hab
      · refine List.Pairwise.sublist List.filter_sublist ?_
        exact List.pairwise_pair.2 hqp'
      · intro a ha m hm
        obtain ⟨-, ha2, ha3, ha4, ha5⟩ := hA a ha
        rcases (hM' m hm).2 with rfl | rfl
        · exact ((tie_before_iff hord ha3 ha4 ha5 hp.1).1).2 ha2
        · exact ((tie_before_iff hord ha3 ha4 ha5 hq.1).1).2 (ha2.trans hpq')
      · refine (hE.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_
        obtain ⟨-, -, ha3, ha4, ha5⟩ := hB a ha
        exact ((tie_before_iff hord ha3 ha4 ha5 (hB b hb).2.2.1.1).1).2 hab
      · intro x hx b hb
        obtain ⟨-, hb2, hb3, hb4, hb5⟩ := hB b hb
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨-, ha2, ha3, ha4, ha5⟩ := hA x hx
          exact ((tie_before_iff hord ha3 ha4 ha5 hb3.1).1).2 ((ha2.trans hpq').trans hb2)
        · rcases (hM' x hx).2 with rfl | rfl
          · exact ((tie_before_iff hord hb3 hb4 hb5 hp.1).2).2 (hpq'.trans hb2)
          · exact ((tie_before_iff hord hb3 hb4 hb5 hq.1).2).2 hb2
    · constructor
      · intro hu
        rcases List.mem_append.1 hu with hu | hu
        · rcases List.mem_append.1 hu with hu | hu
          · obtain ⟨h1, -, h3, h4, h5⟩ := hA u hu
            rw [tie_genAt_eq hord ν h3 h4 h5]
            exact h1
          · exact (hM' u hu).1
        · obtain ⟨h1, -, h3, h4, h5⟩ := hB u hu
          rw [tie_genAt_eq hord ν h3 h4 h5]
          exact h1
      · intro hu
        by_cases hup : u = p
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_filter.2 ⟨by simp [hup], hu⟩))
        by_cases huq : u = q
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_filter.2 ⟨by simp [huq], hu⟩))
        have hin := h.tie0_isInner hu
        rw [tie_genAt_eq hord ν hin hup huq] at hu
        rcases tie_before_or hlt hpq hy hord hin hup huq hp.1 hq.1 with h1 | h1
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_filter.2 ⟨mem_events.2 hu, by simpa using h1⟩))
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨mem_events.2 hu, by simpa using h1⟩)

open Classical in
include hlt hpq hy hord in
/-- Two inner vertices `p` (below) and `q` on one sweep line of tilt `δ`, the other pairs of
points being passed in the same order at the smaller tilt `δ'`: the skeletons of the sweeps at
the two tilts agree along the events before `p` and along the events after `q`, and the two
vertices are exchanged. -/
theorem Valid.tie_skel_eq_filter (h : C.Valid δ ν) (hp : C.IsInner p) (hq : C.IsInner q) :
    skel δ ν C.edges C.boxes =
        skelOf δ ν C.edges C.boxes ((events δ ν C.edges C.boxes).filter fun u => Before δ u p) ++
          skelOf δ ν C.edges C.boxes [p, q] ++
          skelOf δ ν C.edges C.boxes ((events δ ν C.edges C.boxes).filter fun u => Before δ q u) ∧
      skel δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes =
        skelOf δ ν C.edges C.boxes ((events δ ν C.edges C.boxes).filter fun u => Before δ u p) ++
          skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p] ++
          skelOf δ ν C.edges C.boxes
            ((events δ ν C.edges C.boxes).filter fun u => Before δ q u) := by
  obtain ⟨e1, e2⟩ := h.tie_events_eq hlt hpq hy hord hp hq
  constructor
  · rw [skel_eq_skelOf]
    conv_lhs => rw [e1]
    unfold skelOf
    rw [List.filterMap_append, List.filterMap_append]
    congr 2
    exact tie0_skelOf_filter δ ν C.edges C.boxes [p, q]
  · rw [skel_eq_skelOf]
    conv_lhs => rw [e2]
    rw [← tie_skelOf_eq hord ν fun u hu => h.tie_of_mem_filter_before hpq hy hu,
      ← tie_skelOf_eq hord ν fun u hu => h.tie_of_mem_filter_after hpq hy hu]
    unfold skelOf
    rw [List.filterMap_append, List.filterMap_append]
    congr 2
    exact tie0_skelOf_filter δ' _ C.edges C.boxes [q, p]

open Classical in
include hlt hpq hy hord in
/-- At the smaller tilt the events passed before the upper one of the two tied vertices are the
events passed before the lower one at the larger tilt. -/
theorem Valid.tie_filter_events_eq (h : C.Valid δ ν) (hp : C.IsInner p) (hq : C.IsInner q) :
    ((events δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes).filter
      fun u => Before δ' u q) = (events δ ν C.edges C.boxes).filter fun u => Before δ u p := by
  have hpq' : Before δ p q := tie_before' hpq hy
  have hqp' : Before δ' q p := tie_before hlt hpq hy
  rw [(h.tie_events_eq hlt hpq hy hord hp hq).2, List.filter_append, List.filter_append]
  have h1 : ((events δ ν C.edges C.boxes).filter fun u => Before δ u p).filter
      (fun u => Before δ' u q) = (events δ ν C.edges C.boxes).filter fun u => Before δ u p := by
    refine List.filter_eq_self.2 fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := List.mem_filter.1 hu
    have hu2' : Before δ u p := by simpa using hu2
    have hin := h.tie0_isInner (mem_events.1 hu1)
    have hup : u ≠ p := by
      rintro rfl
      exact Before.irrefl δ u hu2'
    have huq : u ≠ q := by
      rintro rfl
      exact hu2'.asymm hpq'
    simpa using ((tie_before_iff hord hin hup huq hq.1).1).2 (hu2'.trans hpq')
  have h2 : ([q, p].filter fun u =>
      (genAt (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes u).isSome).filter
      (fun u => Before δ' u q) = [] := by
    refine List.filter_eq_nil_iff.2 fun u hu => ?_
    obtain ⟨hu1, -⟩ := List.mem_filter.1 hu
    rcases List.mem_cons.1 hu1 with rfl | hu1
    · simpa using Before.irrefl δ' u
    · rw [List.mem_singleton] at hu1
      subst hu1
      simpa using hqp'.asymm
  have h3 : ((events δ ν C.edges C.boxes).filter fun u => Before δ q u).filter
      (fun u => Before δ' u q) = [] := by
    refine List.filter_eq_nil_iff.2 fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := List.mem_filter.1 hu
    have hu2' : Before δ q u := by simpa using hu2
    have hin := h.tie0_isInner (mem_events.1 hu1)
    have hup : u ≠ p := by
      rintro rfl
      exact hu2'.asymm hpq'
    have huq : u ≠ q := by
      rintro rfl
      exact Before.irrefl δ u hu2'
    simpa using (((tie_before_iff hord hin hup huq hq.1).2).2 hu2').asymm
  rw [h1, h2, h3, List.append_nil, List.append_nil]

open Classical in
include hlt hpq hy hord in
/-- Two inner vertices `p` (below) and `q` on one sweep line of tilt `δ`, the other pairs of
points being passed in the same order at the smaller tilt `δ'`.  If the two words read at the
two vertices, in the two orders, from the strands reached before them have the same class, then
the sweeps at the two tilts have the same class. -/
theorem Valid.eqv_sweepAt_of_tie_of_mid (h : C.Valid δ ν) (hp : C.IsInner p) (hq : C.IsInner q)
    (hty : IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    (hty' : IsPath C.dom
      (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom) C.cod)
    (hmid : ∀ X₁ X₂ X₂', X₁ = foldState C.dom (skelOf δ ν C.edges C.boxes
        ((events δ ν C.edges C.boxes).filter fun u => Before δ u p)) →
      IsPath X₁ (foldWord X₁ (skelOf δ ν C.edges C.boxes [p, q])) X₂ →
      IsPath X₁ (foldWord X₁
        (skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p])) X₂' →
      Eqv X₁ X₂
        (foldWord X₁
          (skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p]))
        (foldWord X₁ (skelOf δ ν C.edges C.boxes [p, q]))) :
    Eqv C.dom C.cod
      (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom)
      (sweepAt δ ν C.edges C.boxes C.dom) := by
  obtain ⟨e1, e2⟩ := h.tie_skel_eq_filter hlt hpq hy hord hp hq
  unfold sweepAt at hty hty' ⊢
  rw [e1] at hty ⊢
  rw [e2] at hty' ⊢
  exact tie0_eqv_of_mid hty hty' fun X₂ X₂' => hmid _ X₂ X₂' rfl

end Tie

end Cfg

end Autonomous


end

section

/-!
## Two vertices on one sweep line that are joined by an edge

Two inner vertices `p` (below) and `q` of a configuration lie on one sweep line of tilt `δ`, and
the sweep lines of a smaller tilt `δ'` pass all other pairs of points in the same order; at the
tilt `δ` the vertex `p` is passed first, at the tilt `δ'` the vertex `q`.  This part treats the
case where an edge joins `p` and `q` (`Cfg.Valid.eqv_skelOf_of_tie_of_joins`): the parts of the
two sweeps that belong to the two vertices have the same class in the word category.

The edge that joins the two vertices lies on a sweep line of tilt `δ`, so it runs the other way
for the tilt `δ'` and its winding number goes up by one.  Both vertices are joints of a wire;
besides the joining edge each of them has one more edge, whose far end is passed before or after
the two vertices at both tilts.  No other edge passes between the two vertices, since it would
cross the joining edge.  There are four cases.

* Both far ends are passed before the vertices: the wire turns back; at the tilt `δ` there is
  a cap at `q` and nothing at `p`, at the tilt `δ'` a cap at `p` and nothing at `q`, and the
  two caps are the same slab.
* Both far ends are passed after the vertices: likewise with one cup.
* The far end at `p` is passed before and the far end at `q` after the vertices: nothing at
  the tilt `δ`; at the tilt `δ'` a cup at `q` followed by a cap at `p` at the next position,
  which cancel by a zig-zag relation.
* The far end at `p` is passed after and the far end at `q` before the vertices: at the tilt
  `δ` a cup at `p` followed by a cap at `q` at the previous position, which cancel by the other
  zig-zag relation; nothing at the tilt `δ'`.
-/

namespace Autonomous

universe u

open WordCat

variable {S : Signature.{u}}

/-! ### A cup and a cap that cancel -/

/-- A cup followed by a cap at the next position, in a word that is a path: the cap joins the
lower strand of the cup to the strand below it, and the two slabs cancel by a zig-zag
relation. -/
private theorem tieJ_steps_zig {T : Sig.{u}} {X Y : List T.Label} {a : ℕ} {x : T.Label}
    (hty : IsPath X (foldWord X [(a, Gen.cup x), (a + 1, Gen.cap x)]) Y) :
    Steps (foldWord X [(a, Gen.cup x), (a + 1, Gen.cap x)]) [] := by
  rw [isPath_foldWord_cons] at hty
  obtain ⟨-, hty⟩ := hty
  rw [isPath_foldWord_cons] at hty
  obtain ⟨h2, -⟩ := hty
  simp only [Gen.dom, Gen.cod, List.length_nil, List.length_cons, Nat.add_zero] at h2
  have ha : a < X.length := by
    have hlen := congrArg List.length h2
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil] at hlen
    omega
  obtain ⟨l, y, r, rfl, rfl⟩ : ∃ l y r, X = l ++ y :: r ∧ a = l.length :=
    ⟨X.take a, X[a], X.drop (a + 1), by rw [← List.drop_eq_getElem_cons ha, List.take_append_drop],
      (List.length_take_of_le ha.le).symm⟩
  have e1 : (l ++ y :: r).take l.length = l := List.take_left' rfl
  have e2 : (l ++ y :: r).drop l.length = y :: r := List.drop_left' rfl
  rw [e1, e2] at h2
  have e3 : (l ++ ([x, T.dual x] ++ y :: r)).take (l.length + 1) = l ++ [x] := by
    have e : l ++ ([x, T.dual x] ++ y :: r) = (l ++ [x]) ++ (T.dual x :: y :: r) := by simp
    rw [e]
    exact List.take_left' (by simp)
  have e4 : (l ++ ([x, T.dual x] ++ y :: r)).drop (l.length + 1 + 2) = r := by
    have e : l ++ ([x, T.dual x] ++ y :: r) = (l ++ [x, T.dual x, y]) ++ r := by simp
    rw [e]
    exact List.drop_left' (by simp)
  rw [e3, e4] at h2
  obtain rfl : y = x := by simpa using h2
  have w1 := foldWord_cons_append l (y :: r) (Gen.cup y) [(l.length + 1, Gen.cap y)]
  have w2 := foldWord_cons_append (l ++ [y]) r (Gen.cap y) []
  have e5 : l ++ ((Gen.cup y).cod ++ y :: r) = (l ++ [y]) ++ ((Gen.cap y).dom ++ r) := by
    simp [Gen.dom, Gen.cod]
  have e6 : (l ++ [y]).length = l.length + 1 := by simp
  rw [e6] at w2
  have w : foldWord (l ++ y :: r) [(l.length, Gen.cup y), (l.length + 1, Gen.cap y)] =
      [⟨l, Gen.cup y, y :: r⟩, ⟨l ++ [y], Gen.cap y, r⟩] := by
    have w1' : foldWord (l ++ y :: r) [(l.length, Gen.cup y), (l.length + 1, Gen.cap y)] =
        ⟨l, Gen.cup y, y :: r⟩ ::
          foldWord (l ++ ((Gen.cup y).cod ++ y :: r)) [(l.length + 1, Gen.cap y)] := w1
    rw [w1', e5, w2]
    rfl
  rw [w]
  have hstep := Step.mk [] [] (Basic.zig l r y)
  simp only [List.nil_append, List.append_nil] at hstep
  exact Relation.ReflTransGen.single hstep

/-- A cup followed by a cap at the previous position, in a word that is a path: the cap joins
the strand above the cup to its upper strand, and the two slabs cancel by a zig-zag relation,
provided that the strand is not its own dual. -/
private theorem tieJ_steps_zag {T : Sig.{u}} {X Y : List T.Label} {a : ℕ} {x : T.Label}
    (hx : T.dual x ≠ x)
    (hty : IsPath X (foldWord X [(a + 1, Gen.cup x), (a, Gen.cap x)]) Y) :
    Steps (foldWord X [(a + 1, Gen.cup x), (a, Gen.cap x)]) [] := by
  rw [isPath_foldWord_cons] at hty
  obtain ⟨-, hty⟩ := hty
  rw [isPath_foldWord_cons] at hty
  obtain ⟨h2, -⟩ := hty
  simp only [Gen.dom, Gen.cod, List.length_nil, List.length_cons, Nat.add_zero] at h2
  have hlen := congrArg List.length h2
  simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
    List.length_nil] at hlen
  have ha : a < X.length := by
    by_contra hna
    have hXa : X.length = a := by omega
    have e1 : X.take (a + 1) = X := List.take_of_length_le (by omega)
    have e2 : X.drop (a + 1) = [] := List.drop_of_length_le (by omega)
    rw [e1, e2] at h2
    have e3 : (X ++ ([x, T.dual x] ++ [])).take a = X := List.take_left' hXa
    have e4 : (X ++ ([x, T.dual x] ++ [])).drop (a + 2) = [] :=
      List.drop_of_length_le (by simp; omega)
    rw [e3, e4] at h2
    have h3 := List.append_cancel_left h2
    simp at h3
    exact hx h3.1.symm
  obtain ⟨l, y, r, rfl, rfl⟩ : ∃ l y r, X = l ++ y :: r ∧ a = l.length :=
    ⟨X.take a, X[a], X.drop (a + 1), by rw [← List.drop_eq_getElem_cons ha, List.take_append_drop],
      (List.length_take_of_le ha.le).symm⟩
  have e1 : (l ++ y :: r).take (l.length + 1) = l ++ [y] := by
    have e : l ++ y :: r = (l ++ [y]) ++ r := by simp
    rw [e]
    exact List.take_left' (by simp)
  have e2 : (l ++ y :: r).drop (l.length + 1) = r := by
    have e : l ++ y :: r = (l ++ [y]) ++ r := by simp
    rw [e]
    exact List.drop_left' (by simp)
  rw [e1, e2] at h2
  have e3 : (l ++ [y] ++ ([x, T.dual x] ++ r)).take l.length = l := by
    have e : l ++ [y] ++ ([x, T.dual x] ++ r) = l ++ (y :: x :: T.dual x :: r) := by simp
    rw [e]
    exact List.take_left' rfl
  have e4 : (l ++ [y] ++ ([x, T.dual x] ++ r)).drop (l.length + 2) = T.dual x :: r := by
    have e : l ++ [y] ++ ([x, T.dual x] ++ r) = (l ++ [y, x]) ++ (T.dual x :: r) := by simp
    rw [e]
    exact List.drop_left' (by simp)
  rw [e3, e4] at h2
  obtain rfl : y = T.dual x := by simpa using h2
  have w1 := foldWord_cons_append (l ++ [T.dual x]) r (Gen.cup x) [(l.length, Gen.cap x)]
  have w2 := foldWord_cons_append l (T.dual x :: r) (Gen.cap x) []
  have e5 : (l ++ [T.dual x]) ++ ((Gen.cup x).cod ++ r) =
      l ++ ((Gen.cap x).dom ++ T.dual x :: r) := by
    simp [Gen.dom, Gen.cod]
  have e6 : (l ++ [T.dual x]).length = l.length + 1 := by simp
  have e7 : (l ++ [T.dual x]) ++ ((Gen.cup x).dom ++ r) = l ++ T.dual x :: r := by
    simp [Gen.dom]
  rw [e6, e7] at w1
  have w : foldWord (l ++ T.dual x :: r) [(l.length + 1, Gen.cup x), (l.length, Gen.cap x)] =
      [⟨l ++ [T.dual x], Gen.cup x, r⟩, ⟨l, Gen.cap x, T.dual x :: r⟩] := by
    rw [w1, e5, w2]
    rfl
  rw [w]
  have hstep := Step.mk [] [] (Basic.zag l r x)
  simp only [List.nil_append, List.append_nil] at hstep
  exact Relation.ReflTransGen.single hstep


/-! ### The tie -/

/-- Two inner vertices `p` (below) and `q` of the configuration `C` lie on one sweep line of
tilt `δ`, and the sweep lines of the smaller tilt `δ'` pass every other pair of an inner vertex
and a vertex in the same order as those of tilt `δ`. -/
private structure TieJ (C : Cfg S) (δ δ' : ℝ) (p q : ℝ × ℝ) : Prop where
  lt : δ' < δ
  hp : C.IsInner p
  hq : C.IsInner q
  lev_eq : lev δ p = lev δ q
  snd_lt : p.2 < q.2
  ord : ∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
    (Before δ' u w ↔ Before δ u w)

variable {C : Cfg S} {δ δ' : ℝ} {ν : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- Of two distinct points, one is passed before the other exactly when the other is not passed
before it. -/
private theorem tieJ_before_iff_not {τ : ℝ} {u w : ℝ × ℝ} (huw : u ≠ w) :
    Before τ u w ↔ ¬ Before τ w u := by
  constructor
  · exact fun h => h.asymm
  · intro h
    rcases before_trichotomy τ u w with h1 | h1 | h1
    · exact h1
    · exact absurd h1 huw
    · exact absurd h1 h

/-- At the tilt `δ` the lower vertex is passed first. -/
private theorem TieJ.before (t : TieJ C δ δ' p q) : Before δ p q := Or.inr ⟨t.lev_eq, t.snd_lt⟩

/-- At the tilt `δ'` the upper vertex is passed first. -/
private theorem TieJ.before' (t : TieJ C δ δ' p q) : Before δ' q p :=
  before_of_lt_of_lev_eq t.lt t.lev_eq t.snd_lt

/-- The two tied vertices are distinct. -/
private theorem TieJ.ne (t : TieJ C δ δ' p q) : p ≠ q := fun h => by
  have h1 := t.snd_lt
  rw [h] at h1
  exact lt_irrefl _ h1

/-- The order of a vertex and an inner vertex, other than the tied pair, is the same at both
tilts. -/
private theorem TieJ.ord' (t : TieJ C δ δ' p q) {u w : ℝ × ℝ} (hu : C.IsInner u)
    (hw : C.IsVertex w) (h1 : ¬ (u = p ∧ w = q)) (h2 : ¬ (u = q ∧ w = p)) :
    Before δ' w u ↔ Before δ w u := by
  by_cases huw : u = w
  · subst huw
    exact iff_of_false (Before.irrefl _ _) (Before.irrefl _ _)
  · rw [tieJ_before_iff_not (Ne.symm huw), tieJ_before_iff_not (Ne.symm huw),
      t.ord u w hu hw h1 h2]

/-- A vertex other than the two tied ones is passed before both of them or after both of them,
at both tilts. -/
private theorem TieJ.side (t : TieJ C δ δ' p q) {w : ℝ × ℝ} (hw : C.IsVertex w) (hwp : w ≠ p)
    (hwq : w ≠ q) :
    (Before δ w q ↔ Before δ w p) ∧ (Before δ' w p ↔ Before δ w p) ∧
    (Before δ' w q ↔ Before δ w p) ∧ (Before δ p w ↔ ¬ Before δ w p) ∧
    (Before δ q w ↔ ¬ Before δ w p) ∧ (Before δ' p w ↔ ¬ Before δ w p) ∧
    (Before δ' q w ↔ ¬ Before δ w p) := by
  have a : Before δ' w p ↔ Before δ w p :=
    t.ord' t.hp hw (fun hh => hwq hh.2) (fun hh => t.ne hh.1)
  have b : Before δ' w q ↔ Before δ w q :=
    t.ord' t.hq hw (fun hh => t.ne hh.1.symm) (fun hh => hwp hh.2)
  have c : Before δ w q ↔ Before δ w p :=
    ⟨fun hh => a.1 ((b.2 hh).trans t.before'), fun hh => hh.trans t.before⟩
  refine ⟨c, a, b.trans c, tieJ_before_iff_not (Ne.symm hwp), ?_, ?_, ?_⟩
  · rw [tieJ_before_iff_not (Ne.symm hwq), c]
  · rw [tieJ_before_iff_not (Ne.symm hwp), a]
  · rw [tieJ_before_iff_not (Ne.symm hwq), b, c]

/-- No vertex other than the two tied ones lies on their sweep line of tilt `δ`. -/
private theorem TieJ.lev_ne (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {w : ℝ × ℝ}
    (hw : C.IsVertex w) (hwp : w ≠ p) (hwq : w ≠ q) : lev δ w ≠ lev δ p := by
  intro hl
  by_cases hi : C.IsIn w
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact (h.ins_before x hx p t.hp.1 t.hp.2.1).ne hl
  · by_cases ho : C.IsOut w
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      exact (h.outs_after x hx p t.hp.1 t.hp.2.2).ne' hl
    · have key := t.ord w p ⟨hw, hi, ho⟩ t.hp.1 (fun hh => hwp hh.1) (fun hh => hwq hh.1)
      rcases lt_trichotomy w.2 p.2 with h1 | h1 | h1
      · have b1 : Before δ w p := Or.inr ⟨hl, h1⟩
        have b2 : Before δ' p w := before_of_lt_of_lev_eq t.lt hl h1
        exact b2.asymm (key.2 b1)
      · refine hwp (Prod.ext ?_ h1)
        simp only [lev, h1] at hl
        linarith
      · have b1 : Before δ p w := Or.inr ⟨hl.symm, h1⟩
        have b2 : Before δ' w p := before_of_lt_of_lev_eq t.lt hl.symm h1
        exact b1.asymm (key.1 b2)

/-- A vertex other than the two tied ones that is passed before them lies on a lower sweep
line of tilt `δ`. -/
private theorem TieJ.lev_lt (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {w : ℝ × ℝ}
    (hw : C.IsVertex w) (hwp : w ≠ p) (hwq : w ≠ q) (hb : Before δ w p) : lev δ w < lev δ p :=
  hb.resolve_right fun hh => t.lev_ne h hw hwp hwq hh.1

/-- A vertex other than the two tied ones that is not passed before them lies on a higher sweep
line of tilt `δ`. -/
private theorem TieJ.lev_gt (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {w : ℝ × ℝ}
    (hw : C.IsVertex w) (hwp : w ≠ p) (hwq : w ≠ q) (hb : ¬ Before δ w p) :
    lev δ p < lev δ w :=
  ((tieJ_before_iff_not (Ne.symm hwp)).2 hb).resolve_right
    fun hh => t.lev_ne h hw hwp hwq hh.1.symm

/-- The cross product with the difference of the two tied vertices is a positive multiple of
the level. -/
private theorem TieJ.cross_sub (t : TieJ C δ δ' p q) (u : ℝ × ℝ) :
    cross u (q - p) = (q.2 - p.2) * lev δ u := by
  have hl := t.lev_eq
  simp only [lev] at hl
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub]
  linear_combination u.2 * hl


/-! ### Edges of a valid configuration -/

/-- The two ends of an edge of a valid configuration are distinct. -/
private theorem tieJ_src_ne_tgt {τ : ℝ} {μ : Edge S.Obj → ℤ} (h : C.Valid τ μ) {e : Edge S.Obj}
    (he : e ∈ C.edges) : e.src ≠ e.tgt := by
  intro hab
  have hr := h.runs e he
  rw [hab, sub_self] at hr
  have h0 : ¬ Fwd τ (0 : ℝ × ℝ) := by
    rintro (h0 | ⟨-, h0⟩)
    · simp [lev] at h0
    · simp at h0
  rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
  · exact h0 hr
  · rw [neg_zero] at hr
    exact h0 hr

/-- The winding number of an edge of a valid configuration is even exactly when its source is
passed before its target. -/
private theorem tieJ_even_iff {τ : ℝ} {μ : Edge S.Obj → ℤ} (h : C.Valid τ μ) {e : Edge S.Obj}
    (he : e ∈ C.edges) : Even (μ e) ↔ Before τ e.src e.tgt := by
  have hr := h.runs e he
  constructor
  · intro hev
    rcases hr with ⟨-, hr⟩ | ⟨hodd, -⟩
    · exact (fwd_sub_iff_before τ e.src e.tgt).1 hr
    · exact absurd hev (Int.not_even_iff_odd.2 hodd)
  · intro hb
    rcases hr with ⟨hev, -⟩ | ⟨-, hr⟩
    · exact hev
    · rw [neg_sub] at hr
      exact absurd ((fwd_sub_iff_before τ e.tgt e.src).1 hr) hb.asymm

/-- Two distinct edges of a valid configuration do not join the same two distinct points. -/
private theorem tieJ_eq_of_joins {τ : ℝ} {μ : Edge S.Obj → ℤ} (h : C.Valid τ μ)
    {e e' : Edge S.Obj} (he : e ∈ C.edges) (he' : e' ∈ C.edges) {a b : ℝ × ℝ} (hab : a ≠ b)
    (hj : e.Joins a b) (hj' : e'.Joins a b) : e = e' := by
  by_contra hne
  have hz : ((a.1 + 1 / 2 * (b.1 - a.1), a.2 + 1 / 2 * (b.2 - a.2)) : ℝ × ℝ) ∈ segment ℝ a b :=
    mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, rfl, rfl⟩
  have hseg : ∀ {f : Edge S.Obj}, f.Joins a b → segment ℝ f.src f.tgt = segment ℝ a b := by
    rintro f (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
  have hends := (h.planar e he e' he' hne _ (by rw [hseg hj]; exact hz)
    (by rw [hseg hj']; exact hz)).1
  have hza : a ≠ ((a.1 + 1 / 2 * (b.1 - a.1), a.2 + 1 / 2 * (b.2 - a.2)) : ℝ × ℝ) := by
    intro hh
    have e1 := congrArg Prod.fst hh
    have e2 := congrArg Prod.snd hh
    simp only at e1 e2
    exact hab (Prod.ext (by linarith) (by linarith))
  have hzb : b ≠ ((a.1 + 1 / 2 * (b.1 - a.1), a.2 + 1 / 2 * (b.2 - a.2)) : ℝ × ℝ) := by
    intro hh
    have e1 := congrArg Prod.fst hh
    have e2 := congrArg Prod.snd hh
    simp only at e1 e2
    exact hab (Prod.ext (by linarith) (by linarith))
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hends with h3 | h3
  · exact hza (h1.symm.trans h3)
  · exact hzb (h2.symm.trans h3)
  · exact hzb (h1.symm.trans h3)
  · exact hza (h2.symm.trans h3)

/-- At a point of a valid configuration that is not a box, where the edge `a` ends and the edge
`b` starts: the two edges carry the same object variable; when the wire passes through the
point, their winding numbers are equal and the point carries no generator; when both far ends
are passed before the point it carries a cap, and when both are passed after it, a cup. -/
private theorem tieJ_joint_core {τ : ℝ} {μ : Edge S.Obj → ℤ} (h : C.Valid τ μ)
    {a b : Edge S.Obj} (ha : a ∈ C.edges) (hb : b ∈ C.edges) (hab : a.tgt = b.src)
    (hbox : ¬ C.IsBox a.tgt) :
    b.obj = a.obj ∧
    ((Before τ a.src a.tgt ↔ ¬ Before τ b.tgt a.tgt) →
      μ a = μ b ∧ genAt μ C.edges C.boxes a.tgt = none) ∧
    (Before τ a.src a.tgt → Before τ b.tgt a.tgt →
      genAt μ C.edges C.boxes a.tgt = some (Gen.cap (a.obj, min (μ a) (μ b)))) ∧
    (¬ Before τ a.src a.tgt → ¬ Before τ b.tgt a.tgt →
      genAt μ C.edges C.boxes a.tgt = some (Gen.cup (a.obj, min (μ a) (μ b)))) := by
  obtain ⟨hin, hout⟩ := h.joint_inner a ha b hb hab
  obtain ⟨b', hb', h1, h2, h3⟩ := h.joint_tgt a ha hbox hin hout
  have hbb : b' = b := h.src_inj b' hb' b hb (h1.trans hab) (by rw [h1]; exact hbox)
  rw [hbb] at h1 h2 h3
  have hnum : μ b = μ a ∨ μ b = μ a + 1 ∨ μ b = μ a - 1 := by
    rcases h3 with h3 | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h3)
  have hgen : genAt μ C.edges C.boxes a.tgt = if μ a = μ b then none
      else if Even (μ a) then some (Gen.cap (a.obj, min (μ a) (μ b)))
      else some (Gen.cup (a.obj, min (μ a) (μ b))) :=
    genAt_of_joint hbox ha hb rfl h1
      (fun f hf hft => h.tgt_inj f hf a ha hft (by rw [hft]; exact hbox))
      (fun f hf hfs => h.src_inj f hf b hb (hfs.trans h1.symm) (by rw [hfs]; exact hbox))
  have hea : Even (μ a) ↔ Before τ a.src a.tgt := tieJ_even_iff h ha
  have heb : Even (μ b) ↔ ¬ Before τ b.tgt a.tgt := by
    rw [tieJ_even_iff h hb, h1]
    exact tieJ_before_iff_not (fun hh => tieJ_src_ne_tgt h hb (h1.trans hh))
  refine ⟨h2, fun hthr => ?_, fun h4 h5 => ?_, fun h4 h5 => ?_⟩
  · have hpar : Even (μ a) ↔ Even (μ b) := hea.trans (hthr.trans heb.symm)
    have heq : μ a = μ b := by
      rcases hnum with h6 | h6 | h6
      · exact h6.symm
      · rw [h6, Int.even_add_one] at hpar
        exact absurd hpar (by tauto)
      · rw [h6, Int.even_sub_one] at hpar
        exact absurd hpar (by tauto)
    exact ⟨heq, by rw [hgen, if_pos heq]⟩
  · have hne : μ a ≠ μ b := fun hh => (heb.1 (hh ▸ hea.2 h4)) h5
    rw [hgen, if_neg hne, if_pos (hea.2 h4)]
  · have hne : μ a ≠ μ b := fun hh => h4 (hea.1 (hh ▸ heb.2 h5))
    rw [hgen, if_neg hne, if_neg fun hh => h4 (hea.1 hh)]

/-- The two edges `e₁`, `e₂` at a point `y` of a valid configuration that is not a box, with
far ends `r₁`, `r₂`: they carry the same object variable; when one far end is passed before `y`
and the other after it, their winding numbers are equal and `y` carries no generator; when both
far ends are passed before `y` it carries a cap, and when both are passed after it, a cup. -/
private theorem tieJ_joint {τ : ℝ} {μ : Edge S.Obj → ℤ} (h : C.Valid τ μ) {y : ℝ × ℝ}
    (hy : ¬ C.IsBox y) {e₁ e₂ : Edge S.Obj} (h₁ : e₁ ∈ C.edges) (h₂ : e₂ ∈ C.edges)
    (hne : e₁ ≠ e₂) {r₁ r₂ : ℝ × ℝ} (hj₁ : e₁.Joins y r₁) (hj₂ : e₂.Joins y r₂) :
    e₂.obj = e₁.obj ∧
    ((Before τ r₁ y ↔ ¬ Before τ r₂ y) → μ e₁ = μ e₂ ∧ genAt μ C.edges C.boxes y = none) ∧
    (Before τ r₁ y → Before τ r₂ y →
      genAt μ C.edges C.boxes y = some (Gen.cap (e₁.obj, min (μ e₁) (μ e₂)))) ∧
    (¬ Before τ r₁ y → ¬ Before τ r₂ y →
      genAt μ C.edges C.boxes y = some (Gen.cup (e₁.obj, min (μ e₁) (μ e₂)))) := by
  rcases hj₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj₂ with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact absurd (h.src_inj e₁ h₁ e₂ h₂ (a1.trans b1.symm) (by rw [a1]; exact hy)) hne
  · -- `e₂` ends at `y` and `e₁` starts there
    subst b1 a2
    obtain ⟨c1, c2, c3, c4⟩ := tieJ_joint_core (μ := μ) h h₂ h₁ (b2.trans a1.symm)
      (by rw [b2]; exact hy)
    rw [b2] at c2 c3 c4
    refine ⟨c1.symm, fun hthr => ?_, fun h4 h5 => ?_, fun h4 h5 => ?_⟩
    · obtain ⟨d1, d2⟩ := c2 ⟨fun hb ha => hthr.1 ha hb,
        fun hna => by_contra fun hnb => hna (hthr.2 hnb)⟩
      exact ⟨d1.symm, d2⟩
    · rw [c3 h5 h4, c1, min_comm]
    · rw [c4 h5 h4, c1, min_comm]
  · -- `e₁` ends at `y` and `e₂` starts there
    subst a1 b2
    obtain ⟨c1, c2, c3, c4⟩ := tieJ_joint_core (μ := μ) h h₁ h₂ (a2.trans b1.symm)
      (by rw [a2]; exact hy)
    rw [a2] at c2 c3 c4
    exact ⟨c1, c2, c3, c4⟩
  · exact absurd (h.tgt_inj e₁ h₁ e₂ h₂ (a2.trans b2.symm) (by rw [a2]; exact hy)) hne


/-! ### The edges at the two tied vertices -/

/-- The winding number of an edge that joins the two tied vertices goes up by one between the
tilts `δ` and `δ'`. -/
private theorem TieJ.corr_joining (t : TieJ C δ δ' p q) {e₀ : Edge S.Obj}
    (hj : e₀.Joins p q) : corr δ δ' (e₀.tgt - e₀.src) = 1 := by
  have hiff : ¬ (Fwd δ (e₀.tgt - e₀.src) ↔ Fwd δ' (e₀.tgt - e₀.src)) := by
    rw [fwd_sub_iff_before, fwd_sub_iff_before]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact fun hh => t.before'.asymm (hh.1 t.before)
    · rw [h1, h2]
      exact fun hh => t.before.asymm (hh.2 t.before')
  unfold corr
  rw [if_neg hiff, if_pos t.lt]

/-- The winding number of an edge that joins one of the two tied vertices to another vertex is
the same for the tilts `δ` and `δ'`. -/
private theorem TieJ.corr_other (t : TieJ C δ δ' p q) {f : Edge S.Obj} {y r : ℝ × ℝ}
    (hy : y = p ∨ y = q) (hj : f.Joins y r) (hr : C.IsVertex r) (hrp : r ≠ p) (hrq : r ≠ q) :
    corr δ δ' (f.tgt - f.src) = 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := t.side hr hrp hrq
  have hiff : Fwd δ (f.tgt - f.src) ↔ Fwd δ' (f.tgt - f.src) := by
    rw [fwd_sub_iff_before, fwd_sub_iff_before]
    rcases hy with hy | hy <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hy]
    · rw [s4, s6]
    · rw [s2]
    · rw [s5, s7]
    · rw [s1, s3]
  unfold corr
  rw [if_pos hiff]

/-- Neither of the two tied vertices is a box when an edge joins them. -/
private theorem TieJ.not_isBox (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {e₀ : Edge S.Obj}
    (he₀ : e₀ ∈ C.edges) (hj : e₀.Joins p q) {y : ℝ × ℝ} (hy : y = p ∨ y = q) :
    ¬ C.IsBox y := by
  intro hb
  obtain ⟨b, hb', hby⟩ := List.mem_map.1 hb
  have hends : e₀.EndsAt b.1 := by
    rw [hby]
    rcases hy with hy | hy <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hy]
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h2
    · exact Or.inl h1
  refine h.box_side b hb' e₀ he₀ hends ?_
  rw [lev_sub]
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, t.lev_eq, sub_self]
  · rw [h1, h2, t.lev_eq, sub_self]

/-- At each of the two tied vertices there is exactly one edge besides the edge that joins
them, and its far end is another vertex. -/
private theorem TieJ.exists_other (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {e₀ : Edge S.Obj}
    (he₀ : e₀ ∈ C.edges) (hj : e₀.Joins p q) {y y' : ℝ × ℝ}
    (hy : (y = p ∧ y' = q) ∨ (y = q ∧ y' = p)) :
    ∃ f ∈ C.edges, ∃ r, f.Joins y r ∧ f ≠ e₀ ∧ C.IsVertex r ∧ r ≠ p ∧ r ≠ q ∧
      ∀ e ∈ C.edges, e.EndsAt y → e = e₀ ∨ e = f := by
  have hyin : C.IsInner y := by
    rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩
    · rw [hy]
      exact t.hp
    · rw [hy]
      exact t.hq
  have hbox : ¬ C.IsBox y := t.not_isBox h he₀ hj (hy.imp (fun hh => hh.1) fun hh => hh.1)
  have hj0 : e₀.Joins y y' := by
    rcases hy with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · rw [hy, hy']
      exact hj
    · rw [hy, hy']
      exact Or.symm hj
  have hyy : y ≠ y' := by
    rcases hy with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · rw [hy, hy']
      exact t.ne
    · rw [hy, hy']
      exact t.ne.symm
  have hpq : ∀ r : ℝ × ℝ, r ≠ y → r ≠ y' → r ≠ p ∧ r ≠ q := by
    intro r h1 h2
    rcases hy with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
    · exact ⟨hy ▸ h1, hy' ▸ h2⟩
    · exact ⟨hy' ▸ h2, hy ▸ h1⟩
  rcases hj0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the joining edge starts at `y`
    obtain ⟨a, ha, hat⟩ := h.joint_src e₀ he₀ (by rw [h1]; exact hbox)
      (by rw [h1]; exact hyin.2.1) (by rw [h1]; exact hyin.2.2)
    have hay : a.tgt = y := hat.trans h1
    have hne : a ≠ e₀ := by
      intro hh
      rw [hh] at hay
      exact tieJ_src_ne_tgt h he₀ (h1.trans hay.symm)
    have hjr : a.Joins y a.src := Or.inr ⟨rfl, hay⟩
    have hry : a.src ≠ y := fun hh => tieJ_src_ne_tgt h ha (hh.trans hay.symm)
    have hry' : a.src ≠ y' := fun hh =>
      hne (tieJ_eq_of_joins h ha he₀ hyy (hh ▸ hjr) (Or.inl ⟨h1, h2⟩))
    refine ⟨a, ha, a.src, hjr, hne, Or.inl ⟨a, ha, Or.inl rfl⟩, (hpq _ hry hry').1,
      (hpq _ hry hry').2, ?_⟩
    intro e he hends
    rcases hends with hs | ht
    · exact Or.inl (h.src_inj e he e₀ he₀ (hs.trans h1.symm) (by rw [hs]; exact hbox))
    · exact Or.inr (h.tgt_inj e he a ha (ht.trans hay.symm) (by rw [ht]; exact hbox))
  · -- the joining edge ends at `y`
    obtain ⟨b, hb, hbs, -, -⟩ := h.joint_tgt e₀ he₀ (by rw [h2]; exact hbox)
      (by rw [h2]; exact hyin.2.1) (by rw [h2]; exact hyin.2.2)
    have hby : b.src = y := hbs.trans h2
    have hne : b ≠ e₀ := by
      intro hh
      rw [hh] at hby
      exact tieJ_src_ne_tgt h he₀ (hby.trans h2.symm)
    have hjr : b.Joins y b.tgt := Or.inl ⟨hby, rfl⟩
    have hry : b.tgt ≠ y := fun hh => tieJ_src_ne_tgt h hb (hby.trans hh.symm)
    have hry' : b.tgt ≠ y' := fun hh =>
      hne (tieJ_eq_of_joins h hb he₀ hyy (hh ▸ hjr) (Or.inr ⟨h1, h2⟩))
    refine ⟨b, hb, b.tgt, hjr, hne, Or.inl ⟨b, hb, Or.inr rfl⟩, (hpq _ hry hry').1,
      (hpq _ hry hry').2, ?_⟩
    intro e he hends
    rcases hends with hs | ht
    · exact Or.inr (h.src_inj e he b hb (hs.trans hby.symm) (by rw [hs]; exact hbox))
    · exact Or.inl (h.tgt_inj e he e₀ he₀ (ht.trans h2.symm) (by rw [ht]; exact hbox))

/-! ### The edges that pass above the two tied vertices -/

/-- An edge that joins two points passes above a third one when that one is passed between the
two and lies on the right of the edge directed from its first end to its second end. -/
private theorem tieJ_passesAbove_iff {f : Edge S.Obj} {y r : ℝ × ℝ} (hj : f.Joins y r) (τ : ℝ)
    (z : ℝ × ℝ) :
    f.PassesAbove τ z ↔ (Before τ y z ∧ Before τ z r ∧ cross (r - y) (z - y) < 0) ∨
      (Before τ r z ∧ Before τ z y ∧ cross (y - r) (z - r) < 0) := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold Edge.PassesAbove
    rw [h1, h2]
  · unfold Edge.PassesAbove
    rw [h1, h2]
    exact or_comm

/-- An edge does not pass above its own ends. -/
private theorem tieJ_not_passesAbove {f : Edge S.Obj} {x : ℝ × ℝ} (hf : f.EndsAt x) (τ : ℝ) :
    ¬ f.PassesAbove τ x := by
  rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> rcases hf with hf | hf
  · exact Before.irrefl τ x (hf ▸ h1)
  · exact Before.irrefl τ x (hf ▸ h2)
  · exact Before.irrefl τ x (hf ▸ h2)
  · exact Before.irrefl τ x (hf ▸ h1)

/-- The other edge at the lower tied vertex does not pass above the upper one, at either
tilt. -/
private theorem TieJ.not_passesAbove_lower (t : TieJ C δ δ' p q) (h : C.Valid δ ν)
    {f : Edge S.Obj} {r : ℝ × ℝ} (hj : f.Joins p r) (hr : C.IsVertex r) (hrp : r ≠ p)
    (hrq : r ≠ q) : ¬ f.PassesAbove δ q ∧ ¬ f.PassesAbove δ' q := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := t.side hr hrp hrq
  have ht : 0 < q.2 - p.2 := sub_pos.2 t.snd_lt
  constructor
  · rw [tieJ_passesAbove_iff hj]
    rintro (⟨-, h2, h3⟩ | ⟨-, h2, -⟩)
    · have hl := t.lev_gt h hr hrp hrq (s5.1 h2)
      rw [t.cross_sub, lev_sub] at h3
      nlinarith
    · exact t.before.asymm h2
  · rw [tieJ_passesAbove_iff hj]
    rintro (⟨h1, -, -⟩ | ⟨h1, -, h3⟩)
    · exact t.before'.asymm h1
    · have hl := t.lev_lt h hr hrp hrq (s3.1 h1)
      have e : cross (p - r) (q - r) = (q.2 - p.2) * lev δ (p - r) := by
        rw [← t.cross_sub]
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [e, lev_sub] at h3
      nlinarith

/-- The other edge at the upper tied vertex passes above the lower one at the tilt `δ` exactly
when its far end is passed before them, and at the tilt `δ'` exactly when it is passed after
them. -/
private theorem TieJ.passesAbove_upper (t : TieJ C δ δ' p q) (h : C.Valid δ ν)
    {f : Edge S.Obj} {r : ℝ × ℝ} (hj : f.Joins q r) (hr : C.IsVertex r) (hrp : r ≠ p)
    (hrq : r ≠ q) :
    (f.PassesAbove δ p ↔ Before δ r p) ∧ (f.PassesAbove δ' p ↔ ¬ Before δ r p) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := t.side hr hrp hrq
  have ht : 0 < q.2 - p.2 := sub_pos.2 t.snd_lt
  constructor
  · rw [tieJ_passesAbove_iff hj]
    constructor
    · rintro (⟨h1, -, -⟩ | ⟨h1, -, -⟩)
      · exact absurd h1 t.before.asymm
      · exact h1
    · intro hb
      refine Or.inr ⟨hb, t.before, ?_⟩
      have hl := t.lev_lt h hr hrp hrq hb
      have e : cross (q - r) (p - r) = -((q.2 - p.2) * lev δ (q - r)) := by
        rw [← t.cross_sub]
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [e, lev_sub, ← t.lev_eq]
      nlinarith
  · rw [tieJ_passesAbove_iff hj]
    constructor
    · rintro (⟨-, h2, -⟩ | ⟨-, h2, -⟩)
      · exact s6.1 h2
      · exact absurd h2 t.before'.asymm
    · intro hb
      refine Or.inl ⟨t.before', s6.2 hb, ?_⟩
      have hl := t.lev_gt h hr hrp hrq hb
      have e : cross (r - q) (p - q) = -((q.2 - p.2) * lev δ (r - q)) := by
        rw [← t.cross_sub]
        simp only [cross, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [e, lev_sub, ← t.lev_eq]
      nlinarith


/-- No other edge passes between the two tied vertices when an edge joins them: a point of the
sweep line of the two vertices that lies strictly on the right of another edge, whose ends are
passed before and after the two vertices, cannot be followed by a point on its left. -/
private theorem TieJ.cross_aux (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {e e₀ : Edge S.Obj}
    (he : e ∈ C.edges) (he₀ : e₀ ∈ C.edges) (hj : e₀.Joins p q) (hep : ¬ e.EndsAt p)
    (heq : ¬ e.EndsAt q) {a b : ℝ × ℝ}
    (hab : (a = e.src ∧ b = e.tgt) ∨ (a = e.tgt ∧ b = e.src)) (ha : lev δ a < lev δ p)
    (hb : lev δ p < lev δ b) {x y : ℝ × ℝ} (hxy : (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hx : cross (b - a) (x - a) < 0) : cross (b - a) (y - a) < 0 := by
  by_contra hy
  rw [not_lt] at hy
  obtain ⟨cx, hcx⟩ : ∃ c, c = cross (b - a) (x - a) := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ c, c = cross (b - a) (y - a) := ⟨_, rfl⟩
  rw [← hcx] at hx
  rw [← hcy] at hy
  have hd : cx - cy < 0 := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = cx / (cx - cy) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg_of_nonpos hx.le hd.le
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one_of_neg hd]
    linarith
  have hsd : s * (cx - cy) = cx := by
    rw [hs]
    exact div_mul_cancel₀ _ hd.ne
  have hzxy : ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) ∈ segment ℝ x y :=
    mem_segment_iff_exists.2 ⟨s, hs0, hs1, rfl, rfl⟩
  have hlx : lev δ x = lev δ p := by
    rcases hxy with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, t.lev_eq]
  have hly : lev δ y = lev δ p := by
    rcases hxy with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1, t.lev_eq]
    · rw [h1]
  have hlz : lev δ ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) = lev δ p := by
    simp only [lev] at hlx hly ⊢
    linear_combination (1 - s) * hlx + s * hly
  have hcz : cross (b - a) (((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) - a) =
      0 := by
    have e1 : cross (b - a) (((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) - a) =
        cx + s * (cy - cx) := by
      rw [hcx, hcy]
      simp only [cross, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e1]
    linarith
  have hzab := perturb_mem_segment_of_cross_eq_zero (δ := δ) (by rw [hlz]; exact ha)
    (by rw [hlz]; exact hb) hcz
  have hne : e ≠ e₀ := by
    intro hh
    rw [hh] at hep
    exact hep (hj.elim (fun h1 => Or.inl h1.1) fun h1 => Or.inr h1.2)
  have hze : ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) ∈
      segment ℝ e.src e.tgt := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hzab
    · rw [← h1, ← h2, segment_symm]
      exact hzab
  have hzpq : ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) ∈ segment ℝ p q := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hzxy
    · rw [← h1, ← h2, segment_symm]
      exact hzxy
  have hze₀ : ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) ∈
      segment ℝ e₀.src e₀.tgt := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hzpq
    · rw [h1, h2, segment_symm]
      exact hzpq
  obtain ⟨h3, h4⟩ := h.planar e he e₀ he₀ hne _ hze hze₀
  have hz : p = ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) ∨
      q = ((x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2)) : ℝ × ℝ) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h4 with h5 | h5
    · exact Or.inl (h1.symm.trans h5)
    · exact Or.inr (h2.symm.trans h5)
    · exact Or.inr (h1.symm.trans h5)
    · exact Or.inl (h2.symm.trans h5)
  rcases hz with hz | hz
  · rw [← hz] at h3
    exact hep h3
  · rw [← hz] at h3
    exact heq h3

/-- An edge that ends at neither of the two tied vertices passes above both of them or above
none of them, at both tilts, when an edge joins them. -/
private theorem TieJ.passesAbove_other (t : TieJ C δ δ' p q) (h : C.Valid δ ν)
    {e e₀ : Edge S.Obj} (he : e ∈ C.edges) (he₀ : e₀ ∈ C.edges) (hj : e₀.Joins p q)
    (hep : ¬ e.EndsAt p) (heq : ¬ e.EndsAt q) :
    (e.PassesAbove δ p ↔ e.PassesAbove δ q) ∧ (e.PassesAbove δ' p ↔ e.PassesAbove δ q) ∧
      (e.PassesAbove δ' q ↔ e.PassesAbove δ q) := by
  have hva : C.IsVertex e.src := Or.inl ⟨e, he, Or.inl rfl⟩
  have hvb : C.IsVertex e.tgt := Or.inl ⟨e, he, Or.inr rfl⟩
  have hap : e.src ≠ p := fun hh => hep (Or.inl hh)
  have haq : e.src ≠ q := fun hh => heq (Or.inl hh)
  have hbp : e.tgt ≠ p := fun hh => hep (Or.inr hh)
  have hbq : e.tgt ≠ q := fun hh => heq (Or.inr hh)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := t.side hva hap haq
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := t.side hvb hbp hbq
  have key : e.PassesAbove δ p ↔ e.PassesAbove δ q := by
    simp only [Edge.PassesAbove, a1, b1, a5, b5, a4, b4]
    refine or_congr (and_congr_right fun hA => and_congr_right fun hB => ?_)
      (and_congr_right fun hB => and_congr_right fun hA => ?_)
    · have la := t.lev_lt h hva hap haq hA
      have lb := t.lev_gt h hvb hbp hbq hB
      exact ⟨t.cross_aux h he he₀ hj hep heq (Or.inl ⟨rfl, rfl⟩) la lb (Or.inl ⟨rfl, rfl⟩),
        t.cross_aux h he he₀ hj hep heq (Or.inl ⟨rfl, rfl⟩) la lb (Or.inr ⟨rfl, rfl⟩)⟩
    · have lb := t.lev_lt h hvb hbp hbq hB
      have la := t.lev_gt h hva hap haq hA
      exact ⟨t.cross_aux h he he₀ hj hep heq (Or.inr ⟨rfl, rfl⟩) lb la (Or.inl ⟨rfl, rfl⟩),
        t.cross_aux h he he₀ hj hep heq (Or.inr ⟨rfl, rfl⟩) lb la (Or.inr ⟨rfl, rfl⟩)⟩
  refine ⟨key, ?_, ?_⟩
  · rw [← key]
    simp only [Edge.PassesAbove, a2, b2, a6, b6, a4, b4]
  · simp only [Edge.PassesAbove, a3, b3, a7, b7, a1, b1, a5, b5]

open Classical in
/-- The number of members of a list without repetitions that have a property `P`, when `P`
agrees with a property `Q` on all members but one, which does not have the property `Q`. -/
private theorem tieJ_countP_add {α : Type u} {l : List α} (hnd : l.Nodup) {f : α} (hf : f ∈ l)
    {P Q : α → Prop} (hPQ : ∀ e ∈ l, e ≠ f → (P e ↔ Q e)) (hQ : ¬ Q f) :
    l.countP (fun e => decide (P e)) =
      l.countP (fun e => decide (Q e)) + if P f then 1 else 0 := by
  have hperm := List.perm_cons_erase hf
  rw [hperm.countP_eq, hperm.countP_eq, List.countP_cons, List.countP_cons]
  have h1 : (l.erase f).countP (fun e => decide (P e)) =
      (l.erase f).countP (fun e => decide (Q e)) := by
    refine List.countP_congr fun e he => ?_
    have hmem := List.mem_of_mem_erase he
    have hne : e ≠ f := fun hh => by
      rw [hh] at he
      exact (List.Nodup.not_mem_erase hnd) he
    simp only [decide_eq_true_eq]
    exact hPQ e hmem hne
  rw [h1]
  simp [hQ]


open Classical in
/-- The numbers of edges that pass above the two tied vertices when an edge joins them: the
same edges pass above both at both tilts, except that the other edge at the upper vertex
passes above the lower one at the tilt `δ` when its far end is passed before them, and at the
tilt `δ'` when it is passed after them. -/
private theorem TieJ.above_eq (t : TieJ C δ δ' p q) (h : C.Valid δ ν) {e₀ fp fq : Edge S.Obj}
    (he₀ : e₀ ∈ C.edges) (hj : e₀.Joins p q) {rp rq : ℝ × ℝ} (hfq : fq ∈ C.edges)
    (hjp : fp.Joins p rp) (hjq : fq.Joins q rq) (hrp : C.IsVertex rp) (hrpp : rp ≠ p)
    (hrpq : rp ≠ q) (hrq : C.IsVertex rq) (hrqp : rq ≠ p) (hrqq : rq ≠ q)
    (hup : ∀ e ∈ C.edges, e.EndsAt p → e = e₀ ∨ e = fp)
    (huq : ∀ e ∈ C.edges, e.EndsAt q → e = e₀ ∨ e = fq) :
    above δ' C.edges q = above δ C.edges q ∧
    above δ C.edges p = above δ C.edges q + (if Before δ rq p then 1 else 0) ∧
    above δ' C.edges p = above δ C.edges q + (if Before δ rq p then 0 else 1) := by
  have he₀p : e₀.EndsAt p := hj.elim (fun h1 => Or.inl h1.1) fun h1 => Or.inr h1.2
  have he₀q : e₀.EndsAt q := hj.elim (fun h1 => Or.inr h1.2) fun h1 => Or.inl h1.1
  have hfqq : fq.EndsAt q := hjq.elim (fun h1 => Or.inl h1.1) fun h1 => Or.inr h1.2
  obtain ⟨k1, k2⟩ := t.not_passesAbove_lower h hjp hrp hrpp hrpq
  obtain ⟨k3, k4⟩ := t.passesAbove_upper h hjq hrq hrqp hrqq
  have F1 : ∀ e ∈ C.edges, (e.PassesAbove δ' q ↔ e.PassesAbove δ q) := by
    intro e he
    by_cases heq : e.EndsAt q
    · exact iff_of_false (tieJ_not_passesAbove heq δ') (tieJ_not_passesAbove heq δ)
    · by_cases hep : e.EndsAt p
      · rcases hup e he hep with hh | hh
        · rw [hh] at heq
          exact absurd he₀q heq
        · rw [hh]
          exact iff_of_false k2 k1
      · exact (t.passesAbove_other h he he₀ hj hep heq).2.2
  have F2 : ∀ e ∈ C.edges, e ≠ fq → ((e.PassesAbove δ p ↔ e.PassesAbove δ q) ∧
      (e.PassesAbove δ' p ↔ e.PassesAbove δ q)) := by
    intro e he hne
    by_cases hep : e.EndsAt p
    · have hq : ¬ e.PassesAbove δ q := by
        rcases hup e he hep with hh | hh
        · rw [hh]
          exact tieJ_not_passesAbove he₀q δ
        · rw [hh]
          exact k1
      exact ⟨iff_of_false (tieJ_not_passesAbove hep δ) hq,
        iff_of_false (tieJ_not_passesAbove hep δ') hq⟩
    · by_cases heq : e.EndsAt q
      · rcases huq e he heq with hh | hh
        · rw [hh] at hep
          exact absurd he₀p hep
        · exact absurd hh hne
      · have h3 := t.passesAbove_other h he he₀ hj hep heq
        exact ⟨h3.1, h3.2.1⟩
  have hQ : ¬ fq.PassesAbove δ q := tieJ_not_passesAbove hfqq δ
  refine ⟨?_, ?_, ?_⟩
  · unfold above
    refine List.countP_congr fun e he => ?_
    simp only [decide_eq_true_eq]
    exact F1 e he
  · unfold above
    rw [tieJ_countP_add h.edges_nodup hfq (fun e he hne => (F2 e he hne).1) hQ]
    congr 1
    exact if_congr k3 rfl rfl
  · unfold above
    rw [tieJ_countP_add h.edges_nodup hfq (fun e he hne => (F2 e he hne).2) hQ]
    congr 1
    rw [if_congr k4 rfl rfl, ite_not]

/-! ### The generators at the two tied vertices -/

/-- The generator at the lower tied vertex when an edge joins the two: when the far end of its
other edge is passed before the vertices, none at the tilt `δ` and a cap at the tilt `δ'`;
otherwise a cup at the tilt `δ` and none at the tilt `δ'`. -/
private theorem TieJ.genAt_lower (t : TieJ C δ δ' p q) (h : C.Valid δ ν)
    {ν' : Edge S.Obj → ℤ} (hν' : ∀ e, ν' e = ν e + corr δ δ' (e.tgt - e.src))
    (h' : C.Valid δ' ν') {e₀ f : Edge S.Obj} (he₀ : e₀ ∈ C.edges) (hf : f ∈ C.edges)
    (hne : f ≠ e₀) (hj : e₀.Joins p q) {r : ℝ × ℝ} (hjr : f.Joins p r) (hr : C.IsVertex r)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    (Before δ r p → genAt ν C.edges C.boxes p = none ∧
      genAt ν' C.edges C.boxes p = some (Gen.cap (e₀.obj, ν e₀))) ∧
    (¬ Before δ r p → genAt ν C.edges C.boxes p = some (Gen.cup (e₀.obj, ν e₀)) ∧
      genAt ν' C.edges C.boxes p = none) := by
  have hbox := t.not_isBox h he₀ hj (Or.inl rfl)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := t.side hr hrp hrq
  obtain ⟨-, A1, -, A3⟩ := tieJ_joint (μ := ν) h hbox he₀ hf (Ne.symm hne) hj hjr
  obtain ⟨-, B1, B2, -⟩ := tieJ_joint (μ := ν') h' hbox he₀ hf (Ne.symm hne) hj hjr
  have n0 : ν' e₀ = ν e₀ + 1 := by rw [hν', t.corr_joining hj]
  have nf : ν' f = ν f := by rw [hν', t.corr_other (Or.inl rfl) hjr hr hrp hrq, add_zero]
  constructor
  · intro hb
    obtain ⟨e1, g1⟩ := A1 (iff_of_false t.before.asymm (not_not.2 hb))
    refine ⟨g1, ?_⟩
    have hmin : min (ν' e₀) (ν' f) = ν e₀ := by
      rw [n0, nf, ← e1]
      exact min_eq_right (by omega)
    rw [B2 t.before' (s2.2 hb), hmin]
  · intro hb
    obtain ⟨e1, g1⟩ := B1 (iff_of_true t.before' fun hh => hb (s2.1 hh))
    refine ⟨?_, g1⟩
    have hmin : min (ν e₀) (ν f) = ν e₀ := by
      rw [← nf, ← e1, n0]
      exact min_eq_left (by omega)
    rw [A3 t.before.asymm hb, hmin]

/-- The generator at the upper tied vertex when an edge joins the two: when the far end of its
other edge is passed before the vertices, a cap at the tilt `δ` and none at the tilt `δ'`;
otherwise none at the tilt `δ` and a cup at the tilt `δ'`. -/
private theorem TieJ.genAt_upper (t : TieJ C δ δ' p q) (h : C.Valid δ ν)
    {ν' : Edge S.Obj → ℤ} (hν' : ∀ e, ν' e = ν e + corr δ δ' (e.tgt - e.src))
    (h' : C.Valid δ' ν') {e₀ f : Edge S.Obj} (he₀ : e₀ ∈ C.edges) (hf : f ∈ C.edges)
    (hne : f ≠ e₀) (hj : e₀.Joins p q) {r : ℝ × ℝ} (hjr : f.Joins q r) (hr : C.IsVertex r)
    (hrp : r ≠ p) (hrq : r ≠ q) :
    (Before δ r p → genAt ν C.edges C.boxes q = some (Gen.cap (e₀.obj, ν e₀)) ∧
      genAt ν' C.edges C.boxes q = none) ∧
    (¬ Before δ r p → genAt ν C.edges C.boxes q = none ∧
      genAt ν' C.edges C.boxes q = some (Gen.cup (e₀.obj, ν e₀))) := by
  have hbox := t.not_isBox h he₀ hj (Or.inr rfl)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := t.side hr hrp hrq
  obtain ⟨-, A1, A2, -⟩ := tieJ_joint (μ := ν) h hbox he₀ hf (Ne.symm hne) (Or.symm hj) hjr
  obtain ⟨-, B1, -, B3⟩ := tieJ_joint (μ := ν') h' hbox he₀ hf (Ne.symm hne) (Or.symm hj) hjr
  have n0 : ν' e₀ = ν e₀ + 1 := by rw [hν', t.corr_joining hj]
  have nf : ν' f = ν f := by rw [hν', t.corr_other (Or.inr rfl) hjr hr hrp hrq, add_zero]
  constructor
  · intro hb
    obtain ⟨e1, g1⟩ := B1 (iff_of_false t.before'.asymm (not_not.2 (s3.2 hb)))
    refine ⟨?_, g1⟩
    have hmin : min (ν e₀) (ν f) = ν e₀ := by
      rw [← nf, ← e1, n0]
      exact min_eq_left (by omega)
    rw [A2 t.before (s1.2 hb), hmin]
  · intro hb
    obtain ⟨e1, g1⟩ := A1 (iff_of_true t.before fun hh => hb (s1.1 hh))
    refine ⟨g1, ?_⟩
    have hmin : min (ν' e₀) (ν' f) = ν e₀ := by
      rw [n0, nf, ← e1]
      exact min_eq_right (by omega)
    rw [B3 t.before'.asymm (fun hh => hb (s3.1 hh)), hmin]

/-! ### The theorem -/

/-- Two inner vertices `p` (below) and `q` of a configuration lie on one sweep line of tilt
`δ` and are joined by an edge, the configuration is valid for the tilt `δ` and for a smaller
tilt `δ'` with the winding numbers counted accordingly, and the sweep lines of the two tilts
pass all other pairs of points in the same order.  Then the parts of the two sweeps that
belong to the two vertices (first `q`, then `p` at the tilt `δ'`; first `p`, then `q` at the
tilt `δ`), started from the same list of strands, have the same class in the word category as
soon as both are paths: they are the same slab (a cap or a cup), or one of them is empty and
the other one is a cup and a cap that cancel by a zig-zag relation. -/
theorem Cfg.Valid.eqv_skelOf_of_tie_of_joins {C : Cfg S} {δ δ' : ℝ} {ν : Edge S.Obj → ℤ}
    (hlt : δ' < δ) (h : C.Valid δ ν)
    (h' : C.Valid δ' (fun e => ν e + corr δ δ' (e.tgt - e.src))) {p q : ℝ × ℝ}
    (hp : C.IsInner p) (hq : C.IsInner q) (hpq : lev δ p = lev δ q) (hy : p.2 < q.2)
    (hord : ∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
      (Before δ' u w ↔ Before δ u w))
    {e₀ : Edge S.Obj} (he₀ : e₀ ∈ C.edges) (hj : e₀.Joins p q) {X1 X2 X2' : List (S.Obj × ℤ)}
    (hty : IsPath X1 (foldWord X1 (skelOf δ ν C.edges C.boxes [p, q])) X2)
    (hty' : IsPath X1 (foldWord X1
      (skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p])) X2') :
    Eqv X1 X2
      (foldWord X1 (skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p]))
      (foldWord X1 (skelOf δ ν C.edges C.boxes [p, q])) := by
  classical
  have t : TieJ C δ δ' p q := ⟨hlt, hp, hq, hpq, hy, hord⟩
  obtain ⟨fp, hfp, rp, hjp, hnep, hrp, hrpp, hrpq, hup⟩ :=
    t.exists_other h he₀ hj (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨fq, hfq, rq, hjq, hneq, hrq, hrqp, hrqq, huq⟩ :=
    t.exists_other h he₀ hj (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨P1, P2⟩ := t.genAt_lower h (fun _ => rfl) h' he₀ hfp hnep hj hjp hrp hrpp hrpq
  obtain ⟨Q1, Q2⟩ := t.genAt_upper h (fun _ => rfl) h' he₀ hfq hneq hj hjq hrq hrqp hrqq
  obtain ⟨c1, c2, c3⟩ := t.above_eq h he₀ hj hfq hjp hjq hrp hrpp hrpq hrq hrqp hrqq hup huq
  by_cases hbp : Before δ rp p <;> by_cases hbq : Before δ rq p
  · -- both far ends are passed before: the same cap
    obtain ⟨g1, g2⟩ := P1 hbp
    obtain ⟨g3, g4⟩ := Q1 hbq
    rw [if_pos hbq] at c2 c3
    have e1 : skelOf δ ν C.edges C.boxes [p, q] =
        [(above δ C.edges q, Gen.cap (e₀.obj, ν e₀))] := by
      simp [skelOf, g1, g3]
    have e2 : skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p] =
        [(above δ C.edges q, Gen.cap (e₀.obj, ν e₀))] := by
      simp [skelOf, g2, g4, c3]
    rw [e1] at hty ⊢
    rw [e2]
    exact Eqv.refl hty
  · -- the lower vertex is reached from before, the upper one is left to after: a zig-zag
    obtain ⟨g1, g2⟩ := P1 hbp
    obtain ⟨g3, g4⟩ := Q2 hbq
    rw [if_neg hbq] at c2 c3
    have e1 : skelOf δ ν C.edges C.boxes [p, q] = [] := by
      simp [skelOf, g1, g3]
    have e2 : skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p] =
        [(above δ C.edges q, Gen.cup (e₀.obj, ν e₀)),
          (above δ C.edges q + 1, Gen.cap (e₀.obj, ν e₀))] := by
      simp [skelOf, g2, g4, c1, c3]
    rw [e1] at hty ⊢
    rw [e2] at hty' ⊢
    have hsteps := tieJ_steps_zig hty'
    have hX : X1 = X2 := hty
    have hX' : X1 = X2' := Steps.isPath hsteps hty'
    rw [← hX'.symm.trans hX] at hty ⊢
    exact Eqv.of_steps hsteps hty'
  · -- the lower vertex is left to after, the upper one is reached from before: a zig-zag
    obtain ⟨g1, g2⟩ := P2 hbp
    obtain ⟨g3, g4⟩ := Q1 hbq
    rw [if_pos hbq] at c2 c3
    have e1 : skelOf δ ν C.edges C.boxes [p, q] =
        [(above δ C.edges q + 1, Gen.cup (e₀.obj, ν e₀)),
          (above δ C.edges q, Gen.cap (e₀.obj, ν e₀))] := by
      simp [skelOf, g1, g3, c2]
    have e2 : skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p] =
        [] := by
      simp [skelOf, g2, g4]
    rw [e1] at hty ⊢
    rw [e2]
    have hx : S.wordSig.dual (e₀.obj, ν e₀) ≠ (e₀.obj, ν e₀) := by
      intro hh
      have h1 : ν e₀ + 1 = ν e₀ := congrArg Prod.snd hh
      omega
    exact (Eqv.of_steps (tieJ_steps_zag hx hty) hty).symm
  · -- both far ends are passed after: the same cup
    obtain ⟨g1, g2⟩ := P2 hbp
    obtain ⟨g3, g4⟩ := Q2 hbq
    rw [if_neg hbq] at c2 c3
    have e1 : skelOf δ ν C.edges C.boxes [p, q] =
        [(above δ C.edges q, Gen.cup (e₀.obj, ν e₀))] := by
      simp [skelOf, g1, g3, c2]
    have e2 : skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes [q, p] =
        [(above δ C.edges q, Gen.cup (e₀.obj, ν e₀))] := by
      simp [skelOf, g2, g4, c1]
    rw [e1] at hty ⊢
    rw [e2]
    exact Eqv.refl hty

end Autonomous


end

section

/-!
## Two vertices on one sweep line that are not joined by an edge, and the theorem

When no edge joins the two vertices `p` and `q`, the two slabs are interchanged.  The numbers
of edges passing above the two vertices are compared edge by edge: the same edges pass above
`q` for the two tilts; above `p` pass, for both
tilts, a common set of edges that contains the edges above `q`, and in addition the edges at `q`
whose other end lies on a lower level (tilt `δ`) or on a higher level (tilt `δ'`); these are as
many as the inputs and the outputs of the generator of `q`.  That the slab of `q` fits the
strands reached before the two vertices comes from the static theorem at the generic tilt `δ'`.
-/

namespace Autonomous

universe u

open WordCat


section Words

variable {T : Sig.{u}}

/-- A word of slabs has at most one target. -/
private theorem isPath_unique {X Y Y' : List T.Label} {w : List (Slab T)}
    (h : IsPath X w Y) (h' : IsPath X w Y') : Y = Y' := by
  induction w generalizing X with
  | nil => exact h.symm.trans h'
  | cons s w ih => exact ih h.2 h'.2

/-- A typed word has the same class as a typed word that it rewrites to. -/
private theorem eqv_of_steps {X Y Z : List T.Label} {w w' : List (Slab T)} (hs : Steps w' w)
    (h' : IsPath X w' Z) (h : IsPath X w Y) : Eqv X Y w' w := by
  obtain rfl := isPath_unique (Steps.isPath hs h') h
  exact Eqv.of_steps hs h'

/-- One basic relation is a sequence of rewriting steps. -/
private theorem steps_of_basic {w w' : List (Slab T)} (h : Basic w w') : Steps w w' := by
  have := Step.mk [] [] h
  simp only [List.nil_append, List.append_nil] at this
  exact Relation.ReflTransGen.single this

/-- The first strands of a list split in three parts. -/
private theorem take_add3 {α : Type*} (l d Y : List α) (M : ℕ) :
    (l ++ (d ++ Y)).take (d.length + (l.length + M)) = l ++ (d ++ Y.take M) := by
  rw [← List.append_assoc, show d.length + (l.length + M) = (l ++ d).length + M by
    rw [List.length_append]; omega, List.take_length_add_append, List.append_assoc]

/-- The last strands of a list split in three parts. -/
private theorem drop_add3 {α : Type*} (l d Y : List α) (M k : ℕ) :
    (l ++ (d ++ Y)).drop (d.length + (l.length + M) + k) = Y.drop (M + k) := by
  rw [← List.append_assoc, show d.length + (l.length + M) + k = (l ++ d).length + (M + k) by
    rw [List.length_append]; omega, List.drop_append]
  simp

/-- Two generators on disjoint parts of a list of strands, read in the two orders, give words
related by an interchange. -/
private theorem basic_interchange_aux (l Y : List T.Label) (M : ℕ) (g g' : Gen T)
    (h3 : Y = Y.take M ++ (g'.dom ++ Y.drop (M + g'.dom.length))) :
    Basic (foldWord (l ++ (g.dom ++ Y)) [(l.length, g), (g.cod.length + (l.length + M), g')])
      (foldWord (l ++ (g.dom ++ Y)) [(g.dom.length + (l.length + M), g'), (l.length, g)]) := by
  have hL : foldWord (l ++ (g.dom ++ Y)) [(l.length, g), (g.cod.length + (l.length + M), g')] =
      [⟨l, g, Y.take M ++ (g'.dom ++ Y.drop (M + g'.dom.length))⟩,
        ⟨l ++ (g.cod ++ Y.take M), g', Y.drop (M + g'.dom.length)⟩] := by
    rw [foldWord_cons_append, ← h3]
    simp only [foldWord, take_add3, drop_add3]
  have hR : foldWord (l ++ (g.dom ++ Y)) [(g.dom.length + (l.length + M), g'), (l.length, g)] =
      [⟨l ++ (g.dom ++ Y.take M), g', Y.drop (M + g'.dom.length)⟩,
        ⟨l, g, Y.take M ++ (g'.cod ++ Y.drop (M + g'.dom.length))⟩] := by
    have e : (l ++ (g.dom ++ Y.take M)) ++ (g'.cod ++ Y.drop (M + g'.dom.length)) =
        l ++ (g.dom ++ (Y.take M ++ (g'.cod ++ Y.drop (M + g'.dom.length)))) := by
      simp only [List.append_assoc]
    simp only [foldWord, take_add3, drop_add3]
    rw [e]
    have := foldWord_cons_append l (Y.take M ++ (g'.cod ++ Y.drop (M + g'.dom.length))) g []
    simp only [foldWord] at this
    rw [this]
  rw [hL, hR]
  exact Basic.interchange _ _ _ _ _

/-- Two generators that fit a list of strands at positions with disjoint supports, read in the
two orders, give words related by an interchange. -/
private theorem basic_foldWord_interchange (X : List T.Label) (U ρ : ℕ) (g g' : Gen T)
    (hU : U ≤ X.length) (hρ : U ≤ ρ)
    (h1 : X = X.take U ++ (g.dom ++ X.drop (U + g.dom.length)))
    (h3 : X = X.take (g.dom.length + ρ) ++
      (g'.dom ++ X.drop (g.dom.length + ρ + g'.dom.length))) :
    Basic (foldWord X [(U, g), (g.cod.length + ρ, g')])
      (foldWord X [(g.dom.length + ρ, g'), (U, g)]) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hρ
  obtain ⟨l, Y, rfl, rfl⟩ : ∃ l Y, X = l ++ (g.dom ++ Y) ∧ l.length = U :=
    ⟨X.take U, X.drop (U + g.dom.length), h1, by simp [hU]⟩
  refine basic_interchange_aux l Y M g g' ?_
  rw [take_add3, drop_add3] at h3
  simp only [List.append_assoc] at h3
  exact List.append_cancel_left (List.append_cancel_left h3)

end Words



section Counting

open Classical in
/-- The number of elements with a property that is the disjoint union of two properties. -/
private theorem countP_eq_add {α : Type*} (l : List α) (f g h : α → Prop)
    (H : ∀ e ∈ l, (f e ↔ g e ∨ h e) ∧ ¬ (g e ∧ h e)) :
    l.countP (fun e => decide (f e)) =
      l.countP (fun e => decide (g e)) + l.countP (fun e => decide (h e)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := H a List.mem_cons_self
    have := ih fun e he => H e (List.mem_cons_of_mem _ he)
    simp only [List.countP_cons, this]
    by_cases hg : g a <;> by_cases hh : h a
    · exact absurd ⟨hg, hh⟩ ha.2
    · simp [ha.1, hg, hh]; omega
    · simp [ha.1, hg, hh]; omega
    · simp [ha.1, hg, hh]

open Classical in
/-- The number of elements with a property that only two elements of a list can have. -/
private theorem countP_pair {α : Type*} {l : List α} (hl : l.Nodup) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (P : α → Prop) (hP : ∀ x ∈ l, P x → x = a ∨ x = b) :
    l.countP (fun x => decide (P x)) = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne hab.symm).2 hb
  have h2 : (l.erase a).Perm (b :: (l.erase a).erase b) := List.perm_cons_erase hb'
  have h3 : ((l.erase a).erase b).countP (fun x => decide (P x)) = 0 := by
    refine List.countP_eq_zero.2 fun x hx hPx => ?_
    have hx1 := ((hl.erase a).mem_erase_iff).1 hx
    have hx2 := (hl.mem_erase_iff).1 hx1.2
    rcases hP x hx2.2 (by simpa using hPx) with h | h
    · exact hx2.1 h
    · exact hx1.1 h
  rw [h1.countP_eq, List.countP_cons, h2.countP_eq, List.countP_cons, h3]
  by_cases h4 : P a <;> by_cases h5 : P b <;> simp [h4, h5]

open Classical in
/-- The number of edges at a point on one side of it is the number of labels of the fan on
that side. -/
private theorem countP_of_isFanAt {α : Type u} {δ : ℝ} {ν : Edge α → ℤ} {es : List (Edge α)}
    {u : ℝ × ℝ} {s : ℝ} {ws : List (α × ℤ)} (hf : IsFanAt δ ν es u s ws) (hnd : es.Nodup)
    (hinj : ∀ e ∈ es, ∀ e' ∈ es, ∀ w, e.Joins u w → e'.Joins u w → e = e') :
    es.countP (fun e => decide (∃ w, e.Joins u w ∧ 0 < s * lev δ (w - u))) = ws.length := by
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := hf
  set far : Edge α → ℝ × ℝ := fun e => if e.src = u then e.tgt else e.src with hfar
  have hfar' : ∀ e w, e.Joins u w → 0 < s * lev δ (w - u) → far e = w := by
    rintro e w (⟨h1, h2⟩ | ⟨h1, h2⟩) hpos
    · simp [hfar, h1, h2]
    · have h3 : e.src ≠ u := by
        rintro h3
        rw [← h1, h3] at hpos
        simp [lev] at hpos
      rw [hfar]
      rw [h1] at h3
      simp only [h1, if_neg h3]
  set F := es.filter (fun e => decide (∃ w, e.Joins u w ∧ 0 < s * lev δ (w - u))) with hF
  have hFmem : ∀ e, e ∈ F ↔ e ∈ es ∧ ∃ w, e.Joins u w ∧ 0 < s * lev δ (w - u) := by
    intro e
    simp [hF]
  have h1 : (F.map far).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hnd.filter _)
    obtain ⟨hx1, w, hw1, hw2⟩ := (hFmem x).1 hx
    obtain ⟨hy1, w', hw1', hw2'⟩ := (hFmem y).1 hy
    have e1 := hfar' x w hw1 hw2
    have e2 := hfar' y w' hw1' hw2'
    have e3 : w = w' := by rw [← e1, ← e2, hxy]
    subst e3
    exact hinj x hx1 y hy1 w hw1 hw1'
  have h2 : (l.map Prod.fst).Nodup := by
    refine List.pairwise_map.2 (hl2.imp fun {a b} hab heq => ?_)
    rw [heq] at hab
    simp [cross, mul_comm] at hab
  have h3 : ∀ w, w ∈ F.map far ↔ w ∈ l.map Prod.fst := by
    intro w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      obtain ⟨hx1, w', hw1, hw2⟩ := (hFmem x).1 hx
      rw [hfar' x w' hw1 hw2]
      exact List.mem_map.2 ⟨_, hl4 x hx1 w' hw1 hw2, rfl⟩
    · intro hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      obtain ⟨hpos, e, he, hj, -⟩ := hl3 x hx
      exact List.mem_map.2 ⟨e, (hFmem e).2 ⟨he, x.1, hj, hpos⟩, hfar' e x.1 hj hpos⟩
  have h4 := ((List.perm_ext_iff_of_nodup h1 h2).2 h3).length_eq
  rw [List.countP_eq_length_filter, ← hF, ← hl1]
  simpa using h4

end Counting



section Valid

variable {S : Signature.{u}} {C : Cfg S} {τ : ℝ} {μ : Edge S.Obj → ℤ}

/-- Of two distinct points one is passed before the other exactly when the other is not passed
before it. -/
private theorem Tie.before_iff_not {τ : ℝ} {c u : ℝ × ℝ} (hne : c ≠ u) :
    Before τ c u ↔ ¬ Before τ u c := by
  constructor
  · exact fun h => h.asymm
  · intro h
    rcases before_trichotomy τ c u with h' | h' | h'
    · exact h'
    · exact absurd h' hne
    · exact absurd h' h

/-- The generator at a point only depends on the winding numbers of the edges at the point. -/
private theorem Tie.genAt_congr_at {ν ν' : Edge S.Obj → ℤ} {es : List (Edge S.Obj)}
    {bs : List ((ℝ × ℝ) × S.Mor)} {p : ℝ × ℝ} (h : ∀ e ∈ es, e.EndsAt p → ν e = ν' e) :
    genAt ν es bs p = genAt ν' es bs p := by
  unfold genAt
  split
  · rfl
  · split
    · rename_i e e' he he'
      rw [h e (List.mem_of_find?_eq_some he) (Or.inr (by simpa using List.find?_some he)),
        h e' (List.mem_of_find?_eq_some he') (Or.inl (by simpa using List.find?_some he'))]
    · rfl

/-- An edge of a valid configuration has two distinct end points. -/
private theorem Tie.src_ne_tgt (h : C.Valid τ μ) {e : Edge S.Obj} (he : e ∈ C.edges) :
    e.src ≠ e.tgt := by
  intro heq
  have h1 := h.runs e he
  rw [heq, sub_self] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp [Fwd, lev] at h1

/-- The midpoint of two points joined by an edge lies on the edge. -/
private theorem Tie.midpoint_mem {α : Type u} {e : Edge α} {a b : ℝ × ℝ} (hj : e.Joins a b) :
    ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ segment ℝ e.src e.tgt := by
  have key : ∀ a b : ℝ × ℝ, ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ segment ℝ a b := fun a b =>
    mem_segment_iff_exists.2 ⟨1 / 2, by norm_num, by norm_num, by simp only; ring,
      by simp only; ring⟩
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact key a b
  · rw [h1, h2, segment_symm]
    exact key a b

/-- Two edges of a valid configuration that join the same two points are equal. -/
private theorem Tie.eq_of_joins (h : C.Valid τ μ) {e e' : Edge S.Obj} (he : e ∈ C.edges)
    (he' : e' ∈ C.edges) {a b : ℝ × ℝ} (hj : e.Joins a b) (hj' : e'.Joins a b) : e = e' := by
  by_contra hne
  have hab : a ≠ b := by
    rintro rfl
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Tie.src_ne_tgt h he (h1.trans h2.symm)
  have h1 := (h.planar e he e' he' hne _ (Tie.midpoint_mem hj) (Tie.midpoint_mem hj')).1
  have h2 : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ≠ a := fun h => hab (Prod.ext
    (by have := congrArg Prod.fst h; simp only at this; linarith)
    (by have := congrArg Prod.snd h; simp only at this; linarith))
  have h3 : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ≠ b := fun h => hab (Prod.ext
    (by have := congrArg Prod.fst h; simp only at this; linarith)
    (by have := congrArg Prod.snd h; simp only at this; linarith))
  rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h1 with h1 | h1
  · exact h2 (h1.symm.trans e1)
  · exact h3 (h1.symm.trans e2)
  · exact h3 (h1.symm.trans e1)
  · exact h2 (h1.symm.trans e2)

/-- An inner vertex of a valid configuration that is not a box is the target of an edge and
the source of an edge. -/
private theorem Tie.exists_in_out (h : C.Valid τ μ) {u : ℝ × ℝ} (hu : C.IsInner u)
    (hb : ¬ C.IsBox u) : ∃ e ∈ C.edges, ∃ e' ∈ C.edges, e.tgt = u ∧ e'.src = u := by
  obtain ⟨hv, hin, hout⟩ := hu
  rcases hv with ⟨e, he, h1 | h1⟩ | hv
  · subst h1
    obtain ⟨e', he', h2⟩ := h.joint_src e he hb hin hout
    exact ⟨e', he', e, he, h2, rfl⟩
  · subst h1
    obtain ⟨e', he', h2, -⟩ := h.joint_tgt e he hb hin hout
    exact ⟨e, he, e', he', rfl, h2⟩
  · exact absurd hv hb

open Classical in
/-- The generator at a joint of a valid configuration, in terms of the far ends of the edge
that ends at the joint and of the edge that starts there: a cap when both are passed before the
joint, a cup when both are passed after it, nothing otherwise; the two winding numbers are equal
exactly in the last case. -/
private theorem Tie.genAt_joint (h : C.Valid τ μ) {u : ℝ × ℝ} {e e' : Edge S.Obj}
    (he : e ∈ C.edges) (he' : e' ∈ C.edges) (h1 : e.tgt = u) (h2 : e'.src = u)
    (hb : ¬ C.IsBox u) :
    e'.obj = e.obj ∧ (μ e = μ e' ↔ (Before τ e.src u ↔ Before τ u e'.tgt)) ∧
    genAt μ C.edges C.boxes u =
      if Before τ e.src u ∧ Before τ e'.tgt u then some (Gen.cap (e.obj, min (μ e) (μ e')))
      else if Before τ u e.src ∧ Before τ u e'.tgt then
        some (Gen.cup (e.obj, min (μ e) (μ e')))
      else none := by
  subst h1
  have hio := h.joint_inner e he e' he' h2.symm
  obtain ⟨e'', he'', h3, hobj, hturn⟩ := h.joint_tgt e he hb hio.1 hio.2
  obtain rfl : e'' = e' :=
    h.src_inj e'' he'' e' he' (h3.trans h2.symm) (by rw [h3]; exact hb)
  have hg := genAt_of_joint (ν := μ) (es := C.edges) (bs := C.boxes) (p := e.tgt) hb he he''
    rfl h2 (fun f hf hfu => h.tgt_inj f hf e he hfu (by rw [hfu]; exact hb))
    (fun f hf hfu => h.src_inj f hf e'' he'' (hfu.trans h2.symm) (by rw [hfu]; exact hb))
  have hr := h.runs e he
  have hr' := h.runs e'' he''
  rw [h2] at hr'
  have f1 : Fwd τ (e.tgt - e.src) ↔ Before τ e.src e.tgt := fwd_sub_iff_before τ _ _
  have f2 : Fwd τ (-(e.tgt - e.src)) ↔ Before τ e.tgt e.src := by
    rw [neg_sub]
    exact fwd_sub_iff_before τ _ _
  have f3 : Fwd τ (e''.tgt - e.tgt) ↔ Before τ e.tgt e''.tgt := fwd_sub_iff_before τ _ _
  have f4 : Fwd τ (-(e''.tgt - e.tgt)) ↔ Before τ e''.tgt e.tgt := by
    rw [neg_sub]
    exact fwd_sub_iff_before τ _ _
  unfold RunsAt at hr hr'
  rw [f1, f2, Int.even_iff, Int.odd_iff] at hr
  rw [f3, f4, Int.even_iff, Int.odd_iff] at hr'
  have hturn' : μ e'' = μ e ∨ μ e'' = μ e + 1 ∨ μ e'' = μ e - 1 := by
    rcases hturn with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [hg]
  refine ⟨hobj, ?_, ?_⟩
  · rcases hr with ⟨p1, b1⟩ | ⟨p1, b1⟩ <;> rcases hr' with ⟨p2, b2⟩ | ⟨p2, b2⟩
    · exact iff_of_true (by omega) (iff_of_true b1 b2)
    · exact iff_of_false (by omega) (fun hc => b2.asymm (hc.1 b1))
    · exact iff_of_false (by omega) (fun hc => b1.asymm (hc.2 b2))
    · exact iff_of_true (by omega) (iff_of_false b1.asymm b2.asymm)
  · rcases hr with ⟨p1, b1⟩ | ⟨p1, b1⟩ <;> rcases hr' with ⟨p2, b2⟩ | ⟨p2, b2⟩
    · rw [if_pos (by omega), if_neg (fun hc => b2.asymm hc.2), if_neg (fun hc => b1.asymm hc.1)]
    · rw [if_neg (by omega), if_pos (Int.even_iff.2 p1), if_pos ⟨b1, b2⟩]
    · rw [if_neg (by omega), if_neg (by rw [Int.even_iff]; omega),
        if_neg (fun hc => b1.asymm hc.1), if_pos ⟨b1, b2⟩]
    · rw [if_pos (by omega), if_neg (fun hc => b1.asymm hc.1), if_neg (fun hc => b2.asymm hc.2)]

end Valid


section TieSection

variable {S : Signature.{u}} {C : Cfg S} {δ δ' : ℝ} {ν ν' : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- The hypotheses of the one-tie lemma: a configuration that is valid for the tilt `δ` with
the winding numbers `ν` and for a smaller tilt `δ'` with the winding numbers `ν'` counted
accordingly, and two inner vertices `p`, `q` on one sweep line of tilt `δ`, `p` below `q`, such
that the two tilts order all other pairs of an inner vertex and a vertex in the same way. -/
private structure Tie (C : Cfg S) (δ δ' : ℝ) (ν ν' : Edge S.Obj → ℤ) (p q : ℝ × ℝ) : Prop where
  /-- The second tilt is smaller. -/
  hlt : δ' < δ
  /-- The configuration is valid for the first tilt. -/
  val : C.Valid δ ν
  /-- The configuration is valid for the second tilt. -/
  val' : C.Valid δ' ν'
  /-- The winding numbers for the second tilt. -/
  num : ∀ e, ν' e = ν e + corr δ δ' (e.tgt - e.src)
  /-- The lower point is an inner vertex. -/
  hp : C.IsInner p
  /-- The upper point is an inner vertex. -/
  hq : C.IsInner q
  /-- The two points lie on one sweep line of the first tilt. -/
  lev_eq : lev δ p = lev δ q
  /-- The first point is the lower one. -/
  lt : p.2 < q.2
  /-- The two tilts order all other pairs in the same way. -/
  ord : ∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
    (Before δ' u w ↔ Before δ u w)

/-- The edge has an end point at `q` and its other end point on a lower level. -/
private def Tie.Lower {α : Type u} (δ : ℝ) (q : ℝ × ℝ) (e : Edge α) : Prop :=
  (e.src = q ∧ lev δ e.tgt < lev δ q) ∨ (e.tgt = q ∧ lev δ e.src < lev δ q)

/-- The edge has an end point at `q` and its other end point on a higher level. -/
private def Tie.Upper {α : Type u} (δ : ℝ) (q : ℝ × ℝ) (e : Edge α) : Prop :=
  (e.src = q ∧ lev δ q < lev δ e.tgt) ∨ (e.tgt = q ∧ lev δ q < lev δ e.src)

namespace Tie

variable (T : Tie C δ δ' ν ν' p q)
include T

/-- For the first tilt the lower point is passed first. -/
private theorem before : Before δ p q := Or.inr ⟨T.lev_eq, T.lt⟩

/-- For the second tilt the upper point is passed first. -/
private theorem before' : Before δ' q p := before_of_lt_of_lev_eq T.hlt T.lev_eq T.lt

/-- The two points are distinct. -/
private theorem ne : p ≠ q := fun h => Before.irrefl δ q (h ▸ T.before)

/-- No other vertex lies on the sweep line of the two points. -/
private theorem lev_ne {w : ℝ × ℝ} (hw : C.IsVertex w) (h1 : w ≠ p) (h2 : w ≠ q) :
    lev δ w ≠ lev δ q := by
  intro hl
  have hl' : lev δ p = lev δ w := T.lev_eq.trans hl.symm
  have hyne : w.2 ≠ p.2 := by
    intro hy
    apply h1
    refine Prod.ext ?_ hy
    simp only [lev, hy] at hl'
    linarith
  have key := T.ord p w T.hp hw (fun h => h2 h.2) (fun h => T.ne h.1)
  rcases lt_or_gt_of_ne hyne with hy | hy
  · have b1 : Before δ w p := Or.inr ⟨hl'.symm, hy⟩
    have b2 : Before δ' p w := before_of_lt_of_lev_eq T.hlt hl'.symm hy
    exact b1.asymm (key.1 b2)
  · have b1 : Before δ p w := Or.inr ⟨hl', hy⟩
    have b2 : Before δ' w p := before_of_lt_of_lev_eq T.hlt hl' hy
    exact b2.asymm (key.2 b1)

/-- For both tilts, a vertex other than the two points is passed before both of them when its
level for the first tilt is lower, and after both of them when it is higher. -/
private theorem off {w : ℝ × ℝ} (hw : C.IsVertex w) (h1 : w ≠ p) (h2 : w ≠ q) :
    (Before δ w p ↔ lev δ w < lev δ q) ∧ (Before δ p w ↔ lev δ q < lev δ w) ∧
    (Before δ w q ↔ lev δ w < lev δ q) ∧ (Before δ q w ↔ lev δ q < lev δ w) ∧
    (Before δ' w p ↔ lev δ w < lev δ q) ∧ (Before δ' p w ↔ lev δ q < lev δ w) ∧
    (Before δ' w q ↔ lev δ w < lev δ q) ∧ (Before δ' q w ↔ lev δ q < lev δ w) := by
  have hne := T.lev_ne hw h1 h2
  have e := T.lev_eq
  have o1 : Before δ w p ↔ lev δ w < lev δ q := by
    unfold Before
    rw [e]
    exact ⟨fun h => h.elim id fun h => absurd h.1 hne, Or.inl⟩
  have o2 : Before δ p w ↔ lev δ q < lev δ w := by
    unfold Before
    rw [e]
    exact ⟨fun h => h.elim id fun h => absurd h.1.symm hne, Or.inl⟩
  have o3 : Before δ w q ↔ lev δ w < lev δ q :=
    ⟨fun h => h.elim id fun h => absurd h.1 hne, Or.inl⟩
  have o4 : Before δ q w ↔ lev δ q < lev δ w :=
    ⟨fun h => h.elim id fun h => absurd h.1.symm hne, Or.inl⟩
  have kp := T.ord p w T.hp hw (fun h => h2 h.2) (fun h => T.ne h.1)
  have kq := T.ord q w T.hq hw (fun h => T.ne h.1.symm) (fun h => h1 h.2)
  have o6 : Before δ' p w ↔ lev δ q < lev δ w := kp.trans o2
  have o8 : Before δ' q w ↔ lev δ q < lev δ w := kq.trans o4
  have o5 : Before δ' w p ↔ lev δ w < lev δ q := by
    rw [before_iff_not h1, o6]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hne, fun h => not_lt.2 h.le⟩
  have o7 : Before δ' w q ↔ lev δ w < lev δ q := by
    rw [before_iff_not h2, o8]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hne, fun h => not_lt.2 h.le⟩
  exact ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩

/-- An edge at an inner vertex that does not join the two points has the same winding number
for the two tilts. -/
private theorem num_eq {e : Edge S.Obj} (he : e ∈ C.edges) {u : ℝ × ℝ} (hu : C.IsInner u)
    (hend : e.EndsAt u) (hj : ¬ e.Joins p q) : ν' e = ν e := by
  rw [T.num e]
  have key : (Fwd δ (e.tgt - e.src) ↔ Fwd δ' (e.tgt - e.src)) := by
    rw [fwd_sub_iff_before, fwd_sub_iff_before]
    have hne := src_ne_tgt T.val he
    rcases hend with h | h
    · subst h
      exact (T.ord e.src e.tgt hu (Or.inl ⟨e, he, Or.inr rfl⟩) (fun h => hj (Or.inl h))
        (fun h => hj (Or.inr h))).symm
    · subst h
      have k := T.ord e.tgt e.src hu (Or.inl ⟨e, he, Or.inl rfl⟩)
        (fun h => hj (Or.inr ⟨h.2, h.1⟩)) (fun h => hj (Or.inl ⟨h.2, h.1⟩))
      rw [before_iff_not hne, before_iff_not hne, k]
  simp [corr, key]

end Tie

end TieSection

section TieTable

variable {S : Signature.{u}} {C : Cfg S} {δ δ' : ℝ} {ν ν' : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- The sign of a multiple of a difference by a positive number. -/
private theorem Tie.mul_sub_neg {t a b : ℝ} (ht : 0 < t) : t * (a - b) < 0 ↔ a < b := by
  constructor <;> intro h <;> nlinarith

namespace Tie

variable (T : Tie C δ δ' ν ν' p q)
include T

/-- The position of the lower point with respect to an edge at the upper point. -/
private theorem cross_r1 (w : ℝ × ℝ) :
    cross (q - w) (p - w) = (q.2 - p.2) * (lev δ w - lev δ q) := by
  have e := T.lev_eq
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination (w.2 - q.2) * e

/-- The position of the lower point with respect to an edge from the upper point. -/
private theorem cross_r2 (w : ℝ × ℝ) :
    cross (w - q) (p - q) = (q.2 - p.2) * (lev δ q - lev δ w) := by
  have e := T.lev_eq
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination (q.2 - w.2) * e

/-- The position of the upper point with respect to an edge from the lower point. -/
private theorem cross_r3 (w : ℝ × ℝ) :
    cross (w - p) (q - p) = (q.2 - p.2) * (lev δ w - lev δ q) := by
  have e := T.lev_eq
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination (w.2 - q.2) * e

/-- The position of the upper point with respect to an edge at the lower point. -/
private theorem cross_r4 (w : ℝ × ℝ) :
    cross (p - w) (q - w) = (q.2 - p.2) * (lev δ q - lev δ w) := by
  have e := T.lev_eq
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination (q.2 - w.2) * e

/-- The positions of the two points with respect to an edge. -/
private theorem cross_r5 (a b : ℝ × ℝ) :
    cross (b - a) (p - a) = cross (b - a) (q - a) - (q.2 - p.2) * (lev δ b - lev δ a) := by
  have e := T.lev_eq
  simp only [cross, lev, Prod.fst_sub, Prod.snd_sub] at e ⊢
  linear_combination (a.2 - b.2) * e

end Tie

end TieTable

section TieRows

variable {S : Signature.{u}} {C : Cfg S} {δ δ' : ℝ} {ν ν' : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- The consequences of the table of an edge. -/
private theorem Tie.table_aux {A A' B B' L U : Prop}
    (h : (¬ A ∧ ¬ A' ∧ ¬ B ∧ ¬ B' ∧ ¬ L ∧ ¬ U) ∨
      ((A ↔ L) ∧ (A' ↔ U) ∧ ¬ B ∧ ¬ B' ∧ ¬ (L ∧ U)) ∨
      ((A' ↔ A) ∧ (B' ↔ B) ∧ (B → A) ∧ ¬ L ∧ ¬ U)) :
    (B' ↔ B) ∧ (A ↔ L ∨ (A ∧ ¬ L)) ∧ ¬ (L ∧ (A ∧ ¬ L)) ∧ (A' ↔ U ∨ (A ∧ ¬ L)) ∧
      ¬ (U ∧ (A ∧ ¬ L)) ∧ (B → A ∧ ¬ L) := by
  tauto

namespace Tie

variable (T : Tie C δ δ' ν ν' p q)
include T

/-- The table of an edge of the configuration: it passes above neither point for either tilt
(when it ends at the lower point); or it ends at the upper point, and then it passes above the
lower point for the first tilt exactly when its other end is lower and for the second tilt
exactly when its other end is higher; or it ends at neither point, and then the two tilts
agree and it passes above the lower point when it passes above the upper point. -/
private theorem edge_rows {e : Edge S.Obj} (he : e ∈ C.edges) :
    (¬ e.PassesAbove δ p ∧ ¬ e.PassesAbove δ' p ∧ ¬ e.PassesAbove δ q ∧ ¬ e.PassesAbove δ' q ∧
      ¬ Lower δ q e ∧ ¬ Upper δ q e) ∨
    ((e.PassesAbove δ p ↔ Lower δ q e) ∧ (e.PassesAbove δ' p ↔ Upper δ q e) ∧
      ¬ e.PassesAbove δ q ∧ ¬ e.PassesAbove δ' q ∧ ¬ (Lower δ q e ∧ Upper δ q e)) ∨
    ((e.PassesAbove δ' p ↔ e.PassesAbove δ p) ∧ (e.PassesAbove δ' q ↔ e.PassesAbove δ q) ∧
      (e.PassesAbove δ q → e.PassesAbove δ p) ∧ ¬ Lower δ q e ∧ ¬ Upper δ q e ∧
      e.src ≠ p ∧ e.src ≠ q ∧ e.tgt ≠ p ∧ e.tgt ≠ q) := by
  have hne := src_ne_tgt T.val he
  have ht : 0 < q.2 - p.2 := sub_pos.2 T.lt
  have va : C.IsVertex e.src := Or.inl ⟨e, he, Or.inl rfl⟩
  have vb : C.IsVertex e.tgt := Or.inl ⟨e, he, Or.inr rfl⟩
  have t1 := T.before
  have t2 := T.before'
  have n1 : ¬ Before δ q p := t1.asymm
  have n2 : ¬ Before δ' p q := t2.asymm
  have hpq := T.ne
  have hl := T.lev_eq
  rcases eq_or_ne e.src p with h1 | h1
  · rcases eq_or_ne e.tgt q with h4 | h4
    · left
      simp only [Edge.PassesAbove, Lower, Upper, h1, h4]
      simp [Before.irrefl, n1, n2, hl, hpq]
    · have h3 : e.tgt ≠ p := fun h => hne (h1.trans h.symm)
      obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := T.off vb h3 h4
      left
      simp only [Edge.PassesAbove, Lower, Upper, h1]
      simp only [Before.irrefl, n1, n2, t1, t2, o1, o2, o3, o4, o5, o6, o7, o8, T.cross_r3,
        T.cross_r4, mul_sub_neg ht]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hpq, h4, hl] <;> intros <;> linarith
  · rcases eq_or_ne e.src q with h2 | h2
    · rcases eq_or_ne e.tgt p with h3 | h3
      · left
        simp only [Edge.PassesAbove, Lower, Upper, h2, h3]
        simp [Before.irrefl, n1, n2, hl, hpq]
      · have h4 : e.tgt ≠ q := fun h => hne (h2.trans h.symm)
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := T.off vb h3 h4
        right
        left
        simp only [Edge.PassesAbove, Lower, Upper, h2]
        simp only [Before.irrefl, n1, n2, t1, t2, o1, o2, o3, o4, o5, o6, o7, o8, T.cross_r1,
          T.cross_r2, mul_sub_neg ht]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h4]
        exact le_of_lt
    · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := T.off va h1 h2
      rcases eq_or_ne e.tgt p with h3 | h3
      · left
        simp only [Edge.PassesAbove, Lower, Upper, h3]
        simp only [Before.irrefl, n1, n2, t1, t2, o1, o2, o3, o4, o5, o6, o7, o8, T.cross_r3,
          T.cross_r4, mul_sub_neg ht]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hpq, h2, hl] <;> intros <;> linarith
      · rcases eq_or_ne e.tgt q with h4 | h4
        · right
          left
          simp only [Edge.PassesAbove, Lower, Upper, h4]
          simp only [Before.irrefl, n1, n2, t1, t2, o1, o2, o3, o4, o5, o6, o7, o8, T.cross_r1,
            T.cross_r2, mul_sub_neg ht]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h2]
          exact le_of_lt
        · obtain ⟨o1', o2', o3', o4', o5', o6', o7', o8'⟩ := T.off vb h3 h4
          right
          right
          simp only [Edge.PassesAbove, Lower, Upper]
          simp only [o1, o2, o3, o4, o5, o6, o7, o8, o1', o2', o3', o4', o5', o6', o7', o8']
          refine ⟨trivial, trivial, ?_, ?_, ?_, h1, h2, h3, h4⟩
          · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
            · refine Or.inl ⟨ha, hb, ?_⟩
              rw [T.cross_r5]
              nlinarith
            · refine Or.inr ⟨ha, hb, ?_⟩
              rw [T.cross_r5]
              nlinarith
          · simp [h2, h4]
          · simp [h2, h4]

open Classical in
/-- The numbers of edges above the two points: the same number above the upper point for
the two tilts; above the lower point, a common number `ρ` of edges, at least the number above
the upper point, and the edges at the upper point whose other end is lower for the first tilt,
higher for the second tilt. -/
private theorem counts :
    above δ' C.edges q = above δ C.edges q ∧
    ∃ ρ, above δ C.edges q ≤ ρ ∧
      above δ C.edges p = C.edges.countP (fun e => decide (Lower δ q e)) + ρ ∧
      above δ' C.edges p = C.edges.countP (fun e => decide (Upper δ q e)) + ρ := by
  have tab : ∀ e ∈ C.edges, _ := fun e he => table_aux
    ((T.edge_rows he).imp id (Or.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩))
  refine ⟨List.countP_congr fun e he => by simpa using (tab e he).1, _, ?_,
    countP_eq_add C.edges (fun e => e.PassesAbove δ p) (Lower δ q)
      (fun e => e.PassesAbove δ p ∧ ¬ Lower δ q e) fun e he =>
        ⟨(tab e he).2.1, (tab e he).2.2.1⟩,
    countP_eq_add C.edges (fun e => e.PassesAbove δ' p) (Upper δ q)
      (fun e => e.PassesAbove δ p ∧ ¬ Lower δ q e) fun e he =>
        ⟨(tab e he).2.2.2.1, (tab e he).2.2.2.2.1⟩⟩
  exact List.countP_mono_left fun e he h => by
    simpa using (tab e he).2.2.2.2.2 (by simpa using h)

end Tie

end TieRows

section TieUnjoined

variable {S : Signature.{u}} {C : Cfg S} {δ δ' : ℝ} {ν ν' : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- The edges at a point whose other end lies on a lower level are the edges of the fan before
the point. -/
private theorem Tie.lower_iff {α : Type u} (δ : ℝ) (q : ℝ × ℝ) (e : Edge α) :
    Tie.Lower δ q e ↔ ∃ w, e.Joins q w ∧ 0 < -1 * lev δ (w - q) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨e.tgt, Or.inl ⟨h1, rfl⟩, by rw [lev_sub]; linarith⟩
    · exact ⟨e.src, Or.inr ⟨rfl, h1⟩, by rw [lev_sub]; linarith⟩
  · rintro ⟨w, ⟨h1, rfl⟩ | ⟨rfl, h1⟩, h2⟩ <;> rw [lev_sub] at h2
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, by linarith⟩

/-- The edges at a point whose other end lies on a higher level are the edges of the fan after
the point. -/
private theorem Tie.upper_iff {α : Type u} (δ : ℝ) (q : ℝ × ℝ) (e : Edge α) :
    Tie.Upper δ q e ↔ ∃ w, e.Joins q w ∧ 0 < 1 * lev δ (w - q) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨e.tgt, Or.inl ⟨h1, rfl⟩, by rw [lev_sub]; linarith⟩
    · exact ⟨e.src, Or.inr ⟨rfl, h1⟩, by rw [lev_sub]; linarith⟩
  · rintro ⟨w, ⟨h1, rfl⟩ | ⟨rfl, h1⟩, h2⟩ <;> rw [lev_sub] at h2
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, by linarith⟩

/-- The skeleton along two points. -/
private theorem Tie.skelOf_pair (δ : ℝ) (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj))
    (bs : List ((ℝ × ℝ) × S.Mor)) (a b : ℝ × ℝ) :
    skelOf δ ν es bs [a, b] =
      ((genAt ν es bs a).map fun g => (above δ es a, g)).toList ++
        ((genAt ν es bs b).map fun g => (above δ es b, g)).toList := by
  unfold skelOf
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases genAt ν es bs a <;> cases genAt ν es bs b <;> rfl

namespace Tie

variable (T : Tie C δ δ' ν ν' p q)
include T

open Classical in
/-- When no edge joins the two points, the edges at the upper point with their other end on a
lower and on a higher level are as many as the inputs and the outputs of its generator, and
there are as many of the two kinds when it has no generator. -/
private theorem count_of_not_joins (hU : ∀ e ∈ C.edges, ¬ e.Joins p q) :
    (∀ g, genAt ν C.edges C.boxes q = some g →
      C.edges.countP (fun e => decide (Lower δ q e)) = g.dom.length ∧
      C.edges.countP (fun e => decide (Upper δ q e)) = g.cod.length) ∧
    (genAt ν C.edges C.boxes q = none →
      C.edges.countP (fun e => decide (Lower δ q e)) =
        C.edges.countP (fun e => decide (Upper δ q e))) := by
  by_cases hb : C.IsBox q
  · obtain ⟨b, hb', hbq⟩ := List.mem_map.1 hb
    have hg := genAt_of_box (ν := ν) (es := C.edges) hb' hbq T.val.boxes_nodup
    have hinj : ∀ e ∈ C.edges, ∀ e' ∈ C.edges, ∀ w, e.Joins b.1 w → e'.Joins b.1 w → e = e' :=
      fun e he e' he' w hj hj' => eq_of_joins T.val he he' hj hj'
    have h1 := countP_of_isFanAt (T.val.box_dom b hb') T.val.edges_nodup hinj
    have h2 := countP_of_isFanAt (T.val.box_cod b hb') T.val.edges_nodup hinj
    rw [hbq] at h1 h2
    have h1' : C.edges.countP (fun e => decide (Lower δ q e)) = (S.dom b.2).wires.length := by
      rw [← h1]
      exact List.countP_congr fun e _ => by simp only [decide_eq_true_eq, lower_iff]
    have h2' : C.edges.countP (fun e => decide (Upper δ q e)) = (S.cod b.2).wires.length := by
      rw [← h2]
      exact List.countP_congr fun e _ => by simp only [decide_eq_true_eq, upper_iff]
    refine ⟨fun g hg' => ?_, fun hg' => ?_⟩
    · rw [hg] at hg'
      obtain rfl := Option.some.inj hg'
      exact ⟨h1', h2'⟩
    · rw [hg] at hg'
      exact absurd hg' (by simp)
  · obtain ⟨e, he, e', he', h1, h2⟩ := exists_in_out T.val T.hq hb
    have hne : e ≠ e' := by
      rintro rfl
      exact src_ne_tgt T.val he (h2.trans h1.symm)
    have ha_q : e.src ≠ q := fun h => src_ne_tgt T.val he (h.trans h1.symm)
    have ha_p : e.src ≠ p := fun h => hU e he (Or.inl ⟨h, h1⟩)
    have hb_q : e'.tgt ≠ q := fun h => src_ne_tgt T.val he' (h2.trans h.symm)
    have hb_p : e'.tgt ≠ p := fun h => hU e' he' (Or.inr ⟨h2, h⟩)
    have va : C.IsVertex e.src := Or.inl ⟨e, he, Or.inl rfl⟩
    have vb : C.IsVertex e'.tgt := Or.inl ⟨e', he', Or.inr rfl⟩
    obtain ⟨-, -, o3, o4, -⟩ := T.off va ha_p ha_q
    obtain ⟨-, -, o3', o4', -⟩ := T.off vb hb_p hb_q
    obtain ⟨-, -, hg⟩ := genAt_joint (τ := δ) T.val he he' h1 h2 hb
    have hends : ∀ x ∈ C.edges, x.src = q ∨ x.tgt = q → x = e ∨ x = e' := by
      rintro x hx (hxq | hxq)
      · exact Or.inr (T.val.src_inj x hx e' he' (hxq.trans h2.symm) (by rw [hxq]; exact hb))
      · exact Or.inl (T.val.tgt_inj x hx e he (hxq.trans h1.symm) (by rw [hxq]; exact hb))
    have cL := countP_pair T.val.edges_nodup he he' hne (Lower δ q) fun x hx hLx =>
      hends x hx (hLx.imp And.left And.left)
    have cU := countP_pair T.val.edges_nodup he he' hne (Upper δ q) fun x hx hUx =>
      hends x hx (hUx.imp And.left And.left)
    have L1 : Lower δ q e ↔ lev δ e.src < lev δ q := by simp [Lower, h1, ha_q]
    have L2 : Lower δ q e' ↔ lev δ e'.tgt < lev δ q := by simp [Lower, h2, hb_q]
    have U1 : Upper δ q e ↔ lev δ q < lev δ e.src := by simp [Upper, h1, ha_q]
    have U2 : Upper δ q e' ↔ lev δ q < lev δ e'.tgt := by simp [Upper, h2, hb_q]
    rw [cL, cU, hg]
    simp only [L1, L2, U1, U2, o3, o3', o4, o4']
    rcases lt_or_gt_of_ne (T.lev_ne va ha_p ha_q) with x | x <;>
      rcases lt_or_gt_of_ne (T.lev_ne vb hb_p hb_q) with y | y
    · simp [x, y, not_lt.2 x.le, not_lt.2 y.le, Gen.dom, Gen.cod]
      rfl
    · simp [x, y, not_lt.2 x.le, not_lt.2 y.le]
    · simp [x, y, not_lt.2 x.le, not_lt.2 y.le]
    · simp [x, y, not_lt.2 x.le, not_lt.2 y.le, Gen.dom, Gen.cod]
      rfl

/-- The one-tie lemma between the two points when no edge joins them: the two words read at
the two points, in the two orders, differ by an interchange. -/
private theorem mid_of_not_joins (hU : ∀ e ∈ C.edges, ¬ e.Joins p q)
    {X₁ X₂ X₂' : List (S.Obj × ℤ)} (hb : above δ C.edges q ≤ X₁.length)
    (hM : IsPath X₁ (foldWord X₁ (skelOf δ ν C.edges C.boxes [p, q])) X₂)
    (hM' : IsPath X₁ (foldWord X₁ (skelOf δ' ν' C.edges C.boxes [q, p])) X₂') :
    Eqv X₁ X₂ (foldWord X₁ (skelOf δ' ν' C.edges C.boxes [q, p]))
      (foldWord X₁ (skelOf δ ν C.edges C.boxes [p, q])) := by
  classical
  have gp : genAt ν' C.edges C.boxes p = genAt ν C.edges C.boxes p :=
    genAt_congr_at fun e he hend => T.num_eq he T.hp hend (hU e he)
  have gq : genAt ν' C.edges C.boxes q = genAt ν C.edges C.boxes q :=
    genAt_congr_at fun e he hend => T.num_eq he T.hq hend (hU e he)
  obtain ⟨cq, ρ, hρ, cp, cp'⟩ := T.counts
  obtain ⟨hsome, hnone⟩ := T.count_of_not_joins hU
  rw [skelOf_pair, gp, gq, cq, cp'] at hM' ⊢
  rw [skelOf_pair, cp] at hM ⊢
  rcases hgp : genAt ν C.edges C.boxes p with _ | g_p <;>
    rcases hgq : genAt ν C.edges C.boxes q with _ | g_q
  · rw [hgp, hgq] at hM
    exact Eqv.refl hM
  · rw [hgp, hgq] at hM
    exact Eqv.refl hM
  · rw [hgp, hgq, hnone hgq] at hM
    rw [hnone hgq]
    exact Eqv.refl hM
  · rw [hgp, hgq] at hM hM'
    obtain ⟨hi, ho⟩ := hsome g_q hgq
    rw [hi] at hM
    rw [ho] at hM'
    rw [hi, ho]
    have h1 := (isPath_foldWord_cons.1 hM').1
    have h3 := (isPath_foldWord_cons.1 hM).1
    exact eqv_of_steps (steps_of_basic
      (basic_foldWord_interchange X₁ _ ρ g_q g_p hb hρ h1 h3)) hM' hM

end Tie

end TieUnjoined

section TieFinal

variable {S : Signature.{u}} {C : Cfg S} {δ δ' : ℝ} {ν : Edge S.Obj → ℤ} {p q : ℝ × ℝ}

/-- A number below `b` that is above all the members of a list that are below `b`. -/
private theorem Tie.exists_lt_forall (L : List ℝ) (b : ℝ) :
    ∃ c < b, ∀ x ∈ L, x < b → x < c := by
  induction L with
  | nil => exact ⟨b - 1, by linarith, by simp⟩
  | cons x L ih =>
    obtain ⟨c, hc, h⟩ := ih
    by_cases hx : x < b
    · refine ⟨max c ((x + b) / 2), max_lt hc (by linarith), fun y hy hyb => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact lt_max_of_lt_right (by linarith)
      · exact lt_max_of_lt_left (h y hy hyb)
    · refine ⟨c, hc, fun y hy hyb => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hyb hx
      · exact h y hy hyb

open Classical in
/-- The number of edges that pass above the upper one of two tied vertices is at most the
number of strands reached before the two vertices: these edges are among the edges that a
sweep line of the smaller tilt meets just before the upper vertex. -/
private theorem Tie.above_le (hlt : δ' < δ) (h : C.Valid δ ν)
    (h' : C.Valid δ' (fun e => ν e + corr δ δ' (e.tgt - e.src))) (hg' : C.Generic δ')
    (hp : C.IsInner p) (hq : C.IsInner q) (hpq : lev δ p = lev δ q) (hy : p.2 < q.2)
    (hord : ∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
      (Before δ' u w ↔ Before δ u w)) :
    above δ' C.edges q ≤ (foldState C.dom
      (skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes
        ((events δ ν C.edges C.boxes).filter fun u => Before δ u p))).length := by
  obtain ⟨c, hc, hcl⟩ := Tie.exists_lt_forall
    ((C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst ++
      C.ins.map Prod.fst).map (lev δ')) (lev δ' q)
  have hpts : ∀ w, C.IsVertex w → lev δ' w < lev δ' q → lev δ' w < c := by
    intro w hw hlw
    refine hcl _ (List.mem_map.2 ⟨w, ?_, rfl⟩) hlw
    rcases hw with ⟨e, he, rfl | rfl⟩ | hw
    · simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨e, he, rfl⟩))
    · simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ hw)
  have hins : ∀ x ∈ C.ins, lev δ' x.1 < c := fun x hx =>
    hcl _ (List.mem_map.2 ⟨x.1, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), rfl⟩)
      (h'.ins_before x hx q hq.1 hq.2.1)
  have hz : lev δ' ((c, 0) : ℝ × ℝ) = c := by simp [lev]
  have key := h'.length_foldState hg' (c, 0) (by rw [hz]; exact hins)
    (by
      rw [hz]
      exact fun x hx => hc.trans (h'.outs_after x hx q hq.1 hq.2.2))
    (by
      intro w hw
      rw [hz]
      intro heq
      by_cases hlw : lev δ' w < lev δ' q
      · exact absurd (hpts w hw.1 hlw) (by rw [heq]; exact lt_irrefl c)
      · rw [heq] at hlw
        exact hlw hc)
  have hfil : (events δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes).filter
      (fun u => Before δ' u (c, 0)) =
      (events δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes).filter
        (fun u => Before δ' u q) := by
    refine List.filter_congr fun u hu => ?_
    have hin : C.IsInner u := Static.isInner_of_genAt_isSome h' (mem_events.1 hu)
    rw [decide_eq_decide]
    constructor
    · intro hb
      have hle : lev δ' u ≤ c := by
        rcases hb with hb | ⟨hb, -⟩
        · exact (hz ▸ hb).le
        · exact (hz ▸ hb).le
      exact Or.inl (lt_of_le_of_lt hle hc)
    · intro hb
      have hlt' : lev δ' u < lev δ' q := by
        rcases hb with hb | ⟨hb, hb2⟩
        · exact hb
        · obtain rfl := hg' u q hin hq hb
          exact absurd hb2 (lt_irrefl _)
      exact Or.inl (by rw [hz]; exact hpts u hin.1 hlt')
  rw [hfil, h.tie_filter_events_eq hlt hpq hy hord hp hq] at key
  rw [key]
  refine List.countP_mono_left fun e he hPA => ?_
  have hPA' : e.PassesAbove δ' q := by simpa using hPA
  have lo : ∀ w, C.IsVertex w → Before δ' w q → Before δ' w (c, 0) := by
    intro w hw hb
    have hlt' : lev δ' w < lev δ' q := by
      rcases hb with hb | ⟨hb, hb2⟩
      · exact hb
      · by_cases hin : C.IsInner w
        · obtain rfl := hg' w q hin hq hb
          exact absurd hb2 (lt_irrefl _)
        · have hio : C.IsIn w ∨ C.IsOut w := by
            by_contra hcon
            exact hin ⟨hw, fun hi => hcon (Or.inl hi), fun ho => hcon (Or.inr ho)⟩
          rcases hio with hi | ho
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
            exact h'.ins_before x hx q hq.1 hq.2.1
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
            have := h'.outs_after x hx q hq.1 hq.2.2
            linarith
    exact Or.inl (by rw [hz]; exact hpts w hw hlt')
  have hi' : ∀ w, Before δ' q w → Before δ' (c, 0) w := by
    intro w hb
    have hle : lev δ' q ≤ lev δ' w := by
      rcases hb with hb | ⟨hb, -⟩
      · exact hb.le
      · exact hb.le
    exact Or.inl (by rw [hz]; linarith)
  simp only [decide_eq_true_eq]
  rcases hPA' with ⟨x1, x2, -⟩ | ⟨x1, x2, -⟩
  · exact Or.inl ⟨lo _ (Or.inl ⟨e, he, Or.inl rfl⟩) x1, hi' _ x2⟩
  · exact Or.inr ⟨lo _ (Or.inl ⟨e, he, Or.inr rfl⟩) x1, hi' _ x2⟩

/-- **One tie.**  Two inner vertices `p` (below) and `q` of a configuration lie on one sweep
line of tilt `δ`; the configuration is valid for the tilt `δ` and for a smaller generic tilt
`δ'`, with the winding numbers counted accordingly, and the sweep lines of the two tilts pass
all other pairs of points in the same order.  Then the sweeps at the two tilts, when they are
paths, have the same class in the word category: the slabs of the two vertices are
interchanged, or are the same slab, or one of the two words has in addition a cup and a cap
that cancel by a zig-zag relation. -/
theorem Cfg.Valid.eqv_sweepAt_of_tie {C : Cfg S} {δ δ' : ℝ} {ν : Edge S.Obj → ℤ} (hlt : δ' < δ)
    (h : C.Valid δ ν) (h' : C.Valid δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)))
    (hg' : C.Generic δ') {p q : ℝ × ℝ} (hp : C.IsInner p) (hq : C.IsInner q)
    (hpq : lev δ p = lev δ q) (hy : p.2 < q.2)
    (hord : ∀ u w, C.IsInner u → C.IsVertex w → ¬ (u = p ∧ w = q) → ¬ (u = q ∧ w = p) →
      (Before δ' u w ↔ Before δ u w))
    (hty : IsPath C.dom (sweepAt δ ν C.edges C.boxes C.dom) C.cod)
    (hty' : IsPath C.dom
      (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom) C.cod) :
    Eqv C.dom C.cod
      (sweepAt δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes C.dom)
      (sweepAt δ ν C.edges C.boxes C.dom) := by
  classical
  have T : Tie C δ δ' ν (fun e => ν e + corr δ δ' (e.tgt - e.src)) p q :=
    ⟨hlt, h, h', fun _ => rfl, hp, hq, hpq, hy, hord⟩
  refine h.eqv_sweepAt_of_tie_of_mid hlt hpq hy hord hp hq hty hty'
    fun X₁ X₂ X₂' hX hM hM' => ?_
  by_cases hJ : ∃ e₀ ∈ C.edges, e₀.Joins p q
  · obtain ⟨e₀, he₀, hj⟩ := hJ
    exact h.eqv_skelOf_of_tie_of_joins hlt h' hp hq hpq hy hord he₀ hj hM hM'
  · refine T.mid_of_not_joins (fun e he hj => hJ ⟨e, he, hj⟩) ?_ hM hM'
    have hsk : skelOf δ' (fun e => ν e + corr δ δ' (e.tgt - e.src)) C.edges C.boxes
        ((events δ ν C.edges C.boxes).filter fun u => Before δ u p) =
        skelOf δ ν C.edges C.boxes
          ((events δ ν C.edges C.boxes).filter fun u => Before δ u p) := by
      refine List.filterMap_congr fun u hu => ?_
      obtain ⟨hu1, hu2⟩ := List.mem_filter.1 hu
      have hu2' : Before δ u p := by simpa using hu2
      have hin : C.IsInner u := Static.isInner_of_genAt_isSome h (mem_events.1 hu1)
      have hup : u ≠ p := by
        rintro rfl
        exact Before.irrefl δ u hu2'
      have huq : u ≠ q := by
        rintro rfl
        exact hu2'.asymm T.before
      rw [Cfg.tie_genAt_eq hord ν hin hup huq, Cfg.tie_above_eq hord hin hup huq]
    rw [hX, ← T.counts.1, ← hsk]
    exact Tie.above_le hlt h h' hg' hp hq hpq hy hord

end TieFinal

end Autonomous


end
