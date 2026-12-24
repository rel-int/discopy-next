/-
Basic properties of the sweep of a configuration.
-/
import Canon.Lemmas.Autonomous.Sweep.Cfg
import Mathlib.Topology.Order.IntermediateValue

/-!
# Basic properties of the sweep

The list of events is characterised by its members and its order; the generator at a point is
computed from the box or the two edges at the point; the sweep only depends on the winding
numbers of the edges and on the order in which the sweep line passes the events and the end
points of the edges; words given by positions and generators (`WordCat.foldWord`) are paths
exactly when every slab fits the current list of strands; and `WordCat.Eqv`, equality of classes
of typed words, is a partial equivalence relation that is constant along a family which is
locally constant on an interval.
-/

namespace Autonomous

universe u

open WordCat Filter Topology

section Sweep

variable {S : Signature.{u}} {δ : ℝ} {ν : Edge S.Obj → ℤ} {es : List (Edge S.Obj)}
  {bs : List ((ℝ × ℝ) × S.Mor)}

/-- Two lists of points in sweep order with the same members are equal. -/
theorem eq_of_pairwise_before {l l' : List (ℝ × ℝ)} (h : l.Pairwise (Before δ))
    (h' : l'.Pairwise (Before δ)) (hm : ∀ p, p ∈ l ↔ p ∈ l') : l = l' := by
  have : Std.Irrefl (Before δ) := ⟨Before.irrefl δ⟩
  have : Std.Antisymm (Before δ) := ⟨fun a b hab hba => (hab.asymm hba).elim⟩
  exact h.eq_of_mem_iff h' hm

/-- The first element of a list with a property is the only element with that property. -/
theorem find?_eq_some_of_unique {α : Type*} {l : List α} {P : α → Bool} {a : α} (ha : a ∈ l)
    (hP : P a = true) (hu : ∀ x ∈ l, P x = true → x = a) : l.find? P = some a := by
  cases h : l.find? P with
  | none => exact absurd hP (by simpa using List.find?_eq_none.1 h a ha)
  | some x => rw [hu x (List.mem_of_find?_eq_some h) (List.find?_some h)]

/-- A point that carries a generator is a box or the target of an edge. -/
theorem mem_of_genAt_isSome {p : ℝ × ℝ} (h : (genAt ν es bs p).isSome) :
    p ∈ bs.map Prod.fst ++ es.map Edge.tgt := by
  unfold genAt at h
  split at h
  · rename_i b hb
    have h1 := List.mem_of_find?_eq_some hb
    have h2 : b.1 = p := by simpa using List.find?_some hb
    exact List.mem_append_left _ (List.mem_map.2 ⟨b, h1, h2⟩)
  · split at h
    · rename_i e e' he he'
      have h1 := List.mem_of_find?_eq_some he
      have h2 : e.tgt = p := by simpa using List.find?_some he
      exact List.mem_append_right _ (List.mem_map.2 ⟨e, h1, h2⟩)
    · simp at h

/-- The events are the points that carry a generator. -/
theorem mem_events {p : ℝ × ℝ} : p ∈ events δ ν es bs ↔ (genAt ν es bs p).isSome := by
  unfold events
  rw [List.mem_insertionSort, List.mem_dedup, List.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    simpa using h
  · intro h
    exact ⟨mem_of_genAt_isSome h, by simpa using h⟩

/-- The events are listed in sweep order. -/
theorem pairwise_events : (events δ ν es bs).Pairwise (Before δ) := by
  classical
  have : Std.Total (fun p q : ℝ × ℝ => ¬ Before δ q p) :=
    ⟨fun p q => by
      by_cases h : Before δ q p
      · exact Or.inr h.asymm
      · exact Or.inl h⟩
  have : IsTrans (ℝ × ℝ) (fun p q : ℝ × ℝ => ¬ Before δ q p) :=
    ⟨fun p q r hpq hqr hrp => by
      rcases before_or_eq_of_not_before hpq with h | h
      · exact hqr (hrp.trans h)
      · exact hqr (h ▸ hrp)⟩
  have h1 := List.pairwise_insertionSort (fun p q : ℝ × ℝ => ¬ Before δ q p)
    (((bs.map Prod.fst ++ es.map Edge.tgt).filter fun p => (genAt ν es bs p).isSome).dedup)
  have h2 : (events δ ν es bs).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  have h3 : (events δ ν es bs).Pairwise (fun p q : ℝ × ℝ => ¬ Before δ q p) := by
    unfold events
    convert h1
  exact (h3.and h2).imp fun ⟨h, h'⟩ => (before_or_eq_of_not_before h).resolve_right h'

/-- A list in sweep order whose members are the points that carry a generator is the list of
events. -/
theorem events_eq_of {l : List (ℝ × ℝ)} (h₁ : l.Pairwise (Before δ))
    (h₂ : ∀ p, p ∈ l ↔ (genAt ν es bs p).isSome) : events δ ν es bs = l :=
  eq_of_pairwise_before pairwise_events h₁ fun p => mem_events.trans (h₂ p).symm

/-- The skeleton of the sweep is the skeleton along the list of events. -/
theorem skel_eq_skelOf : skel δ ν es bs = skelOf δ ν es bs (events δ ν es bs) := rfl

/-- The generator at a box is its morphism variable. -/
theorem genAt_of_box {p : ℝ × ℝ} {b : (ℝ × ℝ) × S.Mor} (hb : b ∈ bs) (hp : b.1 = p)
    (hnd : (bs.map Prod.fst).Nodup) : genAt ν es bs p = some (Gen.box b.2) := by
  have h : bs.find? (fun b => decide (b.1 = p)) = some b :=
    find?_eq_some_of_unique hb (by simpa using hp) fun x hx hx' =>
      List.inj_on_of_nodup_map hnd hx hb ((by simpa using hx' : x.1 = p).trans hp.symm)
  unfold genAt
  rw [h]

/-- The generator at a point that is not a box and where exactly one edge ends and exactly
one edge starts. -/
theorem genAt_of_joint {p : ℝ × ℝ} {e e' : Edge S.Obj} (hp : p ∉ bs.map Prod.fst) (he : e ∈ es)
    (he' : e' ∈ es) (h : e.tgt = p) (h' : e'.src = p) (hu : ∀ f ∈ es, f.tgt = p → f = e)
    (hu' : ∀ f ∈ es, f.src = p → f = e') :
    genAt ν es bs p = if ν e = ν e' then none
      else if Even (ν e) then some (Gen.cap (e.obj, min (ν e) (ν e')))
      else some (Gen.cup (e.obj, min (ν e) (ν e'))) := by
  have h1 : bs.find? (fun b => decide (b.1 = p)) = none :=
    List.find?_eq_none.2 fun x hx => by
      simpa using fun hxp : x.1 = p => hp (List.mem_map.2 ⟨x, hx, hxp⟩)
  have h2 : es.find? (fun e => decide (e.tgt = p)) = some e :=
    find?_eq_some_of_unique he (by simpa using h) fun x hx hx' => hu x hx (by simpa using hx')
  have h3 : es.find? (fun e => decide (e.src = p)) = some e' :=
    find?_eq_some_of_unique he' (by simpa using h') fun x hx hx' => hu' x hx (by simpa using hx')
  unfold genAt
  rw [h1, h2, h3]

/-- No generator at a point that is not a box and where no edge ends. -/
theorem genAt_eq_none_of_forall_tgt_ne {p : ℝ × ℝ} (hp : p ∉ bs.map Prod.fst)
    (h : ∀ e ∈ es, e.tgt ≠ p) : genAt ν es bs p = none := by
  by_contra hne
  have h1 := mem_of_genAt_isSome (Option.isSome_iff_ne_none.2 hne)
  rcases List.mem_append.1 h1 with h1 | h1
  · exact hp h1
  · obtain ⟨e, he, hep⟩ := List.mem_map.1 h1
    exact h e he hep

/-- No generator at a point that is not a box and where no edge starts. -/
theorem genAt_eq_none_of_forall_src_ne {p : ℝ × ℝ} (hp : p ∉ bs.map Prod.fst)
    (h : ∀ e ∈ es, e.src ≠ p) : genAt ν es bs p = none := by
  have h1 : bs.find? (fun b => decide (b.1 = p)) = none :=
    List.find?_eq_none.2 fun x hx => by
      simpa using fun hxp : x.1 = p => hp (List.mem_map.2 ⟨x, hx, hxp⟩)
  have h3 : es.find? (fun e => decide (e.src = p)) = none :=
    List.find?_eq_none.2 fun x hx => by simpa using h x hx
  unfold genAt
  rw [h1, h3]
  cases es.find? (fun e => decide (e.tgt = p)) <;> rfl

/-- The generators only depend on the winding numbers of the edges of the configuration. -/
theorem genAt_congr_num {ν' : Edge S.Obj → ℤ} (h : ∀ e ∈ es, ν e = ν' e) (p : ℝ × ℝ) :
    genAt ν es bs p = genAt ν' es bs p := by
  unfold genAt
  split
  · rfl
  · split
    · rename_i e e' he he'
      rw [h e (List.mem_of_find?_eq_some he), h e' (List.mem_of_find?_eq_some he')]
    · rfl

/-- The sweep only depends on the winding numbers of the edges of the configuration. -/
theorem sweepAt_congr_num {ν' : Edge S.Obj → ℤ} (h : ∀ e ∈ es, ν e = ν' e)
    (X : List (S.Obj × ℤ)) : sweepAt δ ν es bs X = sweepAt δ ν' es bs X := by
  have hfun : genAt ν es bs = genAt ν' es bs := funext (genAt_congr_num h)
  simp only [sweepAt, skel, events, hfun]

/-- The number of edges passing above a point only depends on the order in which the sweep line
passes the point and the end points of the edges. -/
theorem above_congr_tilt {α : Type u} {δ δ' : ℝ} {es : List (Edge α)} {p : ℝ × ℝ}
    (h : ∀ w, (∃ e ∈ es, e.EndsAt w) →
      (Before δ' p w ↔ Before δ p w) ∧ (Before δ' w p ↔ Before δ w p)) :
    above δ' es p = above δ es p := by
  classical
  unfold above
  refine List.countP_congr fun e he => ?_
  have h1 := h e.src ⟨e, he, Or.inl rfl⟩
  have h2 := h e.tgt ⟨e, he, Or.inr rfl⟩
  rw [decide_eq_true_iff, decide_eq_true_iff]
  simp only [Edge.PassesAbove, h1.1, h1.2, h2.1, h2.2]

/-- The sweep depends on the tilt only through the order in which the sweep line passes the
events and the end points of the edges. -/
theorem sweepAt_congr_tilt {δ' : ℝ}
    (h : ∀ u, (genAt ν es bs u).isSome → ∀ w,
      ((∃ e ∈ es, e.EndsAt w) ∨ (genAt ν es bs w).isSome) →
        (Before δ' u w ↔ Before δ u w) ∧ (Before δ' w u ↔ Before δ w u))
    (X : List (S.Obj × ℤ)) : sweepAt δ' ν es bs X = sweepAt δ ν es bs X := by
  have h1 : events δ' ν es bs = events δ ν es bs := by
    refine events_eq_of ?_ fun p => mem_events
    exact (pairwise_events (δ := δ) (ν := ν) (es := es) (bs := bs)).imp_of_mem
      fun {a b} ha hb hab => ((h a (mem_events.1 ha) b (Or.inr (mem_events.1 hb))).1).2 hab
  unfold sweepAt skel
  rw [h1]
  congr 1
  refine List.filterMap_congr fun p hp => ?_
  rw [above_congr_tilt fun w hw => h p (mem_events.1 hp) w (Or.inl hw)]

/-- Writing the winding numbers `ν` into the edges does not change the sweep. -/
theorem sweepAt_setNum (X : List (S.Obj × ℤ)) :
    sweepAt δ Edge.num (es.map (Edge.setNum ν)) bs X = sweepAt δ ν es bs X := by
  have h1 : ∀ p, genAt Edge.num (es.map (Edge.setNum ν)) bs p = genAt ν es bs p := by
    intro p
    unfold genAt
    rw [List.find?_map, List.find?_map]
    have e1 : ((fun e : Edge S.Obj => decide (e.tgt = p)) ∘ Edge.setNum ν) =
        fun e => decide (e.tgt = p) := rfl
    have e2 : ((fun e : Edge S.Obj => decide (e.src = p)) ∘ Edge.setNum ν) =
        fun e => decide (e.src = p) := rfl
    rw [e1, e2]
    split
    · rfl
    · cases es.find? (fun e => decide (e.tgt = p)) <;>
        cases es.find? (fun e => decide (e.src = p)) <;> rfl
  have h2 : ∀ p, above δ (es.map (Edge.setNum ν)) p = above δ es p := by
    intro p
    unfold above
    rw [List.countP_map]
    rfl
  have hfun : genAt Edge.num (es.map (Edge.setNum ν)) bs = genAt ν es bs := funext h1
  have hfun2 : above δ (es.map (Edge.setNum ν)) = above δ es := funext h2
  have h3 : (es.map (Edge.setNum ν)).map Edge.tgt = es.map Edge.tgt := by
    rw [List.map_map]
    rfl
  simp only [sweepAt, skel, events, hfun, hfun2, h3]

end Sweep

namespace WordCat

variable {T : Sig.{u}}

/-- The word of a concatenation of skeletons. -/
theorem foldWord_append (X : List T.Label) (l l' : List (ℕ × Gen T)) :
    foldWord X (l ++ l') = foldWord X l ++ foldWord (foldState X l) l' := by
  induction l generalizing X with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, g⟩ := a
    simp only [List.cons_append, foldWord, foldState, ih]

/-- The list of strands reached after a concatenation of skeletons. -/
theorem foldState_append (X : List T.Label) (l l' : List (ℕ × Gen T)) :
    foldState X (l ++ l') = foldState (foldState X l) l' := by
  induction l generalizing X with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, g⟩ := a
    simp only [List.cons_append, foldState, ih]

/-- A word given by positions and generators is a path when its first slab fits the list of
strands and the rest is a path. -/
theorem isPath_foldWord_cons {X Y : List T.Label} {k : ℕ} {g : Gen T} {l : List (ℕ × Gen T)} :
    IsPath X (foldWord X ((k, g) :: l)) Y ↔
      X = X.take k ++ (g.dom ++ X.drop (k + g.dom.length)) ∧
      IsPath (X.take k ++ (g.cod ++ X.drop (k + g.dom.length)))
        (foldWord (X.take k ++ (g.cod ++ X.drop (k + g.dom.length))) l) Y := Iff.rfl

/-- A path given by positions and generators ends at the list of strands that it reaches. -/
theorem IsPath.foldState_eq {X Y : List T.Label} {l : List (ℕ × Gen T)}
    (h : IsPath X (foldWord X l) Y) : foldState X l = Y := by
  induction l generalizing X with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨k, g⟩ := a
    exact ih h.2

/-- A word given by positions and generators is a path to the list of strands that it reaches
as soon as it is a path. -/
theorem IsPath.to_foldState {X Y : List T.Label} {l : List (ℕ × Gen T)}
    (h : IsPath X (foldWord X l) Y) : IsPath X (foldWord X l) (foldState X l) := by
  rw [h.foldState_eq]
  exact h

/-- The word of a concatenation of skeletons is a path when both parts are paths. -/
theorem isPath_foldWord_append {X Y : List T.Label} {l l' : List (ℕ × Gen T)} :
    IsPath X (foldWord X (l ++ l')) Y ↔ IsPath X (foldWord X l) (foldState X l) ∧
      IsPath (foldState X l) (foldWord (foldState X l) l') Y := by
  rw [foldWord_append, isPath_append_iff]
  constructor
  · rintro ⟨M, h1, h2⟩
    obtain rfl := h1.foldState_eq
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2⟩

/-- The first slab of a word given by positions and generators, when the list of strands is
split at the position. -/
theorem foldWord_cons_append (A B : List T.Label) (g : Gen T) (l : List (ℕ × Gen T)) :
    foldWord (A ++ (g.dom ++ B)) ((A.length, g) :: l) =
      ⟨A, g, B⟩ :: foldWord (A ++ (g.cod ++ B)) l := by
  have h1 : (A ++ (g.dom ++ B)).take A.length = A := by simp
  have h2 : (A ++ (g.dom ++ B)).drop (A.length + g.dom.length) = B := by
    rw [← List.append_assoc, ← List.length_append, List.drop_left]
  simp only [foldWord, h1, h2]

/-- A typed word has the same class as itself. -/
theorem Eqv.refl {X Y : List T.Label} {w : List (Slab T)} (h : IsPath X w Y) : Eqv X Y w w :=
  ⟨h, h, rfl⟩

/-- Equality of classes is symmetric. -/
theorem Eqv.symm {X Y : List T.Label} {w w' : List (Slab T)} (h : Eqv X Y w w') :
    Eqv X Y w' w := by
  obtain ⟨h1, h2, e⟩ := h
  exact ⟨h2, h1, e.symm⟩

/-- Equality of classes is transitive. -/
theorem Eqv.trans {X Y : List T.Label} {w w' w'' : List (Slab T)} (h : Eqv X Y w w')
    (h' : Eqv X Y w' w'') : Eqv X Y w w'' := by
  obtain ⟨h1, h2, e⟩ := h
  obtain ⟨h3, h4, e'⟩ := h'
  exact ⟨h1, h4, e.trans e'⟩

/-- A typed word has the same class as a word obtained from it by rewriting steps. -/
theorem Eqv.of_steps {X Y : List T.Label} {w w' : List (Slab T)} (h : Steps w w')
    (hw : IsPath X w Y) : Eqv X Y w w' :=
  ⟨hw, Steps.isPath h hw, homMk_eq_of_steps (X := Obj.mk X) (Y := Obj.mk Y) h hw _⟩

/-- Equal typed words have the same class. -/
theorem Eqv.of_eq {X Y : List T.Label} {w w' : List (Slab T)} (h : w = w')
    (hw : IsPath X w Y) : Eqv X Y w w' := by
  subst h
  exact Eqv.refl hw

/-- The first of two words with the same class is a path. -/
theorem Eqv.isPath_left {X Y : List T.Label} {w w' : List (Slab T)} (h : Eqv X Y w w') :
    IsPath X w Y := h.1

/-- The second of two words with the same class is a path. -/
theorem Eqv.isPath_right {X Y : List T.Label} {w w' : List (Slab T)} (h : Eqv X Y w w') :
    IsPath X w' Y := h.2.1

/-- Two words with the same class give the same morphism of the word category. -/
theorem Eqv.homMk_eq {X Y : List T.Label} {w w' : List (Slab T)} (h : Eqv X Y w w')
    (p : IsPath X w Y) (p' : IsPath X w' Y) :
    homMk (⟨w, p⟩ : Word (Obj.mk X) (Obj.mk Y)) = homMk ⟨w', p'⟩ := h.2.2

/-- Equality of classes is compatible with concatenation. -/
theorem Eqv.append {X Y Z : List T.Label} {w w' v v' : List (Slab T)} (h : Eqv X Y w w')
    (h' : Eqv Y Z v v') : Eqv X Z (w ++ v) (w' ++ v') := by
  obtain ⟨h1, h2, e⟩ := h
  obtain ⟨h3, h4, e'⟩ := h'
  refine ⟨h1.append h3, h2.append h4, ?_⟩
  have := congrArg₂ (fun (f : (Obj.mk X : Obj T) ⟶ Obj.mk Y) (g : (Obj.mk Y : Obj T) ⟶ Obj.mk Z) =>
    CategoryTheory.CategoryStruct.comp f g) e e'
  exact this

/-- A family of words that is locally constant up to equality of classes on an interval has
the same class at the two ends. -/
theorem eqv_of_locally {X Y : List T.Label} {w : ℝ → List (Slab T)} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ∀ᶠ t' in 𝓝[Set.Icc a b] t, Eqv X Y (w t) (w t')) :
    Eqv X Y (w a) (w b) := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab
  have haa : Eqv X Y (w a) (w a) := (h a ha).self_of_nhdsWithin ha
  have hcl : IsClosed ({t | Eqv X Y (w a) (w t)} ∩ Set.Icc a b) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Set.Icc a b :=
      (closure_minimal Set.inter_subset_right isClosed_Icc) ht
    have h1 := mem_closure_iff_frequently.1 ht
    have h2 := eventually_nhdsWithin_iff.1 (h t htI)
    obtain ⟨t', ⟨ht', ht'I⟩, h3⟩ := (h1.and_eventually h2).exists
    exact ⟨ht'.trans (h3 ht'I).symm, htI⟩
  have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (a := a) (b := b) haa (fun t ht => by
    have h2 := eventually_nhdsWithin_iff.1 (h t ⟨ht.2.1, ht.2.2.le⟩)
    have h3 : Set.Ioc t b ∈ 𝓝[>] t := Ioc_mem_nhdsGT ht.2.2
    filter_upwards [nhdsWithin_le_nhds h2, h3] with t' h4 h5
    exact Eqv.trans ht.1 (h4 ⟨ht.2.1.trans h5.1.le, h5.2⟩))
  exact hsub (Set.right_mem_Icc.2 hab)

end WordCat

end Autonomous
