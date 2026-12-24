import DisCoLean.Double.Run

/-!
# The events of a run determine the cell

`Run.faithful`: two cells of `F_sig S` with the same source and the same
events, run on items whose labels are distinct and none of which ends another
one (`Good`), are equal. The labels make each event name the items it
consumed: a label `i :: w` is made only when `w` is consumed, so a label of the
input is never made again (`gone`). The first layer of one diagram is then an
event of the other, whose layers before it fire on items beside its own; it
moves to the front by interchanges (`front`), and the rest follows by
induction.
-/

namespace DisCoLean.Double

universe u

namespace Path

variable {O : Type u} {E : O → O → Type u}

/-- The number of edges of a path. -/
def size {A : O} : {B : O} → Path E A B → Nat
  | _, .nil _ => 0
  | _, .cons p _ => size p + 1

@[simp] theorem size_nil (A : O) : (nil A : Path E A A).size = 0 := rfl

@[simp] theorem size_cons {A B C : O} (p : Path E A B) (e : E B C) :
    (cons p e).size = p.size + 1 := rfl

@[simp] theorem size_append {A B C : O} (p : Path E A B) (q : Path E B C) :
    (p ++ q).size = p.size + q.size := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih]; omega

/-- Two factorisations of a path, the first one cut before the second. -/
theorem append_eq_append {A X Y : O} (p1 : Path E A X) (q1 : Path E A Y) :
    ∀ {B : O} (p2 : Path E X B) (q2 : Path E Y B), p1 ++ p2 = q1 ++ q2 → p1.size ≤ q1.size →
      ∃ w : Path E X Y, q1 = p1 ++ w ∧ p2 = w ++ q2 := by
  intro B p2 q2 h hs
  induction q2 with
  | nil => exact ⟨p2, h.symm, rfl⟩
  | cons q2 e ih =>
    cases p2 with
    | nil =>
      have := congrArg size h
      simp at this; omega
    | cons p2 e' =>
      simp only [append_cons] at h
      injection h with h1 h0 h2 h3
      subst h1
      obtain ⟨w, hw1, hw2⟩ := ih p2 (eq_of_heq h2)
      exact ⟨w, hw1, by rw [hw2, eq_of_heq h3]; rfl⟩

/-- A path of no edges is an identity. -/
theorem eq_nil_of_size {A B : O} (p : Path E A B) (h : p.size = 0) :
    ∃ _ : A = B, HEq p (nil A : Path E A A) := by
  cases p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons p _ => simp at h

theorem append_left_cancel {A B C : O} (p : Path E A B) (q q' : Path E B C) (h : p ++ q = p ++ q') :
    q = q' := by
  obtain ⟨w, h1, h2⟩ := append_eq_append p p q q' h (Nat.le_refl _)
  have : w.size = 0 := by have := congrArg size h1; simp at this; omega
  obtain ⟨_, hw⟩ := eq_nil_of_size w this
  cases eq_of_heq hw
  simpa using h2

end Path

namespace Run

open Free

variable {S : Signature.{u}}

theorem len_eq_size {A B : S.Ob} (p : S.Stair A B) : len p = p.size := by
  induction p with
  | nil => simp
  | cons p e ih => cases e <;> simp [len, kinds, ih] at * <;> omega

/-! ## Labels -/

/-- `s` ends `r` and is shorter. -/
def PSuf (s r : List Nat) : Prop := ∃ p, p ≠ [] ∧ r = p ++ s

theorem psuf_cons (s w : List Nat) (i : Nat) : PSuf s (i :: w) ↔ s = w ∨ PSuf s w := by
  constructor
  · rintro ⟨p, hp, e⟩
    cases p with
    | nil => exact absurd rfl hp
    | cons j p =>
      simp only [List.cons_append, List.cons.injEq] at e
      by_cases hp' : p = []
      · subst hp'; left; simpa using e.2.symm
      · right; exact ⟨p, hp', e.2⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨[i], by simp, rfl⟩
    · exact ⟨i :: p, by simp, rfl⟩

theorem psuf_trans {s r t : List Nat} (h1 : PSuf s r) (h2 : PSuf r t) : PSuf s t := by
  obtain ⟨p, hp, rfl⟩ := h1
  obtain ⟨q, _, rfl⟩ := h2
  exact ⟨q ++ p, by simp [hp], by simp⟩

theorem psuf_length {s r : List Nat} (h : PSuf s r) : s.length < r.length := by
  obtain ⟨p, hp, rfl⟩ := h
  have : p.length ≠ 0 := by simpa using hp
  simp; omega

/-- Distinct labels, none of which ends another one. -/
structure Good (st : List Item) : Prop where
  nodup : (labels st).Nodup
  anti : ∀ s ∈ labels st, ∀ r ∈ labels st, ¬ PSuf s r

/-- The label every output of a firing extends. -/
abbrev root (D : List Item) : List Nat := (D.headD ([], 0)).1

theorem root_mem {D : List Item} (h : D ≠ []) : root D ∈ labels D := by
  cases D with
  | nil => exact absurd rfl h
  | cons d D => simp [root, labels]

theorem outs_labels (W H : Rat) (nV nH : Nat) (lab : List Nat) (i : Nat) (ks : List Bool) :
    (labels (outs W H nV nH lab i ks)).Nodup ∧
      ∀ r ∈ labels (outs W H nV nH lab i ks), ∃ j, i ≤ j ∧ r = j :: lab := by
  induction ks generalizing i with
  | nil => simp [outs]
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := ih (i + 1)
    refine ⟨?_, ?_⟩
    · simp only [outs, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, h1⟩
      obtain ⟨j, hj, e⟩ := h2 _ hm
      simp at e; omega
    · simp only [outs, List.map_cons, List.mem_cons]
      rintro r (rfl | hr)
      · exact ⟨i, Nat.le_refl _, rfl⟩
      · obtain ⟨j, hj, e⟩ := h2 r hr; exact ⟨j, by omega, e⟩

theorem fire_nodup {X Y : S.Ob} (b : S.Box X Y) (D : List Item) : (labels (fire b D)).Nodup :=
  (outs_labels _ _ _ _ _ _ _).1

theorem fire_label {X Y : S.Ob} (b : S.Box X Y) (D : List Item) {r : List Nat}
    (h : r ∈ labels (fire b D)) : ∃ i, r = i :: root D := by
  obtain ⟨j, _, e⟩ := (outs_labels _ _ _ _ _ _ _).2 r h
  exact ⟨j, e⟩

theorem good_step {X Y : S.Ob} (b : S.Box X Y) {P D T : List Item} (hg : Good (P ++ D ++ T))
    (hD : D ≠ []) : Good (P ++ fire b D ++ T) := by
  have hn := hg.nodup
  simp only [labels, List.map_append, List.nodup_append, List.mem_append] at hn
  have hw := root_mem hD
  have mem : ∀ r, r ∈ labels (P ++ D ++ T) ↔ r ∈ labels P ∨ r ∈ labels D ∨ r ∈ labels T := by
    intro r; simp [labels]
  have anti := fun s hs r hr => hg.anti s ((mem s).2 hs) r ((mem r).2 hr)
  have fresh : ∀ r ∈ labels (fire b D), r ∉ labels P ∧ r ∉ labels T := by
    intro r hr
    obtain ⟨i, rfl⟩ := fire_label b D hr
    have hp : PSuf (root D) (i :: root D) := (psuf_cons _ _ _).2 (Or.inl rfl)
    exact ⟨fun h => anti _ (Or.inr (Or.inl hw)) _ (Or.inl h) hp,
      fun h => anti _ (Or.inr (Or.inl hw)) _ (Or.inr (Or.inr h)) hp⟩
  refine ⟨?_, ?_⟩
  · simp only [labels, List.map_append, List.nodup_append, List.mem_append]
    refine ⟨⟨hn.1.1, fire_nodup b D, fun a ha c hc e => (fresh c hc).1 (e ▸ ha)⟩, hn.2.1,
      fun a ha c hc e => ?_⟩
    rcases ha with ha | ha
    · exact hn.2.2 a (Or.inl ha) c hc e
    · exact (fresh a ha).2 (e ▸ hc)
  · intro s hs r hr hsr
    simp only [labels, List.map_append, List.mem_append] at hs hr
    have hs' : s ∈ labels (fire b D) ∨ s ∈ labels P ∨ s ∈ labels T := by
      rcases hs with (hs | hs) | hs <;> simp_all
    have hr' : r ∈ labels (fire b D) ∨ r ∈ labels P ∨ r ∈ labels T := by
      rcases hr with (hr | hr) | hr <;> simp_all
    rcases hs' with hs' | hs' <;> rcases hr' with hr' | hr'
    · obtain ⟨i, rfl⟩ := fire_label b D hs'
      obtain ⟨j, rfl⟩ := fire_label b D hr'
      have := psuf_length hsr; simp at this
    · obtain ⟨i, rfl⟩ := fire_label b D hs'
      exact anti _ (Or.inr (Or.inl hw)) r (by rcases hr' with h | h <;> simp [h])
        (psuf_trans ((psuf_cons _ _ _).2 (Or.inl rfl)) hsr)
    · obtain ⟨j, rfl⟩ := fire_label b D hr'
      rcases (psuf_cons _ _ _).1 hsr with rfl | h
      · rcases hs' with h | h
        · exact hn.1.2.2 _ h _ hw rfl
        · exact hn.2.2 _ (Or.inr hw) _ h rfl
      · exact anti s (by rcases hs' with h | h <;> simp [h]) _ (Or.inr (Or.inl hw)) h
    · exact anti s (by rcases hs' with h | h <;> simp [h]) r (by rcases hr' with h | h <;> simp [h]) hsr

theorem dom_ne (hS : Scope S) {X Y : S.Ob} (b : S.Box X Y) (D : List Item)
    (h : D.length = len (S.dom b)) : D ≠ [] := by
  intro e; subst e
  have := List.length_pos_of_mem (hS _ _ b).1
  simp [len] at h; omega

theorem lab_app (P D T : List Item) (r : List Nat) :
    r ∈ labels (P ++ D ++ T) ↔ r ∈ labels P ∨ r ∈ labels D ∨ r ∈ labels T := by
  simp only [labels, List.map_append, List.mem_append, or_assoc]

theorem lab_mem {d : Item} {D : List Item} (h : d ∈ D) : d.1 ∈ labels D :=
  List.mem_map_of_mem (f := Prod.fst) h

/-! ## Labels made later -/

/-- Every label an event consumes is an input or extends one. -/
theorem reach (hS : Scope S) (x y : Rat) {A B : S.Ob} : ∀ (L : List (Layer S A B))
    (s : S.Stair A B), Chain s L → ∀ st : List Item, st.length = len s → ∀ e,
      (run x y st L).1 e → ∀ r ∈ e.ins, r ∈ labels st ∨ ∃ s0 ∈ labels st, PSuf s0 r := by
  intro L
  induction L with
  | nil => intro s _ st _ e he; exact he.elim
  | cons l L ih =>
    intro s hc st hl e he r hr
    obtain ⟨P, D, T, rfl, hP, hD, hT⟩ := layer_split l _ (hl.trans (congrArg len hc.1.symm))
    have hs := step_app x y l P D T hP hD
    have hD0 := dom_ne hS l.box D hD
    simp only [run, hs] at he
    rcases he with rfl | he
    · exact Or.inl ((lab_app _ _ _ _).2 (Or.inr (Or.inl (by simpa [mkEv] using hr))))
    · have hl' : (P ++ fire l.box D ++ T).length = len l.tgt := by
        simp [Layer.tgt, len_append, hP, hT]
      have mem : ∀ t, t ∈ labels (P ++ fire l.box D ++ T) →
          t ∈ labels (P ++ D ++ T) ∨ PSuf (root D) t := by
        intro t ht
        simp only [labels, List.map_append, List.mem_append] at ht
        rcases ht with (ht | ht) | ht
        · exact Or.inl ((lab_app _ _ _ _).2 (Or.inl ht))
        · right; obtain ⟨i, rfl⟩ := fire_label l.box D ht
          exact (psuf_cons _ _ _).2 (Or.inl rfl)
        · exact Or.inl ((lab_app _ _ _ _).2 (Or.inr (Or.inr ht)))
      have hw : root D ∈ labels (P ++ D ++ T) := (lab_app _ _ _ _).2 (Or.inr (Or.inl (root_mem hD0)))
      rcases ih l.tgt hc.2 _ hl' e he r hr with h | ⟨s0, hs0, h⟩
      · rcases mem r h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨_, hw, h⟩
      · rcases mem s0 hs0 with h' | h'
        · exact Or.inr ⟨s0, h', h⟩
        · exact Or.inr ⟨_, hw, psuf_trans h' h⟩

/-- A consumed label is never consumed again. -/
theorem gone (hS : Scope S) (x y : Rat) {A B : S.Ob} (l : Layer S A B) (L : List (Layer S A B))
    (hc : Chain l.tgt L) (P D T : List Item) (hg : Good (P ++ D ++ T))
    (hP : P.length = len l.left) (hD : D.length = len (S.dom l.box))
    (hT : T.length = len l.right) :
    ∀ r ∈ labels D, ∀ e, (run x y (P ++ fire l.box D ++ T) L).1 e → r ∉ e.ins := by
  intro r hr e he hre
  have hD0 := dom_ne hS l.box D hD
  have hl' : (P ++ fire l.box D ++ T).length = len l.tgt := by
    simp [Layer.tgt, len_append, hP, hT]
  have inSt : ∀ t, t ∈ labels D → t ∈ labels (P ++ D ++ T) :=
    fun t ht => (lab_app _ _ _ _).2 (Or.inr (Or.inl ht))
  have hn := hg.nodup
  simp only [labels, List.map_append, List.nodup_append, List.mem_append] at hn
  have old : ∀ t, t ∈ labels P ∨ t ∈ labels T → t ∈ labels (P ++ D ++ T) := by
    rintro t (ht | ht)
    · exact (lab_app _ _ _ _).2 (Or.inl ht)
    · exact (lab_app _ _ _ _).2 (Or.inr (Or.inr ht))
  have hw := inSt _ (root_mem hD0)
  have cases' : ∀ t, t ∈ labels (P ++ fire l.box D ++ T) →
      (t ∈ labels P ∨ t ∈ labels T) ∨ ∃ i, t = i :: root D := by
    intro t ht
    simp only [labels, List.map_append, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact Or.inl (Or.inl ht)
    · exact Or.inr (fire_label l.box D ht)
    · exact Or.inl (Or.inr ht)
  rcases reach hS x y L l.tgt hc _ hl' e he r hre with h | ⟨s0, hs0, h⟩
  · rcases cases' r h with (h' | h') | ⟨i, rfl⟩
    · exact hn.1.2.2 _ h' _ hr rfl
    · exact hn.2.2 _ (Or.inr hr) _ h' rfl
    · exact hg.anti _ hw _ (inSt _ hr) ((psuf_cons _ _ _).2 (Or.inl rfl))
  · rcases cases' s0 hs0 with h' | ⟨i, rfl⟩
    · exact hg.anti _ (old _ h') _ (inSt _ hr) h
    · exact hg.anti _ hw _ (inSt _ hr) (psuf_trans ((psuf_cons _ _ _).2 (Or.inl rfl)) h)

/-! ## Positions -/

theorem pos_eq {P D T P1 D1 T1 : List Item} (hn : (labels (P ++ D ++ T)).Nodup)
    (e : P ++ D ++ T = P1 ++ D1 ++ T1) (hl : labels D = labels D1) (hD : D ≠ []) : P = P1 := by
  obtain ⟨d, D', rfl⟩ : ∃ d D', D = d :: D' := by
    cases D; exact absurd rfl hD; exact ⟨_, _, rfl⟩
  obtain ⟨d1, D1', rfl⟩ : ∃ d D', D1 = d :: D' := by
    cases D1; simp [labels] at hl; exact ⟨_, _, rfl⟩
  have hd : d.1 = d1.1 := by simp only [labels, List.map_cons, List.cons.injEq] at hl; exact hl.1
  have hn1 : (labels (P1 ++ (d1 :: D1' ++ T1))).Nodup := by rw [← List.append_assoc, ← e]; exact hn
  have hn0 : (labels (P ++ (d :: D' ++ T))).Nodup := by rw [← List.append_assoc]; exact hn
  rw [List.append_assoc, List.append_assoc] at e
  simp only [labels, List.map_append, List.nodup_append] at hn0 hn1
  rcases List.append_eq_append_iff.1 e with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · cases as with
    | nil => rw [List.append_nil] at h1; exact h1.symm
    | cons a as =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd hd (hn1.2.2 d.1 (lab_mem (by rw [h1, h2.1]; simp)) d1.1 (by simp))
  · cases bs with
    | nil => rw [List.append_nil] at h1; exact h1
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd hd.symm (hn0.2.2 d1.1 (lab_mem (by rw [h1, ← h2.1]; simp)) d.1 (by simp))

theorem pos_disj {P D T P0 D0 T0 : List Item} (e : P ++ D ++ T = P0 ++ D0 ++ T0) (hD : D ≠ [])
    (hD0 : D0 ≠ []) (hd : ∀ r ∈ labels D, r ∉ labels D0) :
    (∃ M, P0 = P ++ D ++ M) ∨ ∃ M, P = P0 ++ D0 ++ M := by
  rw [List.append_assoc, List.append_assoc] at e
  rcases List.append_eq_append_iff.1 e with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · rcases List.append_eq_append_iff.1 h2 with ⟨cs, h3, _⟩ | ⟨cs, h3, h4⟩
    · exact Or.inl ⟨cs, by rw [h1, h3, List.append_assoc]⟩
    · cases cs with
      | nil => exact Or.inl ⟨[], by simp [h1, h3]⟩
      | cons c cs =>
        obtain ⟨d0, D0', rfl⟩ : ∃ d D', D0 = d :: D' := by
          cases D0; exact absurd rfl hD0; exact ⟨_, _, rfl⟩
        simp only [List.cons_append, List.cons.injEq] at h4
        exact absurd (lab_mem (by simp) : d0.1 ∈ labels (d0 :: D0'))
          (hd d0.1 (lab_mem (by rw [h3, h4.1]; simp)))
  · rcases List.append_eq_append_iff.1 h2 with ⟨cs, h3, _⟩ | ⟨cs, h3, h4⟩
    · exact Or.inr ⟨cs, by rw [h1, h3, List.append_assoc]⟩
    · cases cs with
      | nil => exact Or.inr ⟨[], by simp [h1, h3]⟩
      | cons c cs =>
        obtain ⟨d, D', rfl⟩ : ∃ d D', D = d :: D' := by
          cases D; exact absurd rfl hD; exact ⟨_, _, rfl⟩
        simp only [List.cons_append, List.cons.injEq] at h4
        exact (hd d.1 (lab_mem (by simp)) (lab_mem (by rw [h3, h4.1]; simp))).elim

/-! ## Faithfulness -/

/-- An event that consumes a segment of the input is fired by a layer that
interchanges bring to the front. -/
theorem front (hS : Scope S) (x y : Rat) {A B : S.Ob} : ∀ (L : List (Layer S A B))
    (s : S.Stair A B), Chain s L → ∀ st : List Item, st.length = len s → Good st →
    ∀ P D T : List Item, st = P ++ D ++ T → D ≠ [] → ∀ e, (run x y st L).1 e →
      e.ins = labels D → ∃ l L', Interchanged L (l :: L') ∧ (step x y st l).1 = e := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ _ _ _ _ _ e he; exact he.elim
  | cons l0 L0 ih =>
    intro s hc st hl hg P D T hst hD e he hins
    rcases he with he | he
    · exact ⟨l0, L0, .refl _, he.symm⟩
    obtain ⟨u0, b0, v0⟩ := l0
    obtain ⟨P0, D0, T0, rfl, hP0, hD0, hT0⟩ :=
      layer_split (⟨u0, b0, v0⟩ : Layer S A B) st (hl.trans (congrArg len hc.1.symm))
    simp only at hP0 hD0 hT0
    have hs0 := step_app x y (⟨u0, b0, v0⟩ : Layer S A B) P0 D0 T0 hP0 hD0
    rw [hs0] at he
    have hD0' := dom_ne hS b0 D0 hD0
    have hdisj : ∀ r ∈ labels D, r ∉ labels D0 := fun r hr hr0 =>
      gone hS x y (⟨u0, b0, v0⟩ : Layer S A B) L0 hc.2 P0 D0 T0 hg hP0 hD0 hT0 r hr0 e he (hins ▸ hr)
    have hg1 := good_step b0 hg hD0'
    have hl1 : (P0 ++ fire b0 D0 ++ T0).length = len (Layer.tgt (⟨u0, b0, v0⟩ : Layer S A B)) := by
      simp [Layer.tgt, len_append, hP0, hT0]
    have offset : ∀ (P' T' : List Item) (l1 : Layer S A B) (L1 : List (Layer S A B)),
        P0 ++ fire b0 D0 ++ T0 = P' ++ D ++ T' →
        Chain (Layer.tgt (⟨u0, b0, v0⟩ : Layer S A B)) (l1 :: L1) →
        (step x y (P0 ++ fire b0 D0 ++ T0) l1).1 = e →
        len l1.left = P'.length ∧ len (S.dom l1.box) = D.length := by
      intro P' T' l1 L1 he1 hc1 hev
      obtain ⟨P1, D1, T1, h1, hP1, hD1, hT1⟩ := layer_split l1 (P0 ++ fire b0 D0 ++ T0)
        (hl1.trans (congrArg len hc1.1.symm))
      rw [h1, step_app x y l1 P1 D1 T1 hP1 hD1] at hev
      have hlab : labels D = labels D1 := by rw [← hins, ← hev]; rfl
      have := pos_eq (hg1.nodup.sublist (by rw [he1]; exact List.Sublist.refl _ |>.map _))
        (he1.symm.trans h1) hlab hD
      refine ⟨by rw [← hP1, this], ?_⟩
      rw [← hD1]; simpa using (congrArg List.length hlab).symm
    rcases pos_disj hst.symm hD hD0' hdisj with ⟨M, hM⟩ | ⟨M, hM⟩
    · -- the event is on the left of the first layer
      obtain ⟨l1, L1, hi, hev⟩ := ih _ hc.2 _ hl1 hg1 P D (M ++ fire b0 D0 ++ T0)
        (by rw [hM]; simp) hD e he hins
      have hc1 := (hi.chain_iff _).1 hc.2
      obtain ⟨o1, o2⟩ := offset P (M ++ fire b0 D0 ++ T0) l1 L1 (by rw [hM]; simp) hc1 hev
      obtain ⟨u1, b1, v1⟩ := l1
      have hpath : (u1 ++ S.dom b1) ++ v1 = u0 ++ (S.cod b0 ++ v0) := by
        have := hc1.1; simp only [Layer.src, Layer.tgt, Path.append_assoc] at this ⊢; exact this
      obtain ⟨w, rfl, rfl⟩ := Path.append_eq_append (u1 ++ S.dom b1) u0 v1 (S.cod b0 ++ v0) hpath
        (by
          have := congrArg List.length hM
          simp only [List.length_append] at this
          rw [← len_eq_size, ← len_eq_size, len_append]; simp only at o1 o2; omega)
      have hsw : Swap (⟨u1, b1, w ++ S.dom b0 ++ v0⟩ : Layer S A B) ⟨u1 ++ S.cod b1 ++ w, b0, v0⟩
          ⟨u1 ++ S.dom b1 ++ w, b0, v0⟩ ⟨u1, b1, w ++ S.cod b0 ++ v0⟩ :=
        ⟨_, _, _, _, u1, b1, w, b0, v0, rfl, rfl, rfl, rfl⟩
      have e1 : (⟨u1, b1, w ++ (S.cod b0 ++ v0)⟩ : Layer S A B) = ⟨u1, b1, w ++ S.cod b0 ++ v0⟩ :=
        Layer.mk_congr rfl (Path.append_assoc _ _ _).symm
      rw [e1] at hi hev
      refine ⟨_, _, (Interchanged.cons _ hi).trans (Interchanged.swap [] L1 _ _ _ _ hsw).symm, ?_⟩
      have := (step_swap hS x y hsw (P0 ++ D0 ++ T0) (by
        rw [hl, ← hc.1]; simp [Layer.src, len_append])).1
      rw [this, hs0]; exact hev
    · -- the event is on the right of the first layer
      have hT : T0 = M ++ D ++ T := by
        rw [hM] at hst; simp only [List.append_assoc] at hst
        simpa using List.append_cancel_left (List.append_cancel_left hst)
      obtain ⟨l1, L1, hi, hev⟩ := ih _ hc.2 _ hl1 hg1 (P0 ++ fire b0 D0 ++ M) D T
        (by rw [hT]; simp) hD e he hins
      have hc1 := (hi.chain_iff _).1 hc.2
      obtain ⟨o1, o2⟩ := offset (P0 ++ fire b0 D0 ++ M) T l1 L1 (by rw [hT]; simp) hc1 hev
      obtain ⟨u1, b1, v1⟩ := l1
      have hpath : (u0 ++ S.cod b0) ++ v0 = u1 ++ (S.dom b1 ++ v1) := by
        have := hc1.1; simp only [Layer.src, Layer.tgt, Path.append_assoc] at this ⊢; exact this.symm
      obtain ⟨w, rfl, rfl⟩ := Path.append_eq_append (u0 ++ S.cod b0) u1 v0 (S.dom b1 ++ v1) hpath
        (by
          simp only [List.length_append, length_fire] at o1
          rw [← len_eq_size, ← len_eq_size, len_append]; simp only [len] at o1 hP0 ⊢; omega)
      have hsw : Swap (⟨u0, b0, w ++ S.dom b1 ++ v1⟩ : Layer S A B) ⟨u0 ++ S.cod b0 ++ w, b1, v1⟩
          ⟨u0 ++ S.dom b0 ++ w, b1, v1⟩ ⟨u0, b0, w ++ S.cod b1 ++ v1⟩ :=
        ⟨_, _, _, _, u0, b0, w, b1, v1, rfl, rfl, rfl, rfl⟩
      have e0 : (⟨u0, b0, w ++ (S.dom b1 ++ v1)⟩ : Layer S A B) = ⟨u0, b0, w ++ S.dom b1 ++ v1⟩ :=
        Layer.mk_congr rfl (Path.append_assoc _ _ _).symm
      rw [e0] at hs0 hc ⊢
      refine ⟨_, _, (Interchanged.cons _ hi).trans (Interchanged.swap [] L1 _ _ _ _ hsw), ?_⟩
      have := (step_swap hS x y hsw (P0 ++ D0 ++ T0) (by rw [hl, ← hc.1])).2.1
      rw [← this, hs0]; exact hev

theorem faithful_run (hS : Scope S) (x y : Rat) {A B : S.Ob} : ∀ (L L' : List (Layer S A B))
    (s : S.Stair A B), Chain s L → Chain s L' → ∀ st : List Item, st.length = len s → Good st →
      (run x y st L).1 = (run x y st L').1 → Interchanged L L' := by
  intro L
  induction L with
  | nil =>
    intro L' s _ _ st _ _ h
    cases L' with
    | nil => exact .refl _
    | cons l' L' => exact ((congrFun h (step x y st l').1).mpr (Or.inl rfl)).elim
  | cons l L0 ih =>
    intro L' s hc hc' st hl hg h
    obtain ⟨u, b, v⟩ := l
    obtain ⟨P, D, T, rfl, hP, hD, hT⟩ :=
      layer_split (⟨u, b, v⟩ : Layer S A B) st (hl.trans (congrArg len hc.1.symm))
    simp only at hP hD hT
    have hs := step_app x y (⟨u, b, v⟩ : Layer S A B) P D T hP hD
    have hD0 := dom_ne hS b D hD
    have he' : (run x y (P ++ D ++ T) L').1 (step x y (P ++ D ++ T) ⟨u, b, v⟩).1 :=
      (congrFun h _).mp (Or.inl rfl)
    obtain ⟨l', L1, hi, hev⟩ := front hS x y L' s hc' _ hl hg P D T rfl hD0 _ he'
      (by rw [hs]; rfl)
    have hc1 := (hi.chain_iff s).1 hc'
    obtain ⟨u', b', v'⟩ := l'
    obtain ⟨P1, D1, T1, h1, hP1, hD1, hT1⟩ := layer_split (⟨u', b', v'⟩ : Layer S A B)
      (P ++ D ++ T) (hl.trans (congrArg len hc1.1.symm))
    simp only at hP1 hD1 hT1
    rw [h1, step_app x y _ P1 D1 T1 hP1 hD1, ← h1, hs] at hev
    simp only [mkEv, Ev.mk.injEq] at hev
    obtain ⟨hbox, hlab, -, -, -, -⟩ := hev
    have hPP := pos_eq hg.nodup h1 hlab.symm hD0
    injection hbox with hX h2
    subst hX
    injection (eq_of_heq h2) with hY h3
    subst hY
    have hb : b = b' := (eq_of_heq h3).symm
    subst hb
    have hpath : u' ++ (S.dom b ++ v') = u ++ (S.dom b ++ v) := by
      have := hc1.1.trans hc.1.symm
      simp only [Layer.src, Path.append_assoc] at this; exact this
    have hsz : u'.size = u.size := by
      rw [← len_eq_size, ← len_eq_size, ← hP1, ← hP, hPP]
    obtain ⟨w, hw1, hw2⟩ := Path.append_eq_append u' u _ _ hpath (by omega)
    obtain ⟨_, hw⟩ := Path.eq_nil_of_size w (by
      have := congrArg Path.size hw1; simp at this; omega)
    cases eq_of_heq hw
    rw [Path.append_nil] at hw1
    subst hw1
    have hv : v = v' := (Path.append_left_cancel _ _ _ (hw2.trans (Path.nil_append _))).symm
    subst hv
    have h' := h.trans (congrArg Prod.fst (run_interchanged hS x y s hi hc' _ hl))
    simp only [run, hs] at h'
    have hg1 := good_step b hg hD0
    have hr := root_mem hD0
    have notE : ∀ (L2 : List (Layer S A B)), Chain (Layer.tgt (⟨u, b, v⟩ : Layer S A B)) L2 →
        ∀ e0, (run x y (P ++ fire b D ++ T) L2).1 e0 →
          e0 ≠ mkEv b (x + sumK true (kinds u) (lens P)) (y + sumK false (kinds u) (lens P)) D := by
      intro L2 hc2 e0 he0 h0
      exact gone hS x y (⟨u, b, v⟩ : Layer S A B) L2 hc2 P D T hg hP hD hT _ hr e0 he0
        (by rw [h0]; exact hr)
    have hE : (run x y (P ++ fire b D ++ T) L0).1 = (run x y (P ++ fire b D ++ T) L1).1 := by
      funext e0
      apply propext
      constructor
      · intro he0
        rcases (congrFun h' e0).mp (Or.inr he0) with h0 | h0
        · exact absurd h0 (notE L0 hc.2 e0 he0)
        · exact h0
      · intro he0
        rcases (congrFun h' e0).mpr (Or.inr he0) with h0 | h0
        · exact absurd h0 (notE L1 hc1.2 e0 he0)
        · exact h0
    have hl' : (P ++ fire b D ++ T).length = len (Layer.tgt (⟨u, b, v⟩ : Layer S A B)) := by
      simp [Layer.tgt, len_append, hP, hT]
    exact (Interchanged.cons _ (ih L1 _ hc.2 hc1.2 _ hl' hg1 hE)).trans hi.symm

/-- The items after some of the items of a good list are good. -/
theorem good_right {P T : List Item} (h : Good (P ++ T)) : Good T := by
  have hn := h.nodup
  simp only [labels, List.map_append, List.nodup_append] at hn
  refine ⟨hn.2.1, fun s hs r hr => h.anti s ?_ r ?_⟩ <;> simp_all [labels]

/-- The items before some of the items of a good list are good. -/
theorem good_left {P T : List Item} (h : Good (P ++ T)) : Good P := by
  have hn := h.nodup
  simp only [labels, List.map_append, List.nodup_append] at hn
  refine ⟨hn.1, fun s hs r hr => h.anti s ?_ r ?_⟩ <;> simp_all [labels]

/-- A run keeps good items good. -/
theorem good_run (hS : Scope S) (x y : Rat) {A B : S.Ob} : ∀ (L : List (Layer S A B))
    (s : S.Stair A B), Chain s L → ∀ P M T : List Item, M.length = len s →
      Good (P ++ M ++ T) → Good (P ++ (run x y M L).2 ++ T) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ _ hg; exact hg
  | cons l L ih =>
    intro s hc P M T hl hg
    obtain ⟨P', D, T', rfl, hP, hD, hT⟩ := layer_split l _ (hl.trans (congrArg len hc.1.symm))
    have hs := step_app x y l P' D T' hP hD
    simp only [run, hs]
    have hl' : (P' ++ fire l.box D ++ T').length = len l.tgt := by
      simp [Layer.tgt, len_append, hP, hT]
    refine ih l.tgt hc.2 P _ T hl' ?_
    have := good_step l.box (P := P ++ P') (T := T' ++ T) (by simpa using hg)
      (dom_ne hS l.box D hD)
    simpa using this

theorem goodC (hS : Scope S) (x y : Rat) {A B : S.Ob} (f : (cells S).Cell A B)
    (P M T : List Item) (hl : M.length = len ((cells S).src f)) (hg : Good (P ++ M ++ T)) :
    Good (P ++ (runC hS x y M f).2 ++ T) := by
  induction f using ind with
  | mk d =>
    change M.length = len d.src at hl
    rw [runC_mk hS x y M d hl]
    exact good_run hS x y d.layers d.src d.chain P M T hl hg

/-- Two cells with the same source and the same events on good items are
equal. -/
theorem faithful (hS : Scope S) (x y : Rat) {A B : S.Ob} (f g : (cells S).Cell A B)
    (hs : (cells S).src f = (cells S).src g) (st : List Item)
    (hl : st.length = len ((cells S).src f)) (hg : Good st)
    (h : (runC hS x y st f).1 = (runC hS x y st g).1) : f = g := by
  induction f using ind with
  | mk d =>
    induction g using ind with
    | mk d' =>
      change d.src = d'.src at hs
      change st.length = len d.src at hl
      rw [runC_mk hS x y st d hl, runC_mk hS x y st d' (hl.trans (congrArg len hs))] at h
      exact mk_eq hs (faithful_run hS x y d.layers d'.layers d.src d.chain (hs ▸ d'.chain) st hl hg h)

end Run

end DisCoLean.Double
