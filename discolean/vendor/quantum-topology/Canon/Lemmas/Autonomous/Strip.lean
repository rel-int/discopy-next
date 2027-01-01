/-
Strips of straight wires: their data, and continuity of the atomic families.
-/
import Canon.Lemmas.Autonomous.Slab

/-!
# Strips

The total pieces `blank`, `wire`, `node` are the atomic pieces when their conditions hold.  A
strip whose heights decrease on both sides has the expected edges, inputs and outputs.  The
atomic pieces and the strips depend continuously on their parameters.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

section Basic

variable {x₀ x₁ : ℝ}

/-- The total empty piece is the empty diagram when the left side lies to the left of the
right side. -/
theorem blank_eq (h : x₀ < x₁) : blank S x₀ x₁ = emptyD S x₀ x₁ h := dif_pos h

/-- The total wire piece is the single straight wire when the left side lies to the left of
the right side. -/
theorem wire_eq (h : x₀ < x₁) (w : S.Obj × ℤ) (a b : ℝ) :
    (wire x₀ x₁ w a b : Diagram S) = wireD x₀ x₁ w a b h := dif_pos h

/-- The total node piece is the node piece when its conditions hold. -/
theorem node_eq {v : ℝ × ℝ} {L R : List ((S.Obj × ℤ) × ℝ)} {bx : List ((ℝ × ℝ) × S.Mor)}
    (h : NodeOK S x₀ x₁ v L R bx) : node x₀ x₁ v L R bx = nodeD x₀ x₁ v L R bx h := dif_pos h

/-- The left side of one diagram drawn above another is that of the upper diagram. -/
theorem stack_left (D E : Diagram S) : (D.stack E).left = D.left := by
  unfold stack; split_ifs <;> rfl

/-- The right side of one diagram drawn above another is that of the upper diagram. -/
theorem stack_right (D E : Diagram S) : (D.stack E).right = D.right := by
  unfold stack; split_ifs <;> rfl

/-- A single wire has no box. -/
theorem wire_boxes (w : S.Obj × ℤ) (a b : ℝ) : (wire x₀ x₁ w a b : Diagram S).boxes = [] := by
  unfold wire; split_ifs <;> rfl

/-- There is a line with prescribed heights at two distinct abscissas. -/
theorem exists_line_through (h : x₀ < x₁) (c d : ℝ) :
    ∃ α β : ℝ, α * x₀ + β = c ∧ α * x₁ + β = d := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h.ne'
  refine ⟨(d - c) / (x₁ - x₀), c - (d - c) / (x₁ - x₀) * x₀, by ring, ?_⟩
  field_simp
  ring

/-- Below the first of finitely many decreasing heights and above the others there is room. -/
theorem exists_lt_and_forall_lt {n : ℕ} {a : ℕ → ℝ} (H : ∀ i j, i < j → j < n + 1 → a j < a i) :
    ∃ c, c < a 0 ∧ ∀ i, i < n → a (i + 1) < c := by
  cases n with
  | zero => exact ⟨a 0 - 1, by linarith, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n =>
    have h01 : a 1 < a 0 := H 0 1 Nat.zero_lt_one (Nat.succ_lt_succ (Nat.succ_pos n))
    refine ⟨(a 0 + a 1) / 2, by linarith, fun i hi => ?_⟩
    cases i with
    | zero => simp only [zero_add]; linarith
    | succ i =>
      have := H 1 (i + 1 + 1) (Nat.succ_lt_succ (Nat.succ_pos i)) (Nat.succ_lt_succ hi)
      linarith

end Basic

section Lists

/-- A list of labels at heights has one entry for each label. -/
theorem hts_length (X : List (S.Obj × ℤ)) (h : ℕ → ℝ) : (hts X h).length = X.length := by
  induction X generalizing h with
  | nil => rfl
  | cons w X ih => simp [hts, ih]

/-- The labels of a list of labels at heights. -/
theorem hts_map_snd (X : List (S.Obj × ℤ)) (h : ℕ → ℝ) : (hts X h).map Prod.snd = X := by
  induction X generalizing h with
  | nil => rfl
  | cons w X ih => simp [hts, ih]

/-- Labels at heights, for the concatenation of two lists of labels: the heights of the second
list are shifted by the length of the first. -/
theorem hts_append (X Y : List (S.Obj × ℤ)) (h : ℕ → ℝ) :
    hts (X ++ Y) h = hts X h ++ hts Y fun i => h (i + X.length) := by
  induction X generalizing h with
  | nil => rfl
  | cons w X ih =>
    simp only [List.cons_append, hts, ih, List.length_cons]
    rfl

/-- The same labels at two families of heights give the same list exactly when the heights
agree below the number of labels. -/
theorem hts_eq_hts_iff {X : List (S.Obj × ℤ)} {h h' : ℕ → ℝ} :
    hts X h = hts X h' ↔ ∀ i, i < X.length → h i = h' i := by
  induction X generalizing h h' with
  | nil => simp [hts]
  | cons w X ih =>
    simp only [hts, List.cons.injEq, Prod.mk.injEq, and_true, ih, List.length_cons]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
    · intro H
      exact ⟨H 0 (Nat.succ_pos _), fun i hi => H (i + 1) (Nat.succ_lt_succ hi)⟩

/-- The entries of a list of labels at heights: the `i`-th label at the `i`-th height. -/
theorem mem_hts {X : List (S.Obj × ℤ)} {h : ℕ → ℝ} {x : ℝ × S.Obj × ℤ} :
    x ∈ hts X h ↔ ∃ i, ∃ hi : i < X.length, x = (h i, X[i]) := by
  induction X generalizing h with
  | nil => simp [hts]
  | cons w X ih =>
    simp only [hts, List.mem_cons, ih, List.length_cons]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩

/-- Labels at decreasing heights form a list sorted from top to bottom. -/
theorem hts_pairwise {X : List (S.Obj × ℤ)} {h : ℕ → ℝ}
    (H : ∀ i j, i < j → j < X.length → h j < h i) :
    (hts X h).Pairwise fun x y => y.1 < x.1 := by
  induction X generalizing h with
  | nil => exact List.Pairwise.nil
  | cons w X ih =>
    refine List.Pairwise.cons (fun y hy => ?_) (ih fun i j hij hj => ?_)
    · obtain ⟨i, hi, rfl⟩ := mem_hts.1 hy
      exact H 0 (i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hi)
    · exact H (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)

/-- The labels of a list of inputs or outputs, at the heights of the list, give the list
back. -/
theorem hts_map_snd_getElem? (l : List (ℝ × S.Obj × ℤ)) :
    hts (l.map Prod.snd) (fun i => (l[i]?.map Prod.fst).getD 0) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, hts, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.getElem?_cons_succ, ih]

/-- Every list of inputs or outputs consists of its labels at some heights; the heights decrease
when the list is sorted. -/
theorem exists_eq_hts (l : List (ℝ × S.Obj × ℤ)) (hl : l.Pairwise fun x y => y.1 < x.1) :
    ∃ h : ℕ → ℝ, l = hts (l.map Prod.snd) h ∧ ∀ i j, i < j → j < l.length → h j < h i := by
  refine ⟨fun i => (l[i]?.map Prod.fst).getD 0, (hts_map_snd_getElem? l).symm,
    fun i j hij hj => ?_⟩
  have hi : i < l.length := hij.trans hj
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some]
  exact List.pairwise_iff_getElem.1 hl i j hi hj hij

/-- The legs of a node are the labels at heights, with the two components exchanged. -/
theorem legs_eq_map_hts (X : List (S.Obj × ℤ)) (h : ℕ → ℝ) :
    legs X h = (hts X h).map fun x => (x.2, x.1) := by
  induction X generalizing h with
  | nil => rfl
  | cons w X ih => simp [hts, legs, ih]

/-- The labels of a list of legs. -/
theorem legs_map_fst (X : List (S.Obj × ℤ)) (h : ℕ → ℝ) : (legs X h).map Prod.fst = X := by
  induction X generalizing h with
  | nil => rfl
  | cons w X ih => simp [legs, ih]

/-- The entries of a list of legs: the `i`-th label at the `i`-th height. -/
theorem mem_legs {X : List (S.Obj × ℤ)} {h : ℕ → ℝ} {x : (S.Obj × ℤ) × ℝ} :
    x ∈ legs X h ↔ ∃ i, ∃ hi : i < X.length, x = (X[i], h i) := by
  rw [legs_eq_map_hts, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_hts.1 hy
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(h i, X[i]), mem_hts.2 ⟨i, hi, rfl⟩, rfl⟩

/-- The edges of a list of straight wires: the `i`-th joins the `i`-th height on the left to
the `i`-th height on the right and carries the `i`-th label. -/
theorem mem_wires {x₀ x₁ : ℝ} {X : List (S.Obj × ℤ)} {a b : ℕ → ℝ} {e : Edge S.Obj} :
    e ∈ wires x₀ x₁ X a b ↔ ∃ i, ∃ hi : i < X.length, e = mkEdge X[i] (x₀, a i) (x₁, b i) := by
  induction X generalizing a b with
  | nil => simp [wires]
  | cons w X ih =>
    simp only [wires, List.mem_cons, ih, List.length_cons]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩

/-- The straight wires for the concatenation of two lists of labels: the heights of the second
list are shifted by the length of the first. -/
theorem wires_append (x₀ x₁ : ℝ) (X Y : List (S.Obj × ℤ)) (a b : ℕ → ℝ) :
    wires x₀ x₁ (X ++ Y) a b =
      wires x₀ x₁ X a b ++ wires x₀ x₁ Y (fun i => a (i + X.length)) fun i => b (i + X.length) := by
  induction X generalizing a b with
  | nil => rfl
  | cons w X ih =>
    simp only [List.cons_append, wires, ih, List.length_cons]
    rfl

end Lists

section Strip

variable {x₀ x₁ : ℝ} {X : List (S.Obj × ℤ)} {a b a' b' : ℕ → ℝ}

/-- The strip of the wires after the first satisfies the conditions of a strip. -/
theorem StripOK.tail {n : ℕ} (h : StripOK x₀ x₁ (n + 1) a b) :
    StripOK x₀ x₁ n (fun i => a (i + 1)) fun i => b (i + 1) :=
  ⟨h.1, fun i j hij hj => h.2.1 (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj),
    fun i j hij hj => h.2.2 (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)⟩

/-- The left side of a strip. -/
theorem strip_left (h : x₀ < x₁) : (strip x₀ x₁ X a b : Diagram S).left = x₀ := by
  cases X with
  | nil => rw [strip, blank_eq h]; rfl
  | cons w X => rw [strip, stack_left, wire_eq h]; rfl

/-- The right side of a strip. -/
theorem strip_right (h : x₀ < x₁) : (strip x₀ x₁ X a b : Diagram S).right = x₁ := by
  cases X with
  | nil => rw [strip, blank_eq h]; rfl
  | cons w X => rw [strip, stack_right, wire_eq h]; rfl

/-- A strip has no box. -/
theorem strip_boxes : (strip x₀ x₁ X a b : Diagram S).boxes = [] := by
  induction X generalizing a b with
  | nil => rw [strip]; unfold blank; split_ifs <;> rfl
  | cons w X ih =>
    rw [strip]
    unfold stack
    split_ifs
    · change (wire x₀ x₁ w (a 0) (b 0) : Diagram S).boxes ++ _ = []
      rw [wire_boxes, ih]; rfl
    · exact wire_boxes _ _ _

/-- A wire and the strip of the wires below it are separated by a line. -/
theorem exists_separated_wire_strip (w : S.Obj × ℤ) (h : StripOK x₀ x₁ (X.length + 1) a b)
    (he : (strip x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1) : Diagram S).edges =
      wires x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1)) :
    ∃ α β : ℝ, Separated (wire x₀ x₁ w (a 0) (b 0) : Diagram S)
      (strip x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1)) α β := by
  obtain ⟨c, hc, hc'⟩ := exists_lt_and_forall_lt h.2.1
  obtain ⟨d, hd, hd'⟩ := exists_lt_and_forall_lt h.2.2
  obtain ⟨α, β, h0, h1⟩ := exists_line_through h.1 c d
  refine ⟨α, β, fun e he p hp => ?_, fun b hb => ?_, fun e he' p hp => ?_, fun b hb => ?_⟩
  · rw [wire_eq h.1] at he
    change e ∈ [mkEdge w (x₀, a 0) (x₁, b 0)] at he
    rw [List.mem_singleton] at he
    subst he
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · simpa only [h0] using hc
    · simpa only [h1] using hd
  · rw [wire_boxes] at hb
    exact absurd hb List.not_mem_nil
  · rw [he] at he'
    obtain ⟨i, hi, rfl⟩ := mem_wires.1 he'
    rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
    · simpa only [h0] using hc' i hi
    · simpa only [h1] using hd' i hi
  · rw [strip_boxes] at hb
    exact absurd hb List.not_mem_nil

/-- The edges, the inputs and the outputs of a strip. -/
theorem strip_data (h : StripOK x₀ x₁ X.length a b) :
    (strip x₀ x₁ X a b : Diagram S).edges = wires x₀ x₁ X a b ∧
      (strip x₀ x₁ X a b : Diagram S).ins = hts X a ∧
      (strip x₀ x₁ X a b : Diagram S).outs = hts X b := by
  induction X generalizing a b with
  | nil =>
    rw [strip, blank_eq h.1]
    exact ⟨rfl, rfl, rfl⟩
  | cons w X ih =>
    obtain ⟨ihe, ihi, iho⟩ := ih h.tail
    have hsep := exists_separated_wire_strip w h ihe
    have hl : (wire x₀ x₁ w (a 0) (b 0) : Diagram S).left =
        (strip x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1) : Diagram S).left := by
      rw [wire_eq h.1, strip_left h.1]; rfl
    have hr : (wire x₀ x₁ w (a 0) (b 0) : Diagram S).right =
        (strip x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1) : Diagram S).right := by
      rw [wire_eq h.1, strip_right h.1]; rfl
    rw [strip, stack_eq _ _ hl hr hsep]
    refine ⟨?_, ?_, ?_⟩
    · change (wire x₀ x₁ w (a 0) (b 0) : Diagram S).edges ++ _ = _
      rw [ihe, wire_eq h.1]; rfl
    · change (wire x₀ x₁ w (a 0) (b 0) : Diagram S).ins ++ _ = _
      rw [ihi, wire_eq h.1]; rfl
    · change (wire x₀ x₁ w (a 0) (b 0) : Diagram S).outs ++ _ = _
      rw [iho, wire_eq h.1]; rfl

/-- The edges of a strip whose heights decrease on both sides are its straight wires. -/
theorem strip_edges (h : StripOK x₀ x₁ X.length a b) :
    (strip x₀ x₁ X a b : Diagram S).edges = wires x₀ x₁ X a b := (strip_data h).1

/-- The inputs of a strip whose heights decrease on both sides: its labels at the heights on
the left side. -/
theorem strip_ins (h : StripOK x₀ x₁ X.length a b) :
    (strip x₀ x₁ X a b : Diagram S).ins = hts X a := (strip_data h).2.1

/-- The outputs of a strip whose heights decrease on both sides: its labels at the heights on
the right side. -/
theorem strip_outs (h : StripOK x₀ x₁ X.length a b) :
    (strip x₀ x₁ X a b : Diagram S).outs = hts X b := (strip_data h).2.2

/-- A strip depends only on the heights of its wires. -/
theorem strip_congr (H : ∀ i, i < X.length → a i = a' i ∧ b i = b' i) :
    (strip x₀ x₁ X a b : Diagram S) = strip x₀ x₁ X a' b' := by
  induction X generalizing a b a' b' with
  | nil => rfl
  | cons w X ih =>
    rw [strip, strip, (H 0 (Nat.succ_pos _)).1, (H 0 (Nat.succ_pos _)).2,
      ih fun i hi => H (i + 1) (Nat.succ_lt_succ hi)]

/-- The end points of the edges of a strip. -/
theorem strip_endsAt (h : StripOK x₀ x₁ X.length a b) {e : Edge S.Obj}
    (he : e ∈ (strip x₀ x₁ X a b : Diagram S).edges) {p : ℝ × ℝ} (hp : e.EndsAt p) :
    ∃ i, i < X.length ∧ (p = (x₀, a i) ∨ p = (x₁, b i)) := by
  rw [strip_edges h] at he
  obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
  rcases (mkEdge_endsAt_iff _ _ _).1 hp with rfl | rfl
  · exact ⟨i, hi, Or.inl rfl⟩
  · exact ⟨i, hi, Or.inr rfl⟩

/-- A strip has no turning point. -/
theorem strip_not_isTurn (h : StripOK x₀ x₁ X.length a b) (p : ℝ × ℝ) :
    ¬ (strip x₀ x₁ X a b : Diagram S).IsTurn p := by
  rintro ⟨-, e, he, e', he', h1, h2, -⟩
  have hj := (strip x₀ x₁ X a b : Diagram S).joint_mem e he e' he' (h1.trans h2.symm)
  rw [strip_left h.1, strip_right h.1] at hj
  obtain ⟨i, -, hp | hp⟩ := strip_endsAt h he (Or.inr rfl : e.EndsAt e.tgt)
  · rw [hp] at hj
    exact lt_irrefl _ hj.1
  · rw [hp] at hj
    exact lt_irrefl _ hj.2

end Strip

section Family

variable {P : Type*} [TopologicalSpace P]

/-- A continuous family of lists of positions of edges stays continuous when a straight edge
between two continuously moving points is put in front. -/
theorem contFam_cons_mkEdge (w : S.Obj × ℤ) {u v : P → ℝ × ℝ} (hu : Continuous u)
    (hv : Continuous v) {l : P → List (((ℝ × ℝ) × ℝ × ℝ) × S.Obj)} (hl : ContFam l) :
    ContFam fun p => (((mkEdge w (u p) (v p)).src, (mkEdge w (u p) (v p)).tgt),
      (mkEdge w (u p) (v p)).obj) :: l p := by
  by_cases hw : Even w.2
  · simp only [mkEdge_src_of_even _ _ _ hw, mkEdge_tgt_of_even _ _ _ hw, mkEdge_obj]
    exact ContFam.cons (hu.prodMk hv) w.1 hl
  · simp only [mkEdge_src_of_not_even _ _ _ hw, mkEdge_tgt_of_not_even _ _ _ hw, mkEdge_obj]
    exact ContFam.cons (hv.prodMk hu) w.1 hl

/-- Labels at continuously moving heights form a continuous family of lists. -/
theorem contFam_hts (X : List (S.Obj × ℤ)) {a : P → ℕ → ℝ} (ha : ∀ i, Continuous fun p => a p i) :
    ContFam fun p => hts X (a p) := by
  induction X generalizing a with
  | nil => exact ContFam.nil
  | cons w X ih => exact ContFam.cons (ha 0) w (ih fun i => ha (i + 1))

/-- The inputs of a node piece whose legs move continuously form a continuous family. -/
theorem contFam_legs (X : List (S.Obj × ℤ)) {a : P → ℕ → ℝ}
    (ha : ∀ i, Continuous fun p => a p i) :
    ContFam fun p => (legs X (a p)).map fun l => (l.2, l.1) := by
  have : ∀ p, ((legs X (a p)).map fun l => (l.2, l.1)) = hts X (a p) := fun p => by
    rw [legs_eq_map_hts, List.map_map]
    exact (List.map_congr_left fun x _ => rfl).trans (List.map_id _)
  simp only [this]
  exact contFam_hts X ha

/-- The left legs of a node piece form a continuous family of edges. -/
theorem contFam_legs_left (X : List (S.Obj × ℤ)) {a : P → ℕ → ℝ}
    (ha : ∀ i, Continuous fun p => a p i) {x₀ : P → ℝ} (hx₀ : Continuous x₀) {v : P → ℝ × ℝ}
    (hv : Continuous v) :
    ContFam fun p => ((legs X (a p)).map fun l => mkEdge l.1 (x₀ p, l.2) (v p)).map
      fun e => ((e.src, e.tgt), e.obj) := by
  induction X generalizing a with
  | nil => exact ContFam.nil
  | cons w X ih =>
    exact contFam_cons_mkEdge w (hx₀.prodMk (ha 0)) hv (ih fun i => ha (i + 1))

/-- The right legs of a node piece form a continuous family of edges. -/
theorem contFam_legs_right (X : List (S.Obj × ℤ)) {b : P → ℕ → ℝ}
    (hb : ∀ i, Continuous fun p => b p i) {x₁ : P → ℝ} (hx₁ : Continuous x₁) {v : P → ℝ × ℝ}
    (hv : Continuous v) :
    ContFam fun p => ((legs X (b p)).map fun l => mkEdge l.1 (v p) (x₁ p, l.2)).map
      fun e => ((e.src, e.tgt), e.obj) := by
  induction X generalizing b with
  | nil => exact ContFam.nil
  | cons w X ih =>
    exact contFam_cons_mkEdge w hv (hx₁.prodMk (hb 0)) (ih fun i => hb (i + 1))

/-- The least of finitely many continuously moving heights of legs and of one more height is
continuous. -/
theorem continuous_foldr_min_legs (X : List (S.Obj × ℤ)) {a : P → ℕ → ℝ}
    (ha : ∀ i, Continuous fun p => a p i) {c : P → ℝ} (hc : Continuous c) :
    Continuous fun p => ((legs X (a p)).map Prod.snd).foldr min (c p) := by
  induction X generalizing a with
  | nil => exact hc
  | cons w X ih => exact (ha 0).min (ih fun i => ha (i + 1))

/-- The greatest of finitely many continuously moving heights of legs and of one more height is
continuous. -/
theorem continuous_foldr_max_legs (X : List (S.Obj × ℤ)) {a : P → ℕ → ℝ}
    (ha : ∀ i, Continuous fun p => a p i) {c : P → ℝ} (hc : Continuous c) :
    Continuous fun p => ((legs X (a p)).map Prod.snd).foldr max (c p) := by
  induction X generalizing a with
  | nil => exact hc
  | cons w X ih => exact (ha 0).max (ih fun i => ha (i + 1))

/-- The empty diagram depends continuously on its sides. -/
theorem isContFamily_blank {x₀ x₁ : P → ℝ} (hx₀ : Continuous x₀) (hx₁ : Continuous x₁)
    (h : ∀ p, x₀ p < x₁ p) : IsContFamily fun p => blank S (x₀ p) (x₁ p) := by
  simp only [blank_eq (h _)]
  exact ⟨hx₀, hx₁, continuous_const, continuous_const, ContFam.nil, ContFam.nil, ContFam.nil,
    ContFam.nil⟩

/-- A single straight wire depends continuously on its sides and on its two heights. -/
theorem isContFamily_wire (w : S.Obj × ℤ) {x₀ x₁ a b : P → ℝ} (hx₀ : Continuous x₀)
    (hx₁ : Continuous x₁) (ha : Continuous a) (hb : Continuous b) (h : ∀ p, x₀ p < x₁ p) :
    IsContFamily fun p => (wire (x₀ p) (x₁ p) w (a p) (b p) : Diagram S) := by
  simp only [wire_eq (h _)]
  exact ⟨hx₀, hx₁, (ha.min hb).sub continuous_const, (ha.max hb).add continuous_const,
    contFam_cons_mkEdge w (hx₀.prodMk ha) (hx₁.prodMk hb) ContFam.nil, ContFam.nil,
    ContFam.singleton ha w, ContFam.singleton hb w⟩

/-- A node piece depends continuously on its sides, on the position of the node and on the
heights of its legs. -/
theorem isContFamily_node (k : Kind S) {x₀ x₁ ξ η : P → ℝ} {a b : P → ℕ → ℝ}
    (hx₀ : Continuous x₀) (hx₁ : Continuous x₁) (hξ : Continuous ξ) (hη : Continuous η)
    (ha : ∀ i, Continuous fun p => a p i) (hb : ∀ i, Continuous fun p => b p i)
    (h : ∀ p, NodeOK S (x₀ p) (x₁ p) (ξ p, η p) (legs k.dom (a p)) (legs k.cod (b p))
      (k.boxes (ξ p, η p))) :
    IsContFamily fun p => node (x₀ p) (x₁ p) (ξ p, η p) (legs k.dom (a p)) (legs k.cod (b p))
      (k.boxes (ξ p, η p)) := by
  simp only [node_eq (h _)]
  refine ⟨hx₀, hx₁, ?_, ?_, ?_, ?_, contFam_legs k.dom ha, contFam_legs k.cod hb⟩
  · change Continuous fun p => ((legs k.dom (a p)).map Prod.snd ++
      (legs k.cod (b p)).map Prod.snd).foldr min (η p) - 1
    simp only [List.foldr_append]
    exact (continuous_foldr_min_legs k.dom ha (continuous_foldr_min_legs k.cod hb hη)).sub
      continuous_const
  · change Continuous fun p => ((legs k.dom (a p)).map Prod.snd ++
      (legs k.cod (b p)).map Prod.snd).foldr max (η p) + 1
    simp only [List.foldr_append]
    exact (continuous_foldr_max_legs k.dom ha (continuous_foldr_max_legs k.cod hb hη)).add
      continuous_const
  · change ContFam fun p => (((legs k.dom (a p)).map fun l => mkEdge l.1 (x₀ p, l.2) (ξ p, η p)) ++
      (legs k.cod (b p)).map fun l => mkEdge l.1 (ξ p, η p) (x₁ p, l.2)).map
        fun e => ((e.src, e.tgt), e.obj)
    simp only [List.map_append]
    exact (contFam_legs_left k.dom ha hx₀ (hξ.prodMk hη)).append
      (contFam_legs_right k.cod hb hx₁ (hξ.prodMk hη))
  · change ContFam fun p => k.boxes (ξ p, η p)
    rcases k with (f | x | x) | w
    · exact ContFam.singleton (hξ.prodMk hη) f
    · exact ContFam.nil
    · exact ContFam.nil
    · exact ContFam.nil

/-- A strip depends continuously on its sides and on the heights of its wires. -/
theorem isContFamily_strip (X : List (S.Obj × ℤ)) {x₀ x₁ : P → ℝ} {a b : P → ℕ → ℝ}
    (hx₀ : Continuous x₀) (hx₁ : Continuous x₁) (ha : ∀ i, Continuous fun p => a p i)
    (hb : ∀ i, Continuous fun p => b p i) (h : ∀ p, StripOK (x₀ p) (x₁ p) X.length (a p) (b p)) :
    IsContFamily fun p => (strip (x₀ p) (x₁ p) X (a p) (b p) : Diagram S) := by
  induction X generalizing a b with
  | nil => exact isContFamily_blank hx₀ hx₁ fun p => (h p).1
  | cons w X ih =>
    refine IsContFamily.stack (isContFamily_wire w hx₀ hx₁ (ha 0) (hb 0) fun p => (h p).1)
      (ih (fun i => ha (i + 1)) (fun i => hb (i + 1)) fun p => (h p).tail) (fun p => ?_)
      (fun p => ?_) fun p => exists_separated_wire_strip w (h p) (strip_edges (h p).tail)
    · rw [wire_eq (h p).1, strip_left (h p).1]; rfl
    · rw [wire_eq (h p).1, strip_right (h p).1]; rfl

end Family

end Diagram

end Autonomous
