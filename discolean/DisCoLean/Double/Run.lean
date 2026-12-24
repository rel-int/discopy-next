import DisCoLean.Double.Monoidal

/-!
# Running a diagram of the free staircase category

A diagram of `F_sig S` runs on a list of items, one for each step of its
source: a label and a length. Each layer fires its box on the items of its
domain: it records an event, the box with the labels it consumed, the point
where it fired and the width and height of its domain, and puts items for its
codomain in their place. The arrows of the codomain share the width of the
domain evenly, and its proarrows the height. An output is labelled `i :: w`,
where `w` is the first label consumed and `i` its place in the codomain.

`runC` runs a cell: interchange keeps the events and the output
(`run_interchanged`) when every box has an arrow and a proarrow on each side
(`Scope`). `faithful`: two cells with the same source and the same events on a
list of distinct labels none of which ends another one are equal.
-/

namespace DisCoLean.Double

universe u

namespace Run

open Free

variable {S : Signature.{u}}

/-- The kinds of the steps of a staircase: `true` for an arrow, `false` for a
proarrow. -/
def kinds {A : S.Ob} : {B : S.Ob} → S.Stair A B → List Bool
  | _, .nil _ => []
  | _, .cons p (.inl _) => kinds p ++ [true]
  | _, .cons p (.inr _) => kinds p ++ [false]

@[simp] theorem kinds_nil (A : S.Ob) : kinds (.nil A : S.Stair A A) = [] := rfl

@[simp] theorem kinds_append {A B C : S.Ob} (p : S.Stair A B) (q : S.Stair B C) :
    kinds (p ++ q) = kinds p ++ kinds q := by
  induction q with
  | nil => simp
  | cons q e ih => cases e <;> simp [kinds, ih]

/-- The sum of the lengths of the steps of kind `k`. -/
def sumK (k : Bool) : List Bool → List Rat → Rat
  | b :: bs, l :: ls => (if b = k then l else 0) + sumK k bs ls
  | _, _ => 0

theorem sumK_append (k : Bool) (a b : List Bool) (la lb : List Rat) (h : a.length = la.length) :
    sumK k (a ++ b) (la ++ lb) = sumK k a la + sumK k b lb := by
  induction a generalizing la with
  | nil => cases la <;> simp_all [sumK]; grind
  | cons x a ih =>
    cases la with
    | nil => simp at h
    | cons l la => simp only [List.cons_append, sumK, ih la (by simpa using h)]; grind

theorem sumK_nonneg (k : Bool) (a : List Bool) (la : List Rat) (h : ∀ l ∈ la, 0 ≤ l) :
    0 ≤ sumK k a la := by
  induction a generalizing la with
  | nil => simp [sumK]
  | cons x a ih =>
    cases la with
    | nil => simp [sumK]
    | cons l la =>
      have := ih la (fun l' hl => h l' (by simp [hl]))
      have := h l (by simp)
      simp only [sumK]; split <;> grind

theorem sumK_pos (k : Bool) (a : List Bool) (la : List Rat) (h : ∀ l ∈ la, 0 < l)
    (hl : a.length = la.length) (hk : k ∈ a) : 0 < sumK k a la := by
  induction a generalizing la with
  | nil => simp at hk
  | cons x a ih =>
    cases la with
    | nil => simp at hl
    | cons l la =>
      have h0 := sumK_nonneg k a la (fun l' hl' => Rat.le_of_lt (h l' (by simp [hl'])))
      have h1 := h l (by simp)
      simp only [sumK]
      by_cases e : x = k
      · simp only [e]; grind
      · have : k ∈ a := by simp at hk; rcases hk with hk | hk; exact absurd hk.symm e; exact hk
        have := ih la (fun l' hl' => h l' (by simp [hl'])) (by simpa using hl) this
        simp only [e]; grind

/-- An item: a label and a length. -/
abbrev Item := List Nat × Rat

/-- The lengths of a list of items. -/
abbrev lens (st : List Item) : List Rat := st.map Prod.snd

/-- The labels of a list of items. -/
abbrev labels (st : List Item) : List (List Nat) := st.map Prod.fst

/-- The items of a codomain: arrows share the width `W` among `nV`, proarrows
the height `H` among `nH`. -/
def outs (W H : Rat) (nV nH : Nat) (lab : List Nat) : Nat → List Bool → List Item
  | _, [] => []
  | i, k :: ks => (i :: lab, if k then W / nV else H / nH) :: outs W H nV nH lab (i + 1) ks

@[simp] theorem length_outs (W H : Rat) (nV nH : Nat) (lab : List Nat) (i : Nat) (ks : List Bool) :
    (outs W H nV nH lab i ks).length = ks.length := by
  induction ks generalizing i <;> simp [outs, *]

theorem sumK_outs (k : Bool) (W H : Rat) (nV nH : Nat) (lab : List Nat) (i : Nat) (ks : List Bool) :
    sumK k ks (lens (outs W H nV nH lab i ks)) = ks.count k * (if k then W / nV else H / nH) := by
  induction ks generalizing i with
  | nil => simp [sumK]
  | cons b ks ih =>
    simp only [outs, List.map_cons, sumK, ih, List.count_cons]
    cases b <;> cases k <;> simp <;> grind

/-- An event: a box, the labels it consumed, the point where it fired, and the
width and height of its domain. -/
structure Ev (S : Signature.{u}) where
  box : (A : S.Ob) × (B : S.Ob) × S.Box A B
  ins : List (List Nat)
  x : Rat
  y : Rat
  w : Rat
  h : Rat

/-- The event of a box firing at `(px, py)` on the items `D`. -/
def mkEv {X Y : S.Ob} (b : S.Box X Y) (px py : Rat) (D : List Item) : Ev S :=
  ⟨⟨X, Y, b⟩, labels D, px, py, sumK true (kinds (S.dom b)) (lens D),
    sumK false (kinds (S.dom b)) (lens D)⟩

/-- The items a box puts in place of the items `D` of its domain. -/
def fire {X Y : S.Ob} (b : S.Box X Y) (D : List Item) : List Item :=
  outs (sumK true (kinds (S.dom b)) (lens D)) (sumK false (kinds (S.dom b)) (lens D))
    ((kinds (S.cod b)).count true) ((kinds (S.cod b)).count false) (D.headD ([], 0)).1 0
    (kinds (S.cod b))

@[simp] theorem length_fire {X Y : S.Ob} (b : S.Box X Y) (D : List Item) :
    (fire b D).length = (kinds (S.cod b)).length := by simp [fire]

variable (S) in
/-- Every box has an arrow and a proarrow in its domain and in its codomain. -/
def Scope : Prop :=
  ∀ (X Y : S.Ob) (b : S.Box X Y), true ∈ kinds (S.dom b) ∧ false ∈ kinds (S.dom b) ∧
    true ∈ kinds (S.cod b) ∧ false ∈ kinds (S.cod b)

theorem sumK_fire (hS : Scope S) (k : Bool) {X Y : S.Ob} (b : S.Box X Y) (D : List Item) :
    sumK k (kinds (S.cod b)) (lens (fire b D)) = sumK k (kinds (S.dom b)) (lens D) := by
  have h1 : 0 < (kinds (S.cod b)).count true := List.count_pos_iff.2 (hS _ _ b).2.2.1
  have h2 : 0 < (kinds (S.cod b)).count false := List.count_pos_iff.2 (hS _ _ b).2.2.2
  rw [fire, sumK_outs]
  have e1 : ((kinds (S.cod b)).count true : Rat) ≠ 0 := by
    have : (0 : Rat) < (kinds (S.cod b)).count true := Rat.natCast_pos.2 h1
    grind
  have e2 : ((kinds (S.cod b)).count false : Rat) ≠ 0 := by
    have : (0 : Rat) < (kinds (S.cod b)).count false := Rat.natCast_pos.2 h2
    grind
  cases k <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- One layer fires its box on the items at its offset. -/
def step (x y : Rat) (st : List Item) {A B : S.Ob} (l : Layer S A B) : Ev S × List Item :=
  let n := (kinds l.left).length
  let m := (kinds (S.dom l.box)).length
  (mkEv l.box (x + sumK true (kinds l.left) (lens (st.take n)))
      (y + sumK false (kinds l.left) (lens (st.take n))) ((st.drop n).take m),
    st.take n ++ fire l.box ((st.drop n).take m) ++ st.drop (n + m))

theorem step_app (x y : Rat) {A B : S.Ob} (l : Layer S A B) (P D T : List Item)
    (hP : P.length = (kinds l.left).length) (hD : D.length = (kinds (S.dom l.box)).length) :
    step x y (P ++ D ++ T) l = (mkEv l.box (x + sumK true (kinds l.left) (lens P))
      (y + sumK false (kinds l.left) (lens P)) D, P ++ fire l.box D ++ T) := by
  simp [step, ← hP, ← hD, List.drop_append]

/-- The events and the output of a list of layers. -/
def run (x y : Rat) {A B : S.Ob} : List Item → List (Layer S A B) → (Ev S → Prop) × List Item
  | st, [] => (fun _ => False, st)
  | st, l :: L => ((fun e => e = (step x y st l).1 ∨ (run x y (step x y st l).2 L).1 e),
      (run x y (step x y st l).2 L).2)

theorem run_append (x y : Rat) {A B : S.Ob} (st : List Item) (L1 L2 : List (Layer S A B)) :
    run x y st (L1 ++ L2) = ((fun e => (run x y st L1).1 e ∨ (run x y (run x y st L1).2 L2).1 e),
      (run x y (run x y st L1).2 L2).2) := by
  induction L1 generalizing st with
  | nil => simp [run]
  | cons l L1 ih => simp only [List.cons_append, run, ih, or_assoc]

/-- The number of steps of a staircase. -/
abbrev len {A B : S.Ob} (p : S.Stair A B) : Nat := (kinds p).length

@[simp] theorem len_nil (A : S.Ob) : len (.nil A : S.Stair A A) = 0 := rfl

theorem len_append {A B C : S.Ob} (p : S.Stair A B) (q : S.Stair B C) :
    len (p ++ q) = len p + len q := by simp [len]

theorem split3 (st : List Item) (n m : Nat) (h : n + m ≤ st.length) :
    ∃ P D T : List Item, st = P ++ D ++ T ∧ P.length = n ∧ D.length = m ∧
      T.length = st.length - n - m :=
  ⟨st.take n, (st.drop n).take m, st.drop (n + m), by simp [← List.drop_drop],
    by simp; omega, by simp; omega, by simp; omega⟩

theorem layer_split {A B : S.Ob} (l : Layer S A B) (st : List Item)
    (h : st.length = len l.src) : ∃ P D T : List Item, st = P ++ D ++ T ∧
      P.length = len l.left ∧ D.length = len (S.dom l.box) ∧ T.length = len l.right := by
  have e : len l.src = len l.left + len (S.dom l.box) + len l.right := by
    simp only [Layer.src, len_append]
  obtain ⟨P, D, T, rfl, h1, h2, h3⟩ := split3 st (len l.left) (len (S.dom l.box)) (by omega)
  exact ⟨P, D, T, rfl, h1, h2, by omega⟩

theorem step_length {A B : S.Ob} (x y : Rat) (l : Layer S A B) (st : List Item)
    (h : st.length = len l.src) : (step x y st l).2.length = len l.tgt := by
  obtain ⟨P, D, T, rfl, h1, h2, h3⟩ := layer_split l st h
  rw [step_app x y l P D T h1 h2]
  simp [Layer.tgt, len_append, h1, h3]

theorem run_length {A B : S.Ob} (x y : Rat) (s : S.Stair A B) (L : List (Layer S A B))
    (hc : Chain s L) (st : List Item) (h : st.length = len s) :
    (run x y st L).2.length = len (endOf s L) := by
  induction L generalizing s st with
  | nil => exact h
  | cons l L ih =>
    exact ih _ hc.2 _ (step_length x y l st (h.trans (congrArg len hc.1.symm)))

theorem sumK_kinds (k : Bool) {A B C : S.Ob} (p : S.Stair A B) (q : S.Stair B C)
    (P Q : List Item) (h : P.length = len p) :
    sumK k (kinds (p ++ q)) (lens (P ++ Q)) = sumK k (kinds p) (lens P) + sumK k (kinds q) (lens Q) := by
  simp only [kinds_append, lens, List.map_append]
  exact sumK_append _ _ _ _ _ (by simp [h])

/-- Two boxes side by side fire in either order with the same events and the
same output. -/
theorem step_swap (hS : Scope S) (x y : Rat) {A B : S.Ob} {l1 l2 l2' l1' : Layer S A B}
    (hs : Swap l1 l2 l2' l1') (st : List Item) (h : st.length = len l1.src) :
    (step x y st l1).1 = (step x y (step x y st l2').2 l1').1 ∧
      (step x y (step x y st l1).2 l2).1 = (step x y st l2').1 ∧
      (step x y (step x y st l1).2 l2).2 = (step x y (step x y st l2').2 l1').2 := by
  obtain ⟨X, Y, X', Y', u, b, w, b', v, rfl, rfl, rfl, rfl⟩ := hs
  have e : len (Layer.src (⟨u, b, w ++ S.dom b' ++ v⟩ : Layer S A B)) =
      len u + len (S.dom b) + len w + len (S.dom b') + len v := by
    simp only [Layer.src, len_append]; omega
  obtain ⟨P, D, T0, rfl, hP, hD, hT0⟩ := split3 st (len u) (len (S.dom b)) (by omega)
  obtain ⟨M, D', T, rfl, hM, hD', hT⟩ := split3 T0 (len w) (len (S.dom b')) (by omega)
  have s1 := step_app x y (⟨u, b, w ++ S.dom b' ++ v⟩ : Layer S A B) P D (M ++ D' ++ T) hP hD
  have s2 := step_app x y (⟨u ++ S.dom b ++ w, b', v⟩ : Layer S A B) (P ++ D ++ M) D' T
    (by simp [hP, hD, hM]) hD'
  have s3 := step_app x y (⟨u ++ S.cod b ++ w, b', v⟩ : Layer S A B) (P ++ fire b D ++ M) D' T
    (by simp [hP, hM]) hD'
  have s4 := step_app x y (⟨u, b, w ++ S.cod b' ++ v⟩ : Layer S A B) P D (M ++ fire b' D' ++ T) hP hD
  simp only [List.append_assoc] at s1 s2 s3 s4 ⊢
  rw [s1, s2]
  simp only
  rw [s3, s4]
  refine ⟨rfl, ?_, rfl⟩
  have hk : ∀ k, sumK k (kinds (u ++ S.cod b ++ w)) (lens (P ++ (fire b D ++ M)))
      = sumK k (kinds (u ++ S.dom b ++ w)) (lens (P ++ (D ++ M))) := by
    intro k
    rw [Path.append_assoc, Path.append_assoc, sumK_kinds _ _ _ _ _ hP, sumK_kinds _ _ _ _ _ hP,
      sumK_kinds _ _ _ _ _ (by simp), sumK_kinds _ _ _ _ _ hD, sumK_fire hS]
  simp only [hk]

/-- Interchange keeps the events and the output. -/
theorem run_interchanged (hS : Scope S) (x y : Rat) {A B : S.Ob} (s : S.Stair A B)
    {L L' : List (Layer S A B)} (h : Interchanged L L') (hc : Chain s L) (st : List Item)
    (hl : st.length = len s) : run x y st L = run x y st L' := by
  induction h with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    rw [run_append, run_append]
    have hc' := ((chain_append _ _ _).1 hc).2
    have hl1 : (run x y st L1).2.length = len l1.src := by
      rw [run_length x y s L1 ((chain_append _ _ _).1 hc).1 st hl, hc'.1]
    obtain ⟨e1, e2, e3⟩ := step_swap hS x y hs _ hl1
    simp only [run, e1, e2, e3]
    refine Prod.ext (funext fun e => propext ?_) rfl
    simp only; constructor <;> intro h <;> rcases h with h | h | h | h <;> simp_all
  | refl => rfl
  | symm h ih => exact (ih ((h.chain_iff s).2 hc)).symm
  | trans h1 _ ih1 ih2 => exact (ih1 hc).trans (ih2 ((h1.chain_iff s).1 hc))

/-- Running a cell on items for its source. -/
def runC (hS : Scope S) (x y : Rat) (st : List Item) {A B : S.Ob} :
    (cells S).Cell A B → (Ev S → Prop) × List Item :=
  Quot.lift (fun d => if st.length = len d.src then run x y st d.layers else (fun _ => False, []))
    (fun d d' r => by
      show (if st.length = len d.src then _ else _) = (if st.length = len d'.src then _ else _)
      rw [← r.1]
      by_cases h : st.length = len d.src
      · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), ite_eq_left_iff.2 (fun h' => absurd h h')]; exact run_interchanged hS x y d.src r.2 d.chain st h
      · rw [if_neg h, if_neg h])

variable (hS : Scope S)

theorem runC_mk (x y : Rat) (st : List Item) {A B : S.Ob} (d : Diagram S A B)
    (h : st.length = len d.src) : runC hS x y st (mk d) = run x y st d.layers := by
  show (if st.length = len d.src then _ else _) = _
  rw [if_pos h]

theorem runC_length (x y : Rat) (st : List Item) {A B : S.Ob} (f : (cells S).Cell A B)
    (h : st.length = len ((cells S).src f)) :
    (runC hS x y st f).2.length = len ((cells S).tgt f) := by
  induction f using ind with
  | mk d => rw [runC_mk hS x y st d h]; exact run_length x y d.src d.layers d.chain st h

theorem runC_vc (x y : Rat) (st : List Item) {A B : S.Ob} (f g : (cells S).Cell A B)
    (h : (cells S).tgt f = (cells S).src g) (hl : st.length = len ((cells S).src f)) :
    runC hS x y st ((free S).S.vc f g) = ((fun e => (runC hS x y st f).1 e ∨
      (runC hS x y (runC hS x y st f).2 g).1 e), (runC hS x y (runC hS x y st f).2 g).2) := by
  have hl' := runC_length hS x y st f hl
  rw [Staircase.vc_eq _ f g h]
  show runC hS x y st ((twoCat S).ofTwo.vcomp f g h) = _
  rw [free_vcomp]
  revert h hl hl'
  induction f using ind with
  | mk d =>
    induction g using ind with
    | mk d' =>
      intro h hl hl'
      have e2 := runC_mk hS x y (run x y st d.layers).2 d'
        ((run_length x y d.src d.layers d.chain st hl).trans (congrArg len h))
      rw [vcomp_mk, runC_mk hS x y st (d.concat d' h) hl, runC_mk hS x y st _ hl, e2]
      exact run_append x y st d.layers d'.layers

theorem run_whisker (x y : Rat) {A A' B B' : S.Ob} (u : S.Stair A A') (v : S.Stair B B')
    (s : S.Stair A' B) (L : List (Layer S A' B)) (hc : Chain s L) (P M T : List Item)
    (hP : P.length = len u) (hM : M.length = len s) :
    run x y (P ++ M ++ T) ((L.map (Layer.wr · v)).map (Layer.wl u)) =
      ((run (x + sumK true (kinds u) (lens P)) (y + sumK false (kinds u) (lens P)) M L).1,
        P ++ (run (x + sumK true (kinds u) (lens P)) (y + sumK false (kinds u) (lens P)) M L).2 ++ T) := by
  induction L generalizing s M with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨P', D, T', rfl, h1, h2, h3⟩ := layer_split l M (hM.trans (congrArg len hc.1.symm))
    have e1 := step_app x y (Layer.wl u (Layer.wr l v)) (P ++ P') D (T' ++ T)
      (by simp [Layer.wl, Layer.wr, h1, hP]) h2
    have e2 := step_app (x + sumK true (kinds u) (lens P)) (y + sumK false (kinds u) (lens P)) l P' D T' h1 h2
    simp only [List.append_assoc] at e1 e2 ⊢
    simp only [List.map_cons, run, e1, e2]
    have ih' := ih _ hc.2 (P' ++ (fire l.box D ++ T')) (by
      rw [show P' ++ (fire l.box D ++ T') = (step (x + sumK true (kinds u) (lens P))
        (y + sumK false (kinds u) (lens P)) (P' ++ (D ++ T')) l).2 by rw [e2]]
      exact step_length _ _ l _ (by simp [Layer.src, h1, h2, h3, len_append]))
    rw [show P ++ (P' ++ (fire (Layer.wl u (Layer.wr l v)).box D ++ (T' ++ T))) =
      P ++ (P' ++ (fire l.box D ++ T')) ++ T by simp [Layer.wl, Layer.wr], ih']
    have hk : ∀ k, sumK k (kinds (Layer.wl u (Layer.wr l v)).left) (lens (P ++ P')) =
        sumK k (kinds u) (lens P) + sumK k (kinds l.left) (lens P') := fun k =>
      sumK_kinds k u l.left P P' hP
    simp only [hk, ← Rat.add_assoc, List.append_assoc]
    rfl

theorem runC_W (x y : Rat) {A A' B B' : S.Ob} (u : S.Stair A A') (f : (cells S).Cell A' B)
    (v : S.Stair B B') (P M T : List Item) (hP : P.length = len u)
    (hM : M.length = len ((cells S).src f)) (hT : T.length = len v) :
    runC hS x y (P ++ M ++ T) ((free S).S.W u f v) =
      ((runC hS (x + sumK true (kinds u) (lens P)) (y + sumK false (kinds u) (lens P)) M f).1,
        P ++ (runC hS (x + sumK true (kinds u) (lens P)) (y + sumK false (kinds u) (lens P)) M f).2
          ++ T) := by
  show runC hS x y _ ((twoCat S).ofTwo.W u f v) = _
  rw [free_W]
  induction f using ind with
  | mk d =>
    rw [wr_mk, wl_mk, runC_mk hS _ _ _ _ (by simp [Diagram.wl, Diagram.wr, len_append, hP, hT]; exact hM),
      runC_mk hS _ _ _ _ hM]
    exact run_whisker x y u v d.src d.layers d.chain P M T hP hM

theorem runC_id (x y : Rat) (st : List Item) {A B : S.Ob} (s : S.Stair A B)
    (h : st.length = len s) : runC hS x y st ((free S).S.id s) = (fun _ => False, st) :=
  runC_mk hS x y st (Diagram.id s) h

theorem runC_gen (x y : Rat) (st : List Item) {A B : S.Ob} (b : S.Box A B)
    (h : st.length = len (S.dom b)) :
    runC hS x y st (gen b) = ((fun e => e = mkEv b x y st), fire b st) := by
  rw [gen, runC_mk hS x y st _ h]
  have := step_app x y (⟨.nil A, b, .nil B⟩ : Layer S A B) [] st [] (by simp) h
  simp only [List.nil_append, List.append_nil] at this
  simp only [genD, run, this]
  refine Prod.ext (funext fun e => propext ?_) rfl
  simp [sumK, Rat.add_zero]

/-! ## Geometry -/

/-- All lengths are positive. -/
def Pos (st : List Item) : Prop := ∀ i ∈ st, 0 < i.2

theorem pos_app {P D T : List Item} : Pos (P ++ D ++ T) ↔ Pos P ∧ Pos D ∧ Pos T := by
  simp only [Pos, List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl (Or.inl hi)), fun i hi => h i (Or.inl (Or.inr hi)),
    fun i hi => h i (Or.inr hi)⟩, fun ⟨h1, h2, h3⟩ i hi => by
      rcases hi with (hi | hi) | hi
      · exact h1 i hi
      · exact h2 i hi
      · exact h3 i hi⟩

theorem lens_pos {D : List Item} (h : Pos D) : ∀ l ∈ lens D, 0 < l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  exact h i hi

theorem div_pos' {a : Rat} {n : Nat} (ha : 0 < a) (hn : 0 < n) : 0 < a / n := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.2 (Rat.natCast_pos.2 hn))

theorem pos_outs (W H : Rat) (nV nH : Nat) (lab : List Nat) (i : Nat) (ks : List Bool)
    (hW : 0 < W / nV) (hH : 0 < H / nH) : Pos (outs W H nV nH lab i ks) := by
  induction ks generalizing i with
  | nil => intro _ h; simp [outs] at h
  | cons k ks ih =>
    intro j hj
    simp only [outs, List.mem_cons] at hj
    rcases hj with rfl | hj
    · cases k <;> simpa
    · exact ih _ j hj

theorem sumK_dom_pos (hS : Scope S) (k : Bool) (hk : k = true ∨ k = false) {X Y : S.Ob}
    (b : S.Box X Y) (D : List Item) (hD : Pos D) (hl : D.length = len (S.dom b)) :
    0 < sumK k (kinds (S.dom b)) (lens D) := by
  refine sumK_pos k _ _ (lens_pos hD) (by simp [hl]) ?_
  rcases hk with rfl | rfl
  · exact (hS _ _ b).1
  · exact (hS _ _ b).2.1

theorem pos_fire (hS : Scope S) {X Y : S.Ob} (b : S.Box X Y) (D : List Item) (hD : Pos D)
    (hl : D.length = len (S.dom b)) : Pos (fire b D) :=
  pos_outs _ _ _ _ _ _ _
    (div_pos' (sumK_dom_pos hS true (.inl rfl) b D hD hl) (List.count_pos_iff.2 (hS _ _ b).2.2.1))
    (div_pos' (sumK_dom_pos hS false (.inr rfl) b D hD hl) (List.count_pos_iff.2 (hS _ _ b).2.2.2))

theorem pos_nonneg {st : List Item} (h : Pos st) : ∀ l ∈ lens st, 0 ≤ l :=
  fun l hl => Rat.le_of_lt (lens_pos h l hl)

/-- Positive lengths stay positive, every event has a positive width and
height and lies in the bounding box of the input, and the total width and
height are kept. -/
theorem run_geo (hS : Scope S) (x y : Rat) {A B : S.Ob} : ∀ (L : List (Layer S A B))
    (s : S.Stair A B), Chain s L → ∀ st : List Item, st.length = len s → Pos st →
      Pos (run x y st L).2 ∧
      (∀ k, sumK k (kinds (endOf s L)) (lens (run x y st L).2) = sumK k (kinds s) (lens st)) ∧
      ∀ e, (run x y st L).1 e → 0 < e.w ∧ 0 < e.h ∧ x ≤ e.x ∧ y ≤ e.y ∧
        e.x + e.w ≤ x + sumK true (kinds s) (lens st) ∧
        e.y + e.h ≤ y + sumK false (kinds s) (lens st) := by
  intro L
  induction L with
  | nil => intro s _ st _ hp; exact ⟨hp, fun _ => rfl, fun _ h => h.elim⟩
  | cons l L ih =>
    intro s hc st hl hp
    obtain ⟨P, D, T, rfl, hP, hD, hT⟩ := layer_split l _ (hl.trans (congrArg len hc.1.symm))
    have hs := step_app x y l P D T hP hD
    obtain ⟨p1, p2, p3⟩ := pos_app.1 hp
    have hp' : Pos (P ++ fire l.box D ++ T) := pos_app.2 ⟨p1, pos_fire hS l.box D p2 hD, p3⟩
    have hl' : (P ++ fire l.box D ++ T).length = len l.tgt := by
      simp [Layer.tgt, len_append, hP, hT]
    have hsum : ∀ k, sumK k (kinds l.tgt) (lens (P ++ fire l.box D ++ T)) =
        sumK k (kinds s) (lens (P ++ D ++ T)) := by
      intro k
      rw [← hc.1]
      simp only [Layer.tgt, Layer.src]
      rw [sumK_kinds _ _ _ _ _ (by simp [hP, len_append]), sumK_kinds _ _ _ _ _ hP,
        sumK_kinds _ _ _ _ _ (by simp [hP, hD, len_append]), sumK_kinds _ _ _ _ _ hP, sumK_fire hS]
    have hsplit : ∀ k, sumK k (kinds s) (lens (P ++ D ++ T)) = sumK k (kinds l.left) (lens P) +
        sumK k (kinds (S.dom l.box)) (lens D) + sumK k (kinds l.right) (lens T) := by
      intro k; rw [← hc.1]; simp only [Layer.src]
      rw [sumK_kinds _ _ _ _ _ (by simp [hP, hD, len_append]), sumK_kinds _ _ _ _ _ hP]
    obtain ⟨q1, q2, q3⟩ := ih l.tgt hc.2 _ hl' hp'
    simp only [run, hs]
    refine ⟨q1, fun k => (q2 k).trans (hsum k), ?_⟩
    rintro e (rfl | he)
    · have n1 := sumK_nonneg true (kinds l.left) _ (pos_nonneg p1)
      have n2 := sumK_nonneg false (kinds l.left) _ (pos_nonneg p1)
      have n3 := sumK_nonneg true (kinds l.right) _ (pos_nonneg p3)
      have n4 := sumK_nonneg false (kinds l.right) _ (pos_nonneg p3)
      have w1 := sumK_dom_pos hS true (.inl rfl) l.box D p2 hD
      have w2 := sumK_dom_pos hS false (.inr rfl) l.box D p2 hD
      simp only [mkEv, hsplit]
      refine ⟨w1, w2, ?_, ?_, ?_, ?_⟩ <;> grind
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := q3 e he
      rw [hsum] at r5 r6
      exact ⟨r1, r2, r3, r4, r5, r6⟩

theorem runC_geo (hS : Scope S) (x y : Rat) (st : List Item) {A B : S.Ob}
    (f : (cells S).Cell A B) (hl : st.length = len ((cells S).src f)) (hp : Pos st) :
    Pos (runC hS x y st f).2 ∧
      (∀ k, sumK k (kinds ((cells S).tgt f)) (lens (runC hS x y st f).2) =
        sumK k (kinds ((cells S).src f)) (lens st)) ∧
      ∀ e, (runC hS x y st f).1 e → 0 < e.w ∧ 0 < e.h ∧ x ≤ e.x ∧ y ≤ e.y ∧
        e.x + e.w ≤ x + sumK true (kinds ((cells S).src f)) (lens st) ∧
        e.y + e.h ≤ y + sumK false (kinds ((cells S).src f)) (lens st) := by
  induction f using ind with
  | mk d =>
    rw [runC_mk hS x y st d hl]
    exact run_geo hS x y d.layers d.src d.chain st hl hp

end Run

end DisCoLean.Double
