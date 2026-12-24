import DisCoLean.Double.Faithful
import DisCoLean.Double.Embedding

/-!
# Free_dbl Q embeds in U_dbl F_sig Q

When every square of `Q` has an arrow above and below it and a proarrow on
each side (`Full`), the double functor `ι Q : Free_dbl Q → U_dbl F_sig Q` is
injective (`ι_injective`).

A term of `Free_dbl Q` runs on items for its left side and its top (`geo`):
the run of its square in `F_sig Q` (`bridge`), with each box a rectangle at
the point where it fires. A full cut of the picture, a horizontal line at a
vertex of the left side that crosses no rectangle, is a cut of the term up to
the laws (`cutH`), and so is a vertical one (`cutV`). Two terms with the same
square share their pictures (`geo_eq`); the line between the parts of the
first crosses no box (`cross_comp`, `cross_tensor`), so it cuts the second,
and parts cut at the same place have the same squares (`partH`, `partV`, by
`Run.faithful`). The induction closes on boxes and identities (`inj_base`).

The full-cut test: a picture with two boxes has a full cut with a box on each
side (`cut_exists`), and every full cut of the picture of a term is a cut of
the term (`cutH`, `cutV`), so a square of the image with two boxes splits along
any of its full cuts into two smaller squares of the image.
-/

namespace DisCoLean.Double

universe u

namespace Inject

open Run StaircaseCat

variable {Q : SqSig.{u}}

variable (Q) in
/-- Every square has an arrow above and below it and a proarrow on each side. -/
def Full : Prop :=
  ∀ {A B C D : Q.Ob} (b : Q.Sq A B C D), 0 < (Q.dom b).size ∧ 0 < (Q.cod b).size ∧
    0 < (Q.left b).size ∧ 0 < (Q.right b).size

/-- The arrows of a path of arrows as a staircase. -/
abbrev iV {A B : Q.Ob} (X : Path Q.V A B) : Q.toSig.Stair A B :=
  Path.map (fun A => A) (fun x => (Sum.inl x : Step Q.V Q.H _ _)) X

/-- The proarrows of a path of proarrows as a staircase. -/
abbrev iH {A B : Q.Ob} (L : Path Q.H A B) : Q.toSig.Stair A B :=
  Path.map (fun A => A) (fun y => (Sum.inr y : Step Q.V Q.H _ _)) L

theorem kinds_iV {A B : Q.Ob} (X : Path Q.V A B) : kinds (iV X) = List.replicate X.size true := by
  induction X with
  | nil => rfl
  | cons X e ih =>
    show kinds (iV X) ++ [true] = _
    rw [ih, Path.size_cons, List.replicate_succ']

theorem kinds_iH {A B : Q.Ob} (L : Path Q.H A B) : kinds (iH L) = List.replicate L.size false := by
  induction L with
  | nil => rfl
  | cons L e ih =>
    show kinds (iH L) ++ [false] = _
    rw [ih, Path.size_cons, List.replicate_succ']

theorem len_iV {A B : Q.Ob} (X : Path Q.V A B) : len (iV X) = X.size := by simp [len, kinds_iV]
theorem len_iH {A B : Q.Ob} (L : Path Q.H A B) : len (iH L) = L.size := by simp [len, kinds_iH]

/-- The sum of the lengths. -/
abbrev tot (st : List Item) : Rat := (lens st).sum

theorem sumK_rep (k b : Bool) (n : Nat) (st : List Item) (h : st.length = n) :
    sumK k (List.replicate n b) (lens st) = if b = k then tot st else 0 := by
  induction n generalizing st with
  | zero => cases st <;> simp_all [sumK, tot, lens]
  | succ n ih =>
    cases st with
    | nil => simp at h
    | cons i st =>
      simp only [List.replicate_succ, lens, List.map_cons, sumK]
      rw [show sumK k (List.replicate n b) (List.map Prod.snd st) = _ from ih st (by simpa using h)]
      by_cases hb : b = k <;> simp [hb, tot, lens] <;> grind

theorem kinds_box_dom {A B C D : Q.Ob} (b : Q.Sq A B C D) :
    kinds (Q.toSig.dom ⟨A, D, b⟩) = List.replicate (Q.left b).size false ++
      List.replicate (Q.dom b).size true := by
  show kinds (iH (Q.left b) ++ iV (Q.dom b)) = _
  rw [kinds_append, kinds_iH, kinds_iV]

theorem kinds_box_cod {A B C D : Q.Ob} (b : Q.Sq A B C D) :
    kinds (Q.toSig.cod ⟨A, D, b⟩) = List.replicate (Q.cod b).size true ++
      List.replicate (Q.right b).size false := by
  show kinds (iV (Q.cod b) ++ iH (Q.right b)) = _
  rw [kinds_append, kinds_iV, kinds_iH]

theorem scope (hQ : Full Q) : Scope Q.toSig := by
  intro X Y b
  obtain ⟨A, D, b⟩ := b
  obtain ⟨h1, h2, h3, h4⟩ := hQ b
  rw [kinds_box_dom, kinds_box_cod]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [List.mem_replicate] <;> omega

/-! ## The picture of a term -/

/-- The events of a term on items for its left side and its top, with the
items for its bottom and its right side. -/
def geo : {A B C D : Q.Ob} → FreeSq.Term Q A B C D → Rat → Rat → List Item → List Item →
    (Ev Q.toSig → Prop) × List Item × List Item
  | _, _, _, _, .gen b, x, y, sL, sX =>
    ((fun e => e = mkEv (S := Q.toSig) ⟨_, _, b⟩ x y (sL ++ sX)),
      (fire (S := Q.toSig) ⟨_, _, b⟩ (sL ++ sX)).take (Q.cod b).size,
      (fire (S := Q.toSig) ⟨_, _, b⟩ (sL ++ sX)).drop (Q.cod b).size)
  | _, _, _, _, .id _, _, _, sL, sX => (fun _ => False, sX, sL)
  | _, _, _, _, .unit _, _, _, sL, sX => (fun _ => False, sX, sL)
  | _, _, _, _, .comp f g, x, y, sL, sX =>
    let r1 := geo f x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX
    let r2 := geo g x y (sL.take g.left.size) r1.2.1
    ((fun e => r1.1 e ∨ r2.1 e), r2.2.1, r2.2.2 ++ r1.2.2)
  | _, _, _, _, .tensor f g, x, y, sL, sX =>
    let r1 := geo f x y sL (sX.take f.dom.size)
    let r2 := geo g (x + tot r1.2.1) y r1.2.2 (sX.drop f.dom.size)
    ((fun e => r1.1 e ∨ r2.1 e), r1.2.1 ++ r2.2.1, r2.2.2)

theorem geo_len {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) (x y : Rat)
    (sL sX : List Item) (hL : sL.length = t.left.size) (hX : sX.length = t.dom.size) :
    (geo t x y sL sX).2.1.length = t.cod.size ∧ (geo t x y sL sX).2.2.length = t.right.size := by
  induction t generalizing x y sL sX with
  | gen b =>
    have : (kinds (Q.toSig.cod ⟨_, _, b⟩)).length = (Q.cod b).size + (Q.right b).size := by
      rw [kinds_box_cod]; simp
    simp only [geo, List.length_take, List.length_drop, length_fire, this, FreeSq.Term.cod,
      FreeSq.Term.right]
    omega
  | id X => exact ⟨hX, hL⟩
  | unit L => exact ⟨hX, hL⟩
  | comp f g ihf ihg =>
    simp only [FreeSq.Term.left, Path.size_append] at hL
    obtain ⟨f1, f2⟩ := ihf h.1 x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX
      (by simp; omega) hX
    obtain ⟨g1, g2⟩ := ihg h.2.1 x y (sL.take g.left.size) _ (by simp; omega)
      (f1.trans (congrArg Path.size h.2.2))
    exact ⟨g1, by simp only [geo, List.length_append, g2, f2, FreeSq.Term.right, Path.size_append]⟩
  | tensor f g ihf ihg =>
    simp only [FreeSq.Term.dom, Path.size_append] at hX
    obtain ⟨f1, f2⟩ := ihf h.1 x y sL (sX.take f.dom.size) hL (by simp; omega)
    obtain ⟨g1, g2⟩ := ihg h.2.1 (x + tot (geo f x y sL (sX.take f.dom.size)).2.1) y _
      (sX.drop f.dom.size) (f2.trans (congrArg Path.size h.2.2)) (by simp; omega)
    exact ⟨by simp only [geo, List.length_append, f1, g1, FreeSq.Term.cod, Path.size_append], g2⟩

/-- The square of a term in `F_sig Q`. -/
noncomputable abbrev sqOf {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) :
    (FreeIso.FS Q).Square A B C D :=
  (FreeSq.eval (FreeIso.τ Q) t h).1

theorem sq_bd {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) :
    (sqOf t h).X = t.dom ∧ (sqOf t h).Y = t.cod ∧ (sqOf t h).L = t.left ∧ (sqOf t h).R = t.right := by
  obtain ⟨e1, e2, e3, e4⟩ := (FreeSq.eval (FreeIso.τ Q) t h).2
  exact ⟨e1.trans (Path.fold_single_cat _), e2.trans (Path.fold_single_cat _),
    e3.trans (Path.fold_single_cat _), e4.trans (Path.fold_single_cat _)⟩

theorem len_src {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) :
    len ((Free.cells Q.toSig).src (sqOf t h).cell) = t.left.size + t.dom.size := by
  rw [(sqOf t h).src_cell, len_append]
  erw [len_iH, len_iV]
  rw [(sq_bd t h).1, (sq_bd t h).2.2.1]

theorem sumK_iH (k : Bool) {A B : Q.Ob} (L : Path Q.H A B) (st : List Item) (h : st.length = L.size) :
    sumK k (kinds (iH L)) (lens st) = if k = false then tot st else 0 := by
  rw [kinds_iH, sumK_rep _ _ _ _ h]; cases k <;> simp

theorem sumK_iV (k : Bool) {A B : Q.Ob} (X : Path Q.V A B) (st : List Item) (h : st.length = X.size) :
    sumK k (kinds (iV X)) (lens st) = if k = true then tot st else 0 := by
  rw [kinds_iV, sumK_rep _ _ _ _ h]; cases k <;> simp


section squares

variable (hS : Scope Q.toSig)

theorem len_cell {A B C D : Q.Ob} (F : (FreeIso.FS Q).Square A B C D) :
    len ((Free.cells Q.toSig).src F.cell) = F.L.size + F.X.size ∧
      len ((Free.cells Q.toSig).tgt F.cell) = F.Y.size + F.R.size := by
  rw [F.src_cell, F.tgt_cell, len_append, len_append]
  erw [len_iH, len_iV, len_iV, len_iH]
  exact ⟨rfl, rfl⟩

/-- The run of `f >> g`: `f` on the top of the left side and the top, then
`g` on the bottom of the left side and what `f` puts below. -/
theorem runC_comp {A B C D E F : Q.Ob} (f : (FreeIso.FS Q).Square A B C D)
    (g : (FreeIso.FS Q).Square C D E F) (hYX : f.Y = g.X) (x y : Rat) (sM sL sX : List Item)
    (hM : sM.length = g.L.size) (hL : sL.length = f.L.size) (hX : sX.length = f.X.size) :
    runC hS x y (sM ++ sL ++ sX) (StaircaseCat.sqComp f g) =
      ((fun e => (runC hS x (y + tot sM) (sL ++ sX) f.cell).1 e ∨
        (runC hS x y (sM ++ (runC hS x (y + tot sM) (sL ++ sX) f.cell).2.take f.Y.size) g.cell).1 e),
        (runC hS x y (sM ++ (runC hS x (y + tot sM) (sL ++ sX) f.cell).2.take f.Y.size) g.cell).2 ++
          (runC hS x (y + tot sM) (sL ++ sX) f.cell).2.drop f.Y.size) := by
  have lf := runC_length hS x (y + tot sM) (sL ++ sX) f.cell (by rw [(len_cell f).1]; simp [hL, hX])
  rw [(len_cell f).2] at lf
  unfold StaircaseCat.sqComp
  rw [runC_vc hS x y _ _ _ (StaircaseCat.sqComp_ok f g hYX) (by
    rw [(Free.free Q.toSig).S.src_W, len_append, len_append, (len_cell f).1]
    erw [len_iH, len_nil]; simp; omega)]
  rw [show sM ++ sL ++ sX = sM ++ (sL ++ sX) ++ [] by simp,
    runC_W hS x y _ _ _ _ _ _ (by erw [len_iH]; exact hM) (by rw [(len_cell f).1]; simp [hL, hX]) rfl]
  erw [sumK_iH _ _ _ hM, sumK_iH _ _ _ hM]
  simp only [Bool.true_eq_false, if_false, ite_true, Rat.add_zero, List.append_nil]
  have e1 : sM ++ (runC hS x (y + tot sM) (sL ++ sX) f.cell).2 =
      [] ++ (sM ++ (runC hS x (y + tot sM) (sL ++ sX) f.cell).2.take f.Y.size) ++
        (runC hS x (y + tot sM) (sL ++ sX) f.cell).2.drop f.Y.size := by simp
  rw [e1, runC_W hS x y _ _ _ _ _ _ rfl (by rw [(len_cell g).1, ← hYX]; simp [hM]; omega)
    (by erw [len_iH]; simp; omega)]
  simp only [List.nil_append, lens, List.map_nil, kinds, sumK, Rat.add_zero]

/-- The run of `f @ g`: `f` on the left side and the left of the top, then `g`
on what `f` puts on its right and the right of the top. -/
theorem runC_tensor {A B C D E F : Q.Ob} (f : (FreeIso.FS Q).Square A B D E)
    (g : (FreeIso.FS Q).Square B C E F) (hRL : f.R = g.L) (x y : Rat) (sL sX sZ : List Item)
    (hL : sL.length = f.L.size) (hX : sX.length = f.X.size) (hZ : sZ.length = g.X.size) :
    runC hS x y (sL ++ sX ++ sZ) (StaircaseCat.sqTensor f g) =
      ((fun e => (runC hS x y (sL ++ sX) f.cell).1 e ∨
        (runC hS (x + tot ((runC hS x y (sL ++ sX) f.cell).2.take f.Y.size)) y
          ((runC hS x y (sL ++ sX) f.cell).2.drop f.Y.size ++ sZ) g.cell).1 e),
        (runC hS x y (sL ++ sX) f.cell).2.take f.Y.size ++
          (runC hS (x + tot ((runC hS x y (sL ++ sX) f.cell).2.take f.Y.size)) y
            ((runC hS x y (sL ++ sX) f.cell).2.drop f.Y.size ++ sZ) g.cell).2) := by
  have lf := runC_length hS x y (sL ++ sX) f.cell (by rw [(len_cell f).1]; simp [hL, hX])
  rw [(len_cell f).2] at lf
  unfold StaircaseCat.sqTensor
  rw [runC_vc hS x y _ _ _ (StaircaseCat.sqTensor_ok f g hRL) (by
    rw [(Free.free Q.toSig).S.src_W, len_append, len_append, (len_cell f).1]
    erw [len_iV, len_nil]; simp; omega)]
  rw [show sL ++ sX ++ sZ = [] ++ (sL ++ sX) ++ sZ by simp,
    runC_W hS x y _ _ _ _ _ _ rfl (by rw [(len_cell f).1]; simp [hL, hX]) (by erw [len_iV]; exact hZ)]
  simp only [List.nil_append, lens, List.map_nil, kinds, sumK, Rat.add_zero]
  have e1 : (runC hS x y (sL ++ sX) f.cell).2 ++ sZ =
      (runC hS x y (sL ++ sX) f.cell).2.take f.Y.size ++
        ((runC hS x y (sL ++ sX) f.cell).2.drop f.Y.size ++ sZ) ++ [] := by
    rw [List.append_nil, ← List.append_assoc, List.take_append_drop]
  rw [e1, runC_W hS x y _ _ _ _ _ _ (by erw [len_iV]; simp; omega)
    (by rw [(len_cell g).1, ← hRL]; simp [hZ]; omega) rfl]
  erw [sumK_iV _ _ _ (by simp; omega), sumK_iV _ _ _ (by simp; omega)]
  simp only [Bool.false_eq_true, if_false, ite_true, Rat.add_zero, List.append_nil]

end squares

/-- The picture of a term is the run of its square. -/
theorem bridge (hS : Scope Q.toSig) {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf)
    (x y : Rat) (sL sX : List Item) (hL : sL.length = t.left.size) (hX : sX.length = t.dom.size) :
    runC hS x y (sL ++ sX) (sqOf t h).cell =
      ((geo t x y sL sX).1, (geo t x y sL sX).2.1 ++ (geo t x y sL sX).2.2) := by
  induction t generalizing x y sL sX with
  | gen b =>
    show runC hS x y _ (Free.gen ⟨_, _, b⟩) = _
    rw [runC_gen hS x y _ _ (by
      show _ = len (iH (Q.left b) ++ iV (Q.dom b))
      rw [len_append, len_iH, len_iV, List.length_append, hL, hX]; rfl)]
    simp [geo]
  | id X =>
    have : sL = [] := List.eq_nil_of_length_eq_zero hL
    subst this
    refine (runC_id hS x y ([] ++ sX) _ ?_).trans ?_
    · erw [len_iV, Path.fold_single_cat]; simpa [FreeSq.Term.dom] using hX
    · simp [geo]
  | unit L =>
    have : sX = [] := List.eq_nil_of_length_eq_zero hX
    subst this
    refine (runC_id hS x y (sL ++ []) _ ?_).trans ?_
    · erw [len_iH, Path.fold_single_cat]; simpa [FreeSq.Term.left] using hL
    · simp [geo]
  | @comp A B C D E F f g ihf ihg =>
    simp only [FreeSq.Term.left, Path.size_append] at hL
    have hF := sq_bd f h.1
    have hG := sq_bd g h.2.1
    have hYX : (sqOf f h.1).Y = (sqOf g h.2.1).X := by rw [hF.2.1, hG.1, h.2.2]
    have lf := geo_len f h.1 x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX
      (by simp; omega) hX
    rw [show sL ++ sX = sL.take g.left.size ++ sL.drop g.left.size ++ sX by simp]
    refine (runC_comp hS (sqOf f h.1) (sqOf g h.2.1) hYX x y _ _ _
      (by rw [hG.2.2.1]; simp; omega) (by rw [hF.2.2.1]; simp; omega) (by rw [hF.1]; exact hX)).trans ?_
    rw [ihf h.1 x _ _ sX (by simp; omega) hX, hF.2.1, List.take_left' lf.1, List.drop_left' lf.1,
      ihg h.2.1 x y _ _ (by simp; omega) (lf.1.trans (congrArg Path.size h.2.2))]
    simp only [geo, List.append_assoc]
  | @tensor A B C D E F f g ihf ihg =>
    simp only [FreeSq.Term.dom, Path.size_append] at hX
    have hF := sq_bd f h.1
    have hG := sq_bd g h.2.1
    have hRL : (sqOf f h.1).R = (sqOf g h.2.1).L := by rw [hF.2.2.2, hG.2.2.1, h.2.2]
    have lf := geo_len f h.1 x y sL (sX.take f.dom.size) hL (by simp; omega)
    rw [show sL ++ sX = sL ++ sX.take f.dom.size ++ sX.drop f.dom.size by simp]
    refine (runC_tensor hS (sqOf f h.1) (sqOf g h.2.1) hRL x y _ _ _
      (by rw [hF.2.2.1]; exact hL) (by rw [hF.1]; simp; omega) (by rw [hG.1]; simp; omega)).trans ?_
    rw [ihf h.1 x y _ _ hL (by simp; omega), hF.2.1, List.take_left' lf.1, List.drop_left' lf.1,
      ihg h.2.1 _ y _ _ (lf.2.trans (congrArg Path.size h.2.2)) (by simp; omega)]
    simp only [geo, List.append_assoc]

/-! ## Lengths and sums -/

theorem tot_append (P T : List Item) : tot (P ++ T) = tot P + tot T := by
  simp [tot, lens, List.sum_append]

theorem tot_take_drop (k : Nat) (st : List Item) : tot (st.take k) + tot (st.drop k) = tot st := by
  rw [← tot_append, List.take_append_drop]

theorem pos_sub {P T : List Item} (h : Pos (P ++ T)) : Pos P ∧ Pos T :=
  ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩

theorem pos_take {st : List Item} (h : Pos st) (k : Nat) : Pos (st.take k) :=
  fun i hi => h i (List.mem_of_mem_take hi)

theorem pos_drop {st : List Item} (h : Pos st) (k : Nat) : Pos (st.drop k) :=
  fun i hi => h i (List.mem_of_mem_drop hi)

theorem tot_nonneg {st : List Item} (h : Pos st) : 0 ≤ tot st := by
  induction st with
  | nil => simp [tot, lens]
  | cons i st ih =>
    have := h i (by simp)
    have := ih (fun j hj => h j (by simp [hj]))
    simp only [tot, lens, List.map_cons, List.sum_cons] at *; grind

theorem tot_pos {st : List Item} (h : Pos st) (hne : st ≠ []) : 0 < tot st := by
  cases st with
  | nil => exact absurd rfl hne
  | cons i st =>
    have := h i (by simp)
    have := tot_nonneg (fun j hj => h j (by simp [hj]) : Pos st)
    simp only [tot, lens, List.map_cons, List.sum_cons] at *; grind

/-- Prefix sums of positive lengths are strictly increasing. -/
theorem tot_take_lt {st : List Item} (h : Pos st) {i j : Nat} (hij : i < j) (hj : j ≤ st.length) :
    tot (st.take i) < tot (st.take j) := by
  have e : st.take j = st.take i ++ (st.drop i).take (j - i) := by
    rw [← List.take_add, show i + (j - i) = j by omega]
  rw [e, tot_append]
  have : 0 < tot ((st.drop i).take (j - i)) :=
    tot_pos (pos_take (pos_drop h i) _) (by simp; omega)
  grind

theorem tot_take_inj {st : List Item} (h : Pos st) {i j : Nat} (hi : i ≤ st.length)
    (hj : j ≤ st.length) (e : tot (st.take i) = tot (st.take j)) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := tot_take_lt h hij hj; grind
  · exact hij
  · have := tot_take_lt h hij hi; grind

theorem tot_take_append (P T : List Item) (k : Nat) (hk : k ≤ P.length) :
    tot ((P ++ T).take k) = tot (P.take k) := by
  rw [List.take_append_of_le_length hk]

theorem tot_take_append' (P T : List Item) (k : Nat) :
    tot ((P ++ T).take (P.length + k)) = tot P + tot (T.take k) := by
  rw [List.take_append, List.take_of_length_le (by omega), tot_append]; simp

/-- A path cut after `k` edges. -/
theorem Path.split {O : Type u} {E : O → O → Type u} {A B : O} (p : Path E A B) :
    ∀ k ≤ p.size, ∃ (X : O) (p1 : Path E A X) (p2 : Path E X B), p = p1 ++ p2 ∧ p1.size = k := by
  induction p with
  | nil => intro k hk; exact ⟨_, .nil _, .nil _, rfl, by simp at hk; simp [hk]⟩
  | cons p e ih =>
    intro k hk
    by_cases h : k = p.size + 1
    · exact ⟨_, .cons p e, .nil _, rfl, by simp [h]⟩
    · obtain ⟨X, p1, p2, rfl, h1⟩ := ih k (by simp at hk; omega)
      exact ⟨X, p1, .cons p2 e, rfl, h1⟩

/-- Two cuts of a path after the same number of edges are the same cut. -/
theorem Path.append_inj {O : Type u} {E : O → O → Type u} {A X Y B : O} (p1 : Path E A X)
    (p2 : Path E X B) (q1 : Path E A Y) (q2 : Path E Y B) (h : p1 ++ p2 = q1 ++ q2)
    (hs : p1.size = q1.size) : X = Y ∧ HEq p1 q1 ∧ HEq p2 q2 := by
  obtain ⟨w, h1, h2⟩ := Path.append_eq_append p1 q1 p2 q2 h (by omega)
  obtain ⟨e, hw⟩ := Path.eq_nil_of_size w (by have := congrArg Path.size h1; simp at this; omega)
  subst e
  cases eq_of_heq hw
  exact ⟨rfl, by rw [h1]; rfl, by rw [h2]; simp⟩

/-! ## Facts about pictures -/

theorem sumK_side (k : Bool) {A B C : Q.Ob} (L : Path Q.H A B) (X : Path Q.V B C) (sL sX : List Item)
    (hL : sL.length = L.size) (hX : sX.length = X.size) :
    sumK k (kinds (iH L ++ iV X)) (lens (sL ++ sX)) = if k = true then tot sX else tot sL := by
  rw [kinds_append, lens, List.map_append, sumK_append _ _ _ _ _ (by simp [kinds_iH, hL])]
  show sumK k (kinds (iH L)) (lens sL) + sumK k (kinds (iV X)) (lens sX) = _
  rw [sumK_iH _ _ _ hL, sumK_iV _ _ _ hX]
  cases k <;> simp [Rat.zero_add, Rat.add_zero]

theorem sumK_side' (k : Bool) {A B C : Q.Ob} (Y : Path Q.V A B) (R : Path Q.H B C) (sY sR : List Item)
    (hY : sY.length = Y.size) (hR : sR.length = R.size) :
    sumK k (kinds (iV Y ++ iH R)) (lens (sY ++ sR)) = if k = true then tot sY else tot sR := by
  rw [kinds_append, lens, List.map_append, sumK_append _ _ _ _ _ (by simp [kinds_iV, hY])]
  show sumK k (kinds (iV Y)) (lens sY) + sumK k (kinds (iH R)) (lens sR) = _
  rw [sumK_iV _ _ _ hY, sumK_iH _ _ _ hR]
  cases k <;> simp [Rat.zero_add, Rat.add_zero]

/-- The outputs of a picture are positive and keep the width and the height,
and its boxes are rectangles of positive size inside it. -/
theorem geo_facts (hS : Scope Q.toSig) {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf)
    (x y : Rat) (sL sX : List Item) (hL : sL.length = t.left.size) (hX : sX.length = t.dom.size)
    (hp : Pos (sL ++ sX)) :
    Pos (geo t x y sL sX).2.1 ∧ Pos (geo t x y sL sX).2.2 ∧
      tot (geo t x y sL sX).2.1 = tot sX ∧ tot (geo t x y sL sX).2.2 = tot sL ∧
      ∀ e, (geo t x y sL sX).1 e → 0 < e.w ∧ 0 < e.h ∧ x ≤ e.x ∧ y ≤ e.y ∧
        e.x + e.w ≤ x + tot sX ∧ e.y + e.h ≤ y + tot sL := by
  obtain ⟨g1, g2, g3⟩ := runC_geo hS x y (sL ++ sX) (sqOf t h).cell
    (by rw [len_src t h]; simp [hL, hX]) hp
  rw [bridge hS t h x y sL sX hL hX] at g1 g2 g3
  have ll := geo_len t h x y sL sX hL hX
  have hsrc : (Free.cells Q.toSig).src (sqOf t h).cell = iH t.left ++ iV t.dom := by
    rw [(sqOf t h).src_cell, (sq_bd t h).1, (sq_bd t h).2.2.1]
  have htgt : (Free.cells Q.toSig).tgt (sqOf t h).cell = iV t.cod ++ iH t.right := by
    rw [(sqOf t h).tgt_cell, (sq_bd t h).2.1, (sq_bd t h).2.2.2]
  rw [hsrc, htgt] at g2
  rw [hsrc] at g3
  have k1 := g2 true
  have k2 := g2 false
  rw [sumK_side' _ _ _ _ _ ll.1 ll.2, sumK_side _ _ _ _ _ hL hX] at k1 k2
  simp only [if_true, Bool.false_eq_true, if_false] at k1 k2
  refine ⟨(pos_sub g1).1, (pos_sub g1).2, k1, k2, fun e he => ?_⟩
  have := g3 e he
  rw [sumK_side _ _ _ _ _ hL hX, sumK_side _ _ _ _ _ hL hX] at this
  simpa using this

/-! ## Cutting a term -/

/-- A term that is a box or an identity. -/
def Base : {A B C D : Q.Ob} → FreeSq.Term Q A B C D → Prop
  | _, _, _, _, .gen _ => True
  | _, _, _, _, .id _ => True
  | _, _, _, _, .unit _ => True
  | _, _, _, _, .comp _ _ => False
  | _, _, _, _, .tensor _ _ => False

open FreeSq in
theorem bd_mk {A B C D : Q.Ob} {t t' : Term Q A B C D} {h h'} (e : mk t h = mk t' h') :
    t.dom = t'.dom ∧ t.cod = t'.cod ∧ t.left = t'.left ∧ t.right = t'.right :=
  ⟨congrArg sdom e, congrArg scod e, congrArg sleft e, congrArg sright e⟩

open FreeSq in
theorem mk_comp_congr {A B C D E F : Q.Ob} {f f' : Term Q A B C D} {g g' : Term Q C D E F}
    {hf hf' hg hg'} (ef : mk f hf = mk f' hf') (eg : mk g hg = mk g' hg') (e e') :
    mk (.comp f g) ⟨hf, hg, e⟩ = mk (.comp f' g') ⟨hf', hg', e'⟩ := by
  rw [← comp_mk f g hf hg e, ← comp_mk f' g' hf' hg' e']; exact comp_eq ef eg _

open FreeSq in
theorem mk_tensor_congr {A B C D E F : Q.Ob} {f f' : Term Q A B D E} {g g' : Term Q B C E F}
    {hf hf' hg hg'} (ef : mk f hf = mk f' hf') (eg : mk g hg = mk g' hg') (e e') :
    mk (.tensor f g) ⟨hf, hg, e⟩ = mk (.tensor f' g') ⟨hf', hg', e'⟩ := by
  rw [← tensor_mk f g hf hg e, ← tensor_mk f' g' hf' hg' e']; exact tensor_eq ef eg _

theorem gen_ev {A B C D : Q.Ob} (b : Q.Sq A B C D) (x y : Rat) (sL sX : List Item)
    (hL : sL.length = (Q.left b).size) (hX : sX.length = (Q.dom b).size) :
    (mkEv (S := Q.toSig) ⟨_, _, b⟩ x y (sL ++ sX)).x = x ∧
      (mkEv (S := Q.toSig) ⟨_, _, b⟩ x y (sL ++ sX)).y = y ∧
      (mkEv (S := Q.toSig) ⟨_, _, b⟩ x y (sL ++ sX)).w = tot sX ∧
      (mkEv (S := Q.toSig) ⟨_, _, b⟩ x y (sL ++ sX)).h = tot sL := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show sumK true (kinds (iH (Q.left b) ++ iV (Q.dom b))) (lens (sL ++ sX)) = _
    rw [sumK_side _ _ _ _ _ hL hX]; rfl
  · show sumK false (kinds (iH (Q.left b) ++ iV (Q.dom b))) (lens (sL ++ sX)) = _
    rw [sumK_side _ _ _ _ _ hL hX]; rfl

/-- A horizontal line at a vertex of the left side that crosses no box cuts
the term in two. -/
theorem cutH (hS : Scope Q.toSig) : ∀ {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf)
    (x y : Rat) (sL sX : List Item), sL.length = t.left.size → sX.length = t.dom.size →
    Pos (sL ++ sX) → ∀ k ≤ t.left.size,
    (∀ e, (geo t x y sL sX).1 e → ¬ (e.y < y + tot (sL.take k) ∧ y + tot (sL.take k) < e.y + e.h)) →
    ∃ (C' D' : Q.Ob) (a : FreeSq.Term Q A B C' D') (b : FreeSq.Term Q C' D' C D)
      (ha : a.wf) (hb : b.wf) (hab : a.cod = b.dom),
      FreeSq.mk t h = FreeSq.mk (.comp a b) ⟨ha, hb, hab⟩ ∧ b.left.size = k ∧
      tot ((geo t x y sL sX).2.2.take b.right.size) = tot (sL.take k) ∧
      (Base t → Base a ∧ Base b) := by
  intro A B C D t
  induction t with
  | gen b =>
    intro h x y sL sX hL hX hp k hk hc
    obtain ⟨_, ey, _, eh⟩ := gen_ev b x y sL sX hL hX
    by_cases h0 : k = 0
    · subst h0
      exact ⟨_, _, .gen b, .id (Q.cod b), trivial, trivial, rfl,
        (FreeSq.sound (.comp_id (.gen b))).symm, rfl, by simp [FreeSq.Term.right], fun _ => ⟨trivial, trivial⟩⟩
    by_cases h1 : k = (Q.left b).size
    · subst h1
      have := geo_facts hS (.gen b) h x y sL sX hL hX hp
      have ll := (geo_len (.gen b) h x y sL sX hL hX).2
      refine ⟨_, _, .id (Q.dom b), .gen b, trivial, trivial, rfl,
        (FreeSq.sound (.id_comp (.gen b))).symm, rfl, ?_, fun _ => ⟨trivial, trivial⟩⟩
      rw [List.take_of_length_le (by rw [ll]; simp [FreeSq.Term.right]),
        List.take_of_length_le (by rw [hL]; simp [FreeSq.Term.left])]
      exact this.2.2.2.1
    · exfalso
      simp only [FreeSq.Term.left] at hk
      have hp' := (pos_sub hp).1
      have := tot_take_lt hp' (Nat.pos_of_ne_zero h0) (by rw [hL]; exact hk)
      have := tot_take_lt hp' (show k < sL.length by rw [hL]; simp only [FreeSq.Term.left]; omega)
        (Nat.le_refl _)
      rw [List.take_zero, List.take_length] at *
      refine hc _ rfl ⟨?_, ?_⟩ <;> rw [ey] <;> try rw [eh]
      · simp [tot, lens] at *; grind
      · grind
  | id X =>
    intro h x y sL sX hL hX hp k hk hc
    have : k = 0 := by simpa [FreeSq.Term.left] using hk
    subst this
    exact ⟨_, _, .id X, .id X, trivial, trivial, rfl,
      (FreeSq.sound (.id_comp (.id X))).symm, rfl, by simp [FreeSq.Term.right], fun _ => ⟨trivial, trivial⟩⟩
  | unit L =>
    intro h x y sL sX hL hX hp k hk hc
    obtain ⟨M, L1, L2, rfl, hk1⟩ := Path.split L k hk
    refine ⟨_, _, .unit L2, .unit L1, trivial, trivial, rfl,
      (FreeSq.sound (.unit_composition L1 L2)).symm, hk1, ?_, fun _ => ⟨trivial, trivial⟩⟩
    simp [geo, FreeSq.Term.right, hk1]
  | @comp A B C1 D1 C D f g ihf ihg =>
    intro h x y sL sX hL hX hp k hk hc
    simp only [FreeSq.Term.left, Path.size_append] at hL hk
    have hpL := (pos_sub hp).1
    have hpX := (pos_sub hp).2
    have l1 : (sL.take g.left.size).length = g.left.size := by simp; omega
    have l2 : (sL.drop g.left.size).length = f.left.size := by simp; omega
    have pf : Pos (sL.drop g.left.size ++ sX) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact pos_drop hpL _ i hi
      · exact hpX i hi
    have ff := geo_facts hS f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX pf
    have lf := geo_len f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX
    have pg : Pos (sL.take g.left.size ++ (geo f x (y + tot (sL.take g.left.size))
        (sL.drop g.left.size) sX).2.1) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact pos_take hpL _ i hi
      · exact ff.1 i hi
    have lgx := lf.1.trans (congrArg Path.size h.2.2)
    have fg := geo_facts hS g h.2.1 x y _ _ l1 lgx pg
    have lg := geo_len g h.2.1 x y _ _ l1 lgx
    by_cases hkn : k ≤ g.left.size
    · have hc' : ∀ e, (geo g x y (sL.take g.left.size) (geo f x (y + tot (sL.take g.left.size))
          (sL.drop g.left.size) sX).2.1).1 e → ¬ (e.y < y + tot ((sL.take g.left.size).take k) ∧
            y + tot ((sL.take g.left.size).take k) < e.y + e.h) := by
        intro e he
        rw [List.take_take, Nat.min_eq_left hkn]
        exact hc e (Or.inr he)
      obtain ⟨C', D', a, b, ha, hb, hab, heq, hbl, hbr, -⟩ := ihg h.2.1 x y _ _ l1 lgx pg k hkn hc'
      have bg := bd_mk heq
      have hfa : f.cod = a.dom := h.2.2.trans bg.1
      refine ⟨C', D', .comp f a, b, ⟨h.1, ha, hfa⟩, hb, hab, ?_, hbl, ?_, fun h => h.elim⟩
      · refine (mk_comp_congr (hf := h.1) (hf' := h.1) rfl heq h.2.2 hfa).trans ?_
        exact (FreeSq.sound (.comp_assoc f a b)).symm
      · have : b.right.size ≤ (geo g x y (sL.take g.left.size) (geo f x (y + tot (sL.take g.left.size))
            (sL.drop g.left.size) sX).2.1).2.2.length := by
          rw [lg.2, bg.2.2.2]; simp [FreeSq.Term.right]
        simp only [geo]
        rw [tot_take_append _ _ _ this, hbr, List.take_take, Nat.min_eq_left hkn]
    · have hk' : k - g.left.size ≤ f.left.size := by omega
      have hc' : ∀ e, (geo f x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX).1 e →
          ¬ (e.y < y + tot (sL.take g.left.size) + tot ((sL.drop g.left.size).take (k - g.left.size)) ∧
            y + tot (sL.take g.left.size) + tot ((sL.drop g.left.size).take (k - g.left.size)) <
              e.y + e.h) := by
        intro e he
        have := hc e (Or.inl he)
        have e1 : tot (sL.take k) = tot (sL.take g.left.size) +
            tot ((sL.drop g.left.size).take (k - g.left.size)) := by
          rw [← tot_append, ← List.take_add, show g.left.size + (k - g.left.size) = k by omega]
        rw [e1, ← Rat.add_assoc] at this
        exact this
      obtain ⟨C', D', a, b, ha, hb, hab, heq, hbl, hbr, -⟩ :=
        ihf h.1 x _ _ sX l2 hX pf (k - g.left.size) hk' hc'
      have bf := bd_mk heq
      have hbg : b.cod = g.dom := bf.2.1.symm.trans h.2.2
      refine ⟨C', D', a, .comp b g, ha, ⟨hb, h.2.1, hbg⟩, hab, ?_, ?_, ?_, fun h => h.elim⟩
      · refine (mk_comp_congr (hg := h.2.1) (hg' := h.2.1) heq rfl h.2.2 hbg).trans ?_
        exact FreeSq.sound (.comp_assoc a b g)
      · simp only [FreeSq.Term.left, Path.size_append, hbl]; omega
      · simp only [geo, FreeSq.Term.right, Path.size_append]
        rw [← lg.2, tot_take_append', fg.2.2.2.1, hbr, ← tot_append, ← List.take_add,
          show g.left.size + (k - g.left.size) = k by omega]
        done
  | @tensor A B C D E F f g ihf ihg =>
    intro h x y sL sX hL hX hp k hk hc
    simp only [FreeSq.Term.dom, Path.size_append] at hX
    simp only [FreeSq.Term.left] at hL hk
    have hpL := (pos_sub hp).1
    have hpX := (pos_sub hp).2
    have l1 : (sX.take f.dom.size).length = f.dom.size := by simp; omega
    have l2 : (sX.drop f.dom.size).length = g.dom.size := by simp; omega
    have pf : Pos (sL ++ sX.take f.dom.size) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact hpL i hi
      · exact pos_take hpX _ i hi
    have ff := geo_facts hS f h.1 x y sL _ hL l1 pf
    have lf := geo_len f h.1 x y sL _ hL l1
    have lgl := lf.2.trans (congrArg Path.size h.2.2)
    have pg : Pos ((geo f x y sL (sX.take f.dom.size)).2.2 ++ sX.drop f.dom.size) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact ff.2.1 i hi
      · exact pos_drop hpX _ i hi
    obtain ⟨C1, D1, a1, b1, ha1, hb1, hab1, heq1, hbl1, hbr1, -⟩ :=
      ihf h.1 x y sL _ hL l1 pf k hk (fun e he => hc e (Or.inl he))
    have bf := bd_mk heq1
    have hk2 : b1.right.size ≤ g.left.size := by
      rw [← h.2.2, bf.2.2.2]; simp [FreeSq.Term.right]
    have hc2 : ∀ e, (geo g (x + tot (geo f x y sL (sX.take f.dom.size)).2.1) y
        (geo f x y sL (sX.take f.dom.size)).2.2 (sX.drop f.dom.size)).1 e →
        ¬ (e.y < y + tot ((geo f x y sL (sX.take f.dom.size)).2.2.take b1.right.size) ∧
          y + tot ((geo f x y sL (sX.take f.dom.size)).2.2.take b1.right.size) < e.y + e.h) := by
      intro e he; rw [hbr1]; exact hc e (Or.inr he)
    obtain ⟨C2, D2, a2, b2, ha2, hb2, hab2, heq2, hbl2, hbr2, -⟩ :=
      ihg h.2.1 _ y _ _ lgl l2 pg _ hk2 hc2
    have bg := bd_mk heq2
    have hsplit : b1.right ++ a1.right = b2.left ++ a2.left := by
      have := bf.2.2.2.symm.trans (h.2.2.trans bg.2.2.1)
      simpa [FreeSq.Term.right, FreeSq.Term.left] using this
    obtain ⟨hD, h1, h2⟩ := Path.append_inj _ _ _ _ hsplit (hbl2.symm ▸ rfl)
    subst hD
    have e1 := eq_of_heq h1
    have e2 := eq_of_heq h2
    refine ⟨C1, _, .tensor a1 a2, .tensor b1 b2, ⟨ha1, ha2, e2⟩, ⟨hb1, hb2, e1⟩,
      by simp [FreeSq.Term.cod, FreeSq.Term.dom, hab1, hab2], ?_, ?_, ?_, fun h => h.elim⟩
    · refine (mk_tensor_congr heq1 heq2 h.2.2 (bf.2.2.2.symm.trans (h.2.2.trans bg.2.2.1))).trans ?_
      exact (FreeSq.sound (.interchanging a1 a2 b1 b2)).symm
    · simpa [FreeSq.Term.left] using hbl1
    · simp only [geo, FreeSq.Term.right]
      rw [hbr2, hbr1]

/-- A vertical line at a vertex of the top that crosses no box cuts the term
in two. -/
theorem cutV (hS : Scope Q.toSig) : ∀ {A C D F : Q.Ob} (t : FreeSq.Term Q A C D F) (h : t.wf)
    (x y : Rat) (sL sX : List Item), sL.length = t.left.size → sX.length = t.dom.size →
    Pos (sL ++ sX) → ∀ k ≤ t.dom.size,
    (∀ e, (geo t x y sL sX).1 e → ¬ (e.x < x + tot (sX.take k) ∧ x + tot (sX.take k) < e.x + e.w)) →
    ∃ (B' E' : Q.Ob) (a : FreeSq.Term Q A B' D E') (b : FreeSq.Term Q B' C E' F)
      (ha : a.wf) (hb : b.wf) (hab : a.right = b.left),
      FreeSq.mk t h = FreeSq.mk (.tensor a b) ⟨ha, hb, hab⟩ ∧ a.dom.size = k ∧
      tot ((geo t x y sL sX).2.1.take a.cod.size) = tot (sX.take k) ∧
      (Base t → Base a ∧ Base b) := by
  intro A C D F t
  induction t with
  | gen b =>
    intro h x y sL sX hL hX hp k hk hc
    obtain ⟨ex, _, ew, _⟩ := gen_ev b x y sL sX hL hX
    by_cases h0 : k = 0
    · subst h0
      exact ⟨_, _, .unit (Q.left b), .gen b, trivial, trivial, rfl,
        (FreeSq.sound (.unit_tensor (.gen b))).symm, rfl, by simp [FreeSq.Term.cod], fun _ => ⟨trivial, trivial⟩⟩
    by_cases h1 : k = (Q.dom b).size
    · subst h1
      have := geo_facts hS (.gen b) h x y sL sX hL hX hp
      have ll := (geo_len (.gen b) h x y sL sX hL hX).1
      refine ⟨_, _, .gen b, .unit (Q.right b), trivial, trivial, rfl,
        (FreeSq.sound (.tensor_unit (.gen b))).symm, rfl, ?_, fun _ => ⟨trivial, trivial⟩⟩
      rw [List.take_of_length_le (by rw [ll]; simp [FreeSq.Term.cod]),
        List.take_of_length_le (by rw [hX]; simp [FreeSq.Term.dom])]
      exact this.2.2.1
    · exfalso
      simp only [FreeSq.Term.dom] at hk
      have hp' := (pos_sub hp).2
      have := tot_take_lt hp' (Nat.pos_of_ne_zero h0) (by rw [hX]; exact hk)
      have := tot_take_lt hp' (show k < sX.length by rw [hX]; simp only [FreeSq.Term.dom]; omega)
        (Nat.le_refl _)
      rw [List.take_zero, List.take_length] at *
      refine hc _ rfl ⟨?_, ?_⟩ <;> rw [ex] <;> try rw [ew]
      · simp [tot, lens] at *; grind
      · grind
  | id X =>
    intro h x y sL sX hL hX hp k hk hc
    obtain ⟨M, X1, X2, rfl, hk1⟩ := Path.split X k hk
    refine ⟨_, _, .id X1, .id X2, trivial, trivial, rfl,
      (FreeSq.sound (.tensor_unitality X1 X2)).symm, hk1, ?_, fun _ => ⟨trivial, trivial⟩⟩
    simp [geo, FreeSq.Term.cod, hk1]
  | unit L =>
    intro h x y sL sX hL hX hp k hk hc
    have : k = 0 := by simpa [FreeSq.Term.dom] using hk
    subst this
    exact ⟨_, _, .unit L, .unit L, trivial, trivial, rfl,
      (FreeSq.sound (.unit_tensor (.unit L))).symm, rfl, by simp [FreeSq.Term.cod], fun _ => ⟨trivial, trivial⟩⟩
  | @comp A C D1 F1 D F f g ihf ihg =>
    intro h x y sL sX hL hX hp k hk hc
    simp only [FreeSq.Term.left, Path.size_append] at hL
    simp only [FreeSq.Term.dom] at hX hk
    have hpL := (pos_sub hp).1
    have hpX := (pos_sub hp).2
    have l1 : (sL.take g.left.size).length = g.left.size := by simp; omega
    have l2 : (sL.drop g.left.size).length = f.left.size := by simp; omega
    have pf : Pos (sL.drop g.left.size ++ sX) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact pos_drop hpL _ i hi
      · exact hpX i hi
    have ff := geo_facts hS f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX pf
    have lf := geo_len f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX
    have pg : Pos (sL.take g.left.size ++ (geo f x (y + tot (sL.take g.left.size))
        (sL.drop g.left.size) sX).2.1) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact pos_take hpL _ i hi
      · exact ff.1 i hi
    have lgx := lf.1.trans (congrArg Path.size h.2.2)
    obtain ⟨B1, E1, a1, b1, ha1, hb1, hab1, heq1, hbl1, hbr1, -⟩ :=
      ihf h.1 x _ _ sX l2 hX pf k hk (fun e he => hc e (Or.inl he))
    have bf := bd_mk heq1
    have hk2 : a1.cod.size ≤ g.dom.size := by
      rw [← h.2.2, bf.2.1]; simp [FreeSq.Term.cod]
    have hc2 : ∀ e, (geo g x y (sL.take g.left.size) (geo f x (y + tot (sL.take g.left.size))
        (sL.drop g.left.size) sX).2.1).1 e →
        ¬ (e.x < x + tot ((geo f x (y + tot (sL.take g.left.size))
            (sL.drop g.left.size) sX).2.1.take a1.cod.size) ∧
          x + tot ((geo f x (y + tot (sL.take g.left.size))
            (sL.drop g.left.size) sX).2.1.take a1.cod.size) < e.x + e.w) := by
      intro e he; rw [hbr1]; exact hc e (Or.inr he)
    obtain ⟨B2, E2, a2, b2, ha2, hb2, hab2, heq2, hbl2, hbr2, -⟩ :=
      ihg h.2.1 x y _ _ l1 lgx pg _ hk2 hc2
    have bg := bd_mk heq2
    have hsplit : a1.cod ++ b1.cod = a2.dom ++ b2.dom := by
      have := bf.2.1.symm.trans (h.2.2.trans bg.1)
      simpa [FreeSq.Term.cod, FreeSq.Term.dom] using this
    obtain ⟨hB, h1, h2⟩ := Path.append_inj _ _ _ _ hsplit (hbl2.symm ▸ rfl)
    subst hB
    have e1 := eq_of_heq h1
    have e2 := eq_of_heq h2
    refine ⟨_, _, .comp a1 a2, .comp b1 b2, ⟨ha1, ha2, e1⟩, ⟨hb1, hb2, e2⟩,
      by simp [FreeSq.Term.right, FreeSq.Term.left, hab1, hab2], ?_, ?_, ?_, fun h => h.elim⟩
    · refine (mk_comp_congr heq1 heq2 h.2.2 (bf.2.1.symm.trans (h.2.2.trans bg.1))).trans ?_
      exact FreeSq.sound (.interchanging a1 b1 a2 b2)
    · simpa [FreeSq.Term.dom] using hbl1
    · simp only [geo, FreeSq.Term.cod]
      rw [hbr2, hbr1]
  | @tensor A B C D E F f g ihf ihg =>
    intro h x y sL sX hL hX hp k hk hc
    simp only [FreeSq.Term.dom, Path.size_append] at hX hk
    simp only [FreeSq.Term.left] at hL
    have hpL := (pos_sub hp).1
    have hpX := (pos_sub hp).2
    have l1 : (sX.take f.dom.size).length = f.dom.size := by simp; omega
    have l2 : (sX.drop f.dom.size).length = g.dom.size := by simp; omega
    have pf : Pos (sL ++ sX.take f.dom.size) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact hpL i hi
      · exact pos_take hpX _ i hi
    have ff := geo_facts hS f h.1 x y sL _ hL l1 pf
    have lf := geo_len f h.1 x y sL _ hL l1
    have lgl := lf.2.trans (congrArg Path.size h.2.2)
    have pg : Pos ((geo f x y sL (sX.take f.dom.size)).2.2 ++ sX.drop f.dom.size) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact ff.2.1 i hi
      · exact pos_drop hpX _ i hi
    by_cases hkn : k ≤ f.dom.size
    · have hc' : ∀ e, (geo f x y sL (sX.take f.dom.size)).1 e →
          ¬ (e.x < x + tot ((sX.take f.dom.size).take k) ∧
            x + tot ((sX.take f.dom.size).take k) < e.x + e.w) := by
        intro e he
        rw [List.take_take, Nat.min_eq_left hkn]
        exact hc e (Or.inl he)
      obtain ⟨B', E', a, b, ha, hb, hab, heq, hbl, hbr, -⟩ := ihf h.1 x y sL _ hL l1 pf k hkn hc'
      have bf := bd_mk heq
      have hbg : b.right = g.left := bf.2.2.2.symm.trans h.2.2
      refine ⟨B', E', a, .tensor b g, ha, ⟨hb, h.2.1, hbg⟩, hab, ?_, hbl, ?_, fun h => h.elim⟩
      · refine (mk_tensor_congr (hg := h.2.1) (hg' := h.2.1) heq rfl h.2.2 hbg).trans ?_
        exact FreeSq.sound (.tensor_assoc a b g)
      · have : a.cod.size ≤ (geo f x y sL (sX.take f.dom.size)).2.1.length := by
          rw [lf.1, bf.2.1]; simp [FreeSq.Term.cod]
        simp only [geo]
        rw [tot_take_append _ _ _ this, hbr, List.take_take, Nat.min_eq_left hkn]
    · have hk' : k - f.dom.size ≤ g.dom.size := by omega
      have hc' : ∀ e, (geo g (x + tot (geo f x y sL (sX.take f.dom.size)).2.1) y
          (geo f x y sL (sX.take f.dom.size)).2.2 (sX.drop f.dom.size)).1 e →
          ¬ (e.x < x + tot (geo f x y sL (sX.take f.dom.size)).2.1 +
              tot ((sX.drop f.dom.size).take (k - f.dom.size)) ∧
            x + tot (geo f x y sL (sX.take f.dom.size)).2.1 +
              tot ((sX.drop f.dom.size).take (k - f.dom.size)) < e.x + e.w) := by
        intro e he
        have := hc e (Or.inr he)
        have e1 : tot (sX.take k) = tot (sX.take f.dom.size) +
            tot ((sX.drop f.dom.size).take (k - f.dom.size)) := by
          rw [← tot_append, ← List.take_add, show f.dom.size + (k - f.dom.size) = k by omega]
        rw [e1, ← Rat.add_assoc, ← ff.2.2.1] at this
        exact this
      obtain ⟨B', E', a, b, ha, hb, hab, heq, hbl, hbr, -⟩ :=
        ihg h.2.1 _ y _ _ lgl l2 pg (k - f.dom.size) hk' hc'
      have bg := bd_mk heq
      have hfa : f.right = a.left := h.2.2.trans bg.2.2.1
      refine ⟨B', E', .tensor f a, b, ⟨h.1, ha, hfa⟩, hb, hab, ?_, ?_, ?_, fun h => h.elim⟩
      · refine (mk_tensor_congr (hf := h.1) (hf' := h.1) rfl heq h.2.2 hfa).trans ?_
        exact (FreeSq.sound (.tensor_assoc f a b)).symm
      · simp only [FreeSq.Term.dom, Path.size_append, hbl]; omega
      · simp only [geo, FreeSq.Term.cod, Path.size_append]
        rw [← lf.1, tot_take_append', hbr, ff.2.2.1, ← tot_append, ← List.take_add,
          show f.dom.size + (k - f.dom.size) = k by omega]

/-! ## Matching cuts have matching parts -/

theorem iV_inj {A : Q.Ob} : ∀ {B : Q.Ob} (X X' : Path Q.V A B), iV X = iV X' → X = X' := by
  intro B X
  induction X with
  | nil => intro X' h; cases X' with
    | nil => rfl
    | cons p e => cases h
  | cons p e ih => intro X' h; cases X' with
    | nil => cases h
    | cons p' e' =>
      injection h with h1 h2 h3 h4
      subst h1
      cases ih p' (eq_of_heq h3)
      have h5 : (Sum.inl e : Step Q.V Q.H _ _) = Sum.inl e' := eq_of_heq h4
      cases h5; rfl

theorem iH_inj {A : Q.Ob} : ∀ {B : Q.Ob} (L L' : Path Q.H A B), iH L = iH L' → L = L' := by
  intro B L
  induction L with
  | nil => intro L' h; cases L' with
    | nil => rfl
    | cons p e => cases h
  | cons p e ih => intro L' h; cases L' with
    | nil => cases h
    | cons p' e' =>
      injection h with h1 h2 h3 h4
      subst h1
      cases ih p' (eq_of_heq h3)
      have h5 : (Sum.inr e : Step Q.V Q.H _ _) = Sum.inr e' := eq_of_heq h4
      cases h5; rfl

theorem size_iV {A B : Q.Ob} (X : Path Q.V A B) : (iV X).size = X.size :=
  (len_eq_size _).symm.trans (len_iV X)

theorem size_iH {A B : Q.Ob} (L : Path Q.H A B) : (iH L).size = L.size :=
  (len_eq_size _).symm.trans (len_iH L)

theorem src_sq {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) :
    (Free.cells Q.toSig).src (sqOf t h).cell = iH t.left ++ iV t.dom := by
  rw [(sqOf t h).src_cell, (sq_bd t h).1, (sq_bd t h).2.2.1]

theorem tgt_sq {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) :
    (Free.cells Q.toSig).tgt (sqOf t h).cell = iV t.cod ++ iH t.right := by
  rw [(sqOf t h).tgt_cell, (sq_bd t h).2.1, (sq_bd t h).2.2.2]

/-- Squares of terms with the same sides and the same cell are equal. -/
theorem sq_eq {A B C D : Q.Ob} {t t' : FreeSq.Term Q A B C D} {h h'} (e1 : t.dom = t'.dom)
    (e2 : t.cod = t'.cod) (e3 : t.left = t'.left) (e4 : t.right = t'.right)
    (ec : (sqOf t h).cell = (sqOf t' h').cell) : sqOf t h = sqOf t' h' := by
  have b := sq_bd t h
  have b' := sq_bd t' h'
  exact Square.ext' (b.1.trans (e1.trans b'.1.symm)) (b.2.1.trans (e2.trans b'.2.1.symm))
    (b.2.2.1.trans (e3.trans b'.2.2.1.symm)) (b.2.2.2.trans (e4.trans b'.2.2.2.symm)) ec

/-- Equal squares have equal sides. -/
theorem bd_sq {A B C D : Q.Ob} {t t' : FreeSq.Term Q A B C D} {h h'}
    (e : sqOf t h = sqOf t' h') :
    t.dom = t'.dom ∧ t.cod = t'.cod ∧ t.left = t'.left ∧ t.right = t'.right := by
  have b := sq_bd t h
  have b' := sq_bd t' h'
  rw [e] at b
  exact ⟨b.1.symm.trans b'.1, b.2.1.symm.trans b'.2.1, b.2.2.1.symm.trans b'.2.2.1,
    b.2.2.2.symm.trans b'.2.2.2⟩

theorem rat_lt_le {a b : Rat} (h1 : a < b) (h2 : b ≤ a) : False := by grind

theorem rat_lt_of_add {a b c : Rat} (h1 : 0 < b) (h2 : a + b ≤ c) : a < c := by grind

/-- Items with distinct one-letter labels and unit lengths. -/
def items (n : Nat) : List Item := (List.range n).map (fun i => ([i], 1))

theorem items_length (n : Nat) : (items n).length = n := by simp [items]

theorem good_items (n : Nat) : Good (items n) := by
  refine ⟨?_, ?_⟩
  · simp only [labels, items, List.map_map]
    exact List.Pairwise.map _ (fun i j h e => h (by simpa using e)) List.nodup_range
  · intro s hs r hr hp
    simp only [labels, items, List.map_map, List.mem_map, List.mem_range] at hs hr
    obtain ⟨i, -, rfl⟩ := hs
    obtain ⟨j, -, rfl⟩ := hr
    have := psuf_length hp
    simp at this

theorem pos_items (n : Nat) : Pos (items n) := by
  intro i hi
  simp only [items, List.mem_map] at hi
  obtain ⟨_, -, rfl⟩ := hi
  show (0 : Rat) < 1
  decide

/-- Two composites with the same square, cut at the same height on the left,
have the same parts. -/
theorem partH (hS : Scope Q.toSig) {A B C D C' D' E F : Q.Ob} (f : FreeSq.Term Q A B C D)
    (g : FreeSq.Term Q C D E F) (a : FreeSq.Term Q A B C' D') (b : FreeSq.Term Q C' D' E F)
    (hf : f.wf) (hg : g.wf) (ha : a.wf) (hb : b.wf) (e1 : f.cod = g.dom) (e2 : a.cod = b.dom)
    (hs : sqOf (.comp f g) ⟨hf, hg, e1⟩ = sqOf (.comp a b) ⟨ha, hb, e2⟩)
    (hk : b.left.size = g.left.size) :
    C = C' ∧ D = D' ∧ HEq (sqOf f hf) (sqOf a ha) ∧ HEq (sqOf g hg) (sqOf b hb) := by
  obtain ⟨hdom, hcod, hleft, hright⟩ := bd_sq hs
  simp only [FreeSq.Term.dom, FreeSq.Term.cod, FreeSq.Term.left, FreeSq.Term.right] at hdom hcod hleft hright
  obtain ⟨hC, hl1, hl2⟩ := Path.append_inj _ _ _ _ hleft hk.symm
  subst hC
  have hgl := eq_of_heq hl1
  have hfl := eq_of_heq hl2
  have hfl' : a.left.size = f.left.size := by rw [hfl]
  -- the standard items
  let n := g.left.size + f.left.size
  let st := items (n + f.dom.size)
  have hst : st.length = n + f.dom.size := items_length _
  have hL : (st.take n).length = (FreeSq.Term.comp f g).left.size := by
    simp [FreeSq.Term.left, n, hst]
  have hX : (st.drop n).length = (FreeSq.Term.comp f g).dom.size := by
    simp [FreeSq.Term.dom, hst]
  have hL' : (st.take n).length = (FreeSq.Term.comp a b).left.size := by
    rw [hL]; simp [FreeSq.Term.left, hk, hfl']
  have hX' : (st.drop n).length = (FreeSq.Term.comp a b).dom.size := by
    rw [hX]; simp [FreeSq.Term.dom, hdom]
  have hp : Pos (st.take n ++ st.drop n) := by rw [List.take_append_drop]; exact pos_items _
  have hgood : Good (st.take n ++ st.drop n) := by rw [List.take_append_drop]; exact good_items _
  have br1 := bridge hS (.comp f g) ⟨hf, hg, e1⟩ 0 0 _ _ hL hX
  have br2 := bridge hS (.comp a b) ⟨ha, hb, e2⟩ 0 0 _ _ hL' hX'
  rw [hs, br2] at br1
  have hev := (congrArg Prod.fst br1).symm
  have hout := (congrArg Prod.snd br1).symm
  simp only at hev hout
  have lt1 := geo_len (.comp f g) ⟨hf, hg, e1⟩ 0 0 _ _ hL hX
  have lt2 := geo_len (.comp a b) ⟨ha, hb, e2⟩ 0 0 _ _ hL' hX'
  obtain ⟨-, hR⟩ := List.append_inj hout (by rw [lt1.1, lt2.1]; simp [FreeSq.Term.cod, hcod])
  -- the parts and their items
  let k := g.left.size
  let sL := st.take n
  let sX := st.drop n
  have l1 : (sL.take k).length = g.left.size := by simp [sL, k, n, hst]
  have l2 : (sL.drop k).length = f.left.size := by simp [sL, k, n, hst]
  have l1' : (sL.take k).length = b.left.size := l1.trans hk.symm
  have l2' : (sL.drop k).length = a.left.size := l2.trans hfl'.symm
  have pL := (pos_sub hp).1
  have pf : Pos (sL.drop k ++ sX) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact pos_drop pL _ i hi
    · exact (pos_sub hp).2 i hi
  have hXa : sX.length = a.dom.size := hX.trans (by simp [FreeSq.Term.dom, hdom])
  have ff := geo_facts hS f hf 0 (0 + tot (sL.take k)) _ sX l2 hX pf
  have fa := geo_facts hS a ha 0 (0 + tot (sL.take k)) _ sX l2' hXa pf
  have lf := geo_len f hf 0 (0 + tot (sL.take k)) _ sX l2 hX
  have la := geo_len a ha 0 (0 + tot (sL.take k)) _ sX l2' hXa
  have pg : Pos (sL.take k ++ (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact pos_take pL _ i hi
    · exact ff.1 i hi
  have pb : Pos (sL.take k ++ (geo a 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact pos_take pL _ i hi
    · exact fa.1 i hi
  have lgx := lf.1.trans (congrArg Path.size e1)
  have lbx := la.1.trans (congrArg Path.size e2)
  have fg := geo_facts hS g hg 0 0 _ _ l1 lgx pg
  have fb := geo_facts hS b hb 0 0 _ _ l1' lbx pb
  have lg := geo_len g hg 0 0 _ _ l1 lgx
  have lb := geo_len b hb 0 0 _ _ l1' lbx
  -- the right sides are cut at the same place
  have hbl : b.left.size = k := hk
  have hve : ∀ e, ((geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).1 e ∨
      (geo g 0 0 (sL.take k) (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1).1 e) ↔
      ((geo a 0 (0 + tot (sL.take b.left.size)) (sL.drop b.left.size) sX).1 e ∨
      (geo b 0 0 (sL.take b.left.size)
        (geo a 0 (0 + tot (sL.take b.left.size)) (sL.drop b.left.size) sX).2.1).1 e) :=
    fun e => iff_of_eq (congrFun hev e)
  rw [hbl] at hve
  simp only [geo] at hR
  rw [hbl] at hR
  have hRs : g.right.size = b.right.size := by
    have pR : Pos ((geo g 0 0 (sL.take k) (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1).2.2 ++
        (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.2) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact fg.2.1 i hi
      · exact ff.2.1 i hi
    refine tot_take_inj pR (by simp [lg.2]) (by rw [hR, List.length_append, lb.2]; omega) ?_
    rw [List.take_left' lg.2, fg.2.2.2.1]
    conv => rhs; rw [hR]
    rw [List.take_left' lb.2, fb.2.2.2.1]
  obtain ⟨hD, hr1, hr2⟩ := Path.append_inj _ _ _ _ hright hRs
  subst hD
  have hgr := eq_of_heq hr1
  have hfr := eq_of_heq hr2
  -- the events below the cut are those of the lower parts
  have sep : ∀ {C1 D1 : Q.Ob} (u : FreeSq.Term Q A B C1 D1) (hu : u.wf)
      (lu : (sL.drop k).length = u.left.size) (xu : sX.length = u.dom.size) (e : Ev Q.toSig),
      (geo u 0 (0 + tot (sL.take k)) (sL.drop k) sX).1 e → 0 + tot (sL.take k) ≤ e.y :=
    fun u hu lu xu e he => (geo_facts hS u hu 0 _ _ sX lu xu pf).2.2.2.2 e he |>.2.2.2.1
  have sep' : ∀ {C1 D1 : Q.Ob} (u : FreeSq.Term Q C1 D1 E F) (hu : u.wf) (sY : List Item)
      (pu : Pos (sL.take k ++ sY)) (lu : (sL.take k).length = u.left.size)
      (xu : sY.length = u.dom.size) (e : Ev Q.toSig),
      (geo u 0 0 (sL.take k) sY).1 e → e.y < 0 + tot (sL.take k) := by
    intro C1 D1 u hu sY pu lu xu e he
    obtain ⟨-, hh, -, -, -, hy⟩ := (geo_facts hS u hu 0 0 _ sY lu xu pu).2.2.2.2 e he
    exact rat_lt_of_add hh hy
  have hF : (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).1 =
      (geo a 0 (0 + tot (sL.take k)) (sL.drop k) sX).1 := by
    funext e; apply propext; constructor
    · intro he
      have := sep f hf l2 hX e he
      rcases (hve e).1 (Or.inl he) with h' | h'
      · exact h'
      · exact (rat_lt_le (sep' b hb _ pb l1' lbx e h') this).elim
    · intro he
      have := sep a ha l2' hXa e he
      rcases (hve e).2 (Or.inl he) with h' | h'
      · exact h'
      · exact (rat_lt_le (sep' g hg _ pg l1 lgx e h') this).elim
  have hG : (geo g 0 0 (sL.take k) (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1).1 =
      (geo b 0 0 (sL.take k) (geo a 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1).1 := by
    funext e; apply propext; constructor
    · intro he
      have := sep' g hg _ pg l1 lgx e he
      rcases (hve e).1 (Or.inr he) with h' | h'
      · exact (rat_lt_le this (sep a ha l2' hXa e h')).elim
      · exact h'
    · intro he
      have := sep' b hb _ pb l1' lbx e he
      rcases (hve e).2 (Or.inr he) with h' | h'
      · exact (rat_lt_le this (sep f hf l2 hX e h')).elim
      · exact h'
  -- the lower parts
  have gd : Good (sL.take k ++ (sL.drop k ++ sX)) := by
    rw [← List.append_assoc, List.take_append_drop]; exact hgood
  have cf : (sqOf f hf).cell = (sqOf a ha).cell := by
    refine faithful hS 0 (0 + tot (sL.take k)) _ _ (by rw [src_sq, src_sq, hfl, hdom])
      (sL.drop k ++ sX) (by rw [len_src, List.length_append, l2, hX]; rfl) (good_right gd) ?_
    rw [bridge hS f hf _ _ _ _ l2 hX, bridge hS a ha _ _ _ _ l2' hXa]
    exact hF
  have hout2 := bridge hS f hf 0 (0 + tot (sL.take k)) _ _ l2 hX
  rw [cf, bridge hS a ha _ _ _ _ l2' hXa] at hout2
  have hBF := (List.append_inj' (congrArg Prod.snd hout2).symm (by rw [lf.2, la.2, hfr])).1
  have hfc : f.cod = a.cod := by
    have ht := congrArg (Free.cells Q.toSig).tgt cf
    rw [tgt_sq, tgt_sq] at ht
    have hs' : (iV f.cod).size = (iV a.cod).size := by
      rw [size_iV, size_iV, ← lf.1, ← la.1, hBF]
    exact iV_inj _ _ (eq_of_heq (Path.append_inj _ _ _ _ ht hs').2.1)
  have sqf : sqOf f hf = sqOf a ha := sq_eq hdom hfc hfl hfr cf
  -- the upper parts
  have gd2 : Good (sL.take k ++ (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1) := by
    have := goodC hS 0 (0 + tot (sL.take k)) (sqOf f hf).cell (sL.take k) (sL.drop k ++ sX) []
      (by rw [len_src, List.length_append, l2, hX]; rfl) (by simpa using gd)
    rw [bridge hS f hf _ _ _ _ l2 hX] at this
    exact good_left (T := (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.2) (by simpa using this)
  have cg : (sqOf g hg).cell = (sqOf b hb).cell := by
    refine faithful hS 0 0 _ _ (by rw [src_sq, src_sq, hgl, ← e1, hfc, e2])
      (sL.take k ++ (geo f 0 (0 + tot (sL.take k)) (sL.drop k) sX).2.1)
      (by rw [len_src, List.length_append, l1, lgx]) gd2 ?_
    rw [bridge hS g hg _ _ _ _ l1 lgx, hBF, bridge hS b hb _ _ _ _ l1' lbx]
    exact congrArg (fun F => F) (hBF ▸ hG)
  have sqg : sqOf g hg = sqOf b hb := sq_eq (e1.symm.trans (hfc.trans e2)) hcod hgl hgr cg
  exact ⟨rfl, rfl, heq_of_eq sqf, heq_of_eq sqg⟩

/-- Two tensors with the same square, cut at the same place on the top, have
the same parts. -/
theorem partV (hS : Scope Q.toSig) {A B B' C D E E' F : Q.Ob} (f : FreeSq.Term Q A B D E)
    (g : FreeSq.Term Q B C E F) (a : FreeSq.Term Q A B' D E') (b : FreeSq.Term Q B' C E' F)
    (hf : f.wf) (hg : g.wf) (ha : a.wf) (hb : b.wf) (e1 : f.right = g.left) (e2 : a.right = b.left)
    (hs : sqOf (.tensor f g) ⟨hf, hg, e1⟩ = sqOf (.tensor a b) ⟨ha, hb, e2⟩)
    (hk : a.dom.size = f.dom.size) :
    B = B' ∧ E = E' ∧ HEq (sqOf f hf) (sqOf a ha) ∧ HEq (sqOf g hg) (sqOf b hb) := by
  obtain ⟨hdom, hcod, hleft, hright⟩ := bd_sq hs
  simp only [FreeSq.Term.dom, FreeSq.Term.cod, FreeSq.Term.left, FreeSq.Term.right] at hdom hcod hleft hright
  obtain ⟨hB, hd1, hd2⟩ := Path.append_inj _ _ _ _ hdom hk.symm
  subst hB
  have hfd := eq_of_heq hd1
  have hgd := eq_of_heq hd2
  -- the standard items
  let n := f.left.size
  let st := items (n + (f.dom.size + g.dom.size))
  have hst : st.length = n + (f.dom.size + g.dom.size) := items_length _
  have hL : (st.take n).length = (FreeSq.Term.tensor f g).left.size := by
    simp [FreeSq.Term.left, n, hst]
  have hX : (st.drop n).length = (FreeSq.Term.tensor f g).dom.size := by
    simp [FreeSq.Term.dom, hst]
  have hL' : (st.take n).length = (FreeSq.Term.tensor a b).left.size := by
    rw [hL]; simp [FreeSq.Term.left, hleft]
  have hX' : (st.drop n).length = (FreeSq.Term.tensor a b).dom.size := by
    rw [hX]; simp [FreeSq.Term.dom, hfd, hgd]
  have hp : Pos (st.take n ++ st.drop n) := by rw [List.take_append_drop]; exact pos_items _
  have hgood : Good (st.take n ++ st.drop n) := by rw [List.take_append_drop]; exact good_items _
  have br1 := bridge hS (.tensor f g) ⟨hf, hg, e1⟩ 0 0 _ _ hL hX
  have br2 := bridge hS (.tensor a b) ⟨ha, hb, e2⟩ 0 0 _ _ hL' hX'
  rw [hs, br2] at br1
  have hev := (congrArg Prod.fst br1).symm
  have hout := (congrArg Prod.snd br1).symm
  simp only at hev hout
  have lt1 := geo_len (.tensor f g) ⟨hf, hg, e1⟩ 0 0 _ _ hL hX
  have lt2 := geo_len (.tensor a b) ⟨ha, hb, e2⟩ 0 0 _ _ hL' hX'
  obtain ⟨hBot, -⟩ := List.append_inj' hout (by rw [lt1.2, lt2.2]; simp [FreeSq.Term.right, hright])
  -- the parts and their items
  let k := f.dom.size
  let sL := st.take n
  let sX := st.drop n
  have l1 : (sX.take k).length = f.dom.size := by simp [sX, k, n, hst]
  have l2 : (sX.drop k).length = g.dom.size := by simp [sX, k, n, hst]; omega
  have l1' : (sX.take k).length = a.dom.size := l1.trans hk.symm
  have l2' : (sX.drop k).length = b.dom.size := l2.trans (by rw [hgd])
  have hLa : sL.length = a.left.size := hL.trans (by simp [FreeSq.Term.left, hleft])
  have pX := (pos_sub hp).2
  have pf : Pos (sL ++ sX.take k) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact (pos_sub hp).1 i hi
    · exact pos_take pX _ i hi
  have ff := geo_facts hS f hf 0 0 sL _ hL l1 pf
  have fa := geo_facts hS a ha 0 0 sL _ hLa l1' pf
  have lf := geo_len f hf 0 0 sL _ hL l1
  have la := geo_len a ha 0 0 sL _ hLa l1'
  have hbl : a.dom.size = k := hk
  have hve : ∀ e, ((geo f 0 0 sL (sX.take k)).1 e ∨
      (geo g (0 + tot (geo f 0 0 sL (sX.take k)).2.1) 0 (geo f 0 0 sL (sX.take k)).2.2
        (sX.drop k)).1 e) ↔
      ((geo a 0 0 sL (sX.take a.dom.size)).1 e ∨
      (geo b (0 + tot (geo a 0 0 sL (sX.take a.dom.size)).2.1) 0
        (geo a 0 0 sL (sX.take a.dom.size)).2.2 (sX.drop a.dom.size)).1 e) :=
    fun e => iff_of_eq (congrFun hev e)
  rw [hbl] at hve
  simp only [geo] at hBot
  rw [hbl] at hBot
  -- the bottoms are cut at the same place
  have hCs : f.cod.size = a.cod.size := by
    have pB : Pos ((geo f 0 0 sL (sX.take k)).2.1 ++ (geo g (0 + tot (geo f 0 0 sL (sX.take k)).2.1) 0
        (geo f 0 0 sL (sX.take k)).2.2 (sX.drop k)).2.1) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact ff.1 i hi
      · have lgl := lf.2.trans (congrArg Path.size e1)
        have pg : Pos ((geo f 0 0 sL (sX.take k)).2.2 ++ sX.drop k) := fun j hj => by
          rcases List.mem_append.1 hj with hj | hj
          · exact ff.2.1 j hj
          · exact pos_drop pX _ j hj
        exact (geo_facts hS g hg _ 0 _ _ lgl l2 pg).1 i hi
    refine tot_take_inj pB (by simp [lf.1]) (by rw [hBot, List.length_append, la.1]; omega) ?_
    conv => rhs; rw [hBot]
    rw [List.take_left' lf.1, List.take_left' la.1, ff.2.2.1, fa.2.2.1]
  obtain ⟨hE, hc1, hc2⟩ := Path.append_inj _ _ _ _ hcod hCs
  subst hE
  have hfc := eq_of_heq hc1
  have hgc := eq_of_heq hc2
  rw [ff.2.2.1, fa.2.2.1] at hve
  -- the events left of the cut are those of the left parts
  have sep : ∀ {E1 : Q.Ob} (u : FreeSq.Term Q A B D E1) (hu : u.wf)
      (lu : sL.length = u.left.size) (xu : (sX.take k).length = u.dom.size) (e : Ev Q.toSig),
      (geo u 0 0 sL (sX.take k)).1 e → e.x < 0 + tot (sX.take k) := by
    intro E1 u hu lu xu e he
    obtain ⟨hw, -, -, -, hx, -⟩ := (geo_facts hS u hu 0 0 _ _ lu xu pf).2.2.2.2 e he
    exact rat_lt_of_add hw hx
  have sep' : ∀ {E1 : Q.Ob} (u : FreeSq.Term Q B C E1 F) (hu : u.wf) (sY : List Item)
      (pu : Pos (sY ++ sX.drop k)) (lu : sY.length = u.left.size)
      (xu : (sX.drop k).length = u.dom.size) (e : Ev Q.toSig),
      (geo u (0 + tot (sX.take k)) 0 sY (sX.drop k)).1 e → 0 + tot (sX.take k) ≤ e.x :=
    fun u hu sY pu lu xu e he => (geo_facts hS u hu _ 0 sY _ lu xu pu).2.2.2.2 e he |>.2.2.1
  have pg : Pos ((geo f 0 0 sL (sX.take k)).2.2 ++ sX.drop k) := fun j hj => by
    rcases List.mem_append.1 hj with hj | hj
    · exact ff.2.1 j hj
    · exact pos_drop pX _ j hj
  have pb : Pos ((geo a 0 0 sL (sX.take k)).2.2 ++ sX.drop k) := fun j hj => by
    rcases List.mem_append.1 hj with hj | hj
    · exact fa.2.1 j hj
    · exact pos_drop pX _ j hj
  have lgl := lf.2.trans (congrArg Path.size e1)
  have lbl := la.2.trans (congrArg Path.size e2)
  have hF : (geo f 0 0 sL (sX.take k)).1 = (geo a 0 0 sL (sX.take k)).1 := by
    funext e; apply propext; constructor
    · intro he
      have := sep f hf hL l1 e he
      rcases (hve e).1 (Or.inl he) with h' | h'
      · exact h'
      · exact (rat_lt_le this (sep' b hb _ pb lbl l2' e h')).elim
    · intro he
      have := sep a ha hLa l1' e he
      rcases (hve e).2 (Or.inl he) with h' | h'
      · exact h'
      · exact (rat_lt_le this (sep' g hg _ pg lgl l2 e h')).elim
  have hG : (geo g (0 + tot (sX.take k)) 0 (geo f 0 0 sL (sX.take k)).2.2 (sX.drop k)).1 =
      (geo b (0 + tot (sX.take k)) 0 (geo a 0 0 sL (sX.take k)).2.2 (sX.drop k)).1 := by
    funext e; apply propext; constructor
    · intro he
      have := sep' g hg _ pg lgl l2 e he
      rcases (hve e).1 (Or.inr he) with h' | h'
      · exact (rat_lt_le (sep a ha hLa l1' e h') this).elim
      · exact h'
    · intro he
      have := sep' b hb _ pb lbl l2' e he
      rcases (hve e).2 (Or.inr he) with h' | h'
      · exact (rat_lt_le (sep f hf hL l1 e h') this).elim
      · exact h'
  -- the left parts
  have gd : Good (sL ++ sX.take k ++ sX.drop k) := by
    rw [List.append_assoc, List.take_append_drop]; exact hgood
  have cf : (sqOf f hf).cell = (sqOf a ha).cell := by
    refine faithful hS 0 0 _ _ (by rw [src_sq, src_sq, hleft, hfd])
      (sL ++ sX.take k) (by rw [len_src, List.length_append, hL, l1]; rfl) (good_left gd) ?_
    rw [bridge hS f hf _ _ _ _ hL l1, bridge hS a ha _ _ _ _ hLa l1']
    exact hF
  have hout2 := bridge hS f hf 0 0 _ _ hL l1
  rw [cf, bridge hS a ha _ _ _ _ hLa l1'] at hout2
  obtain ⟨hBF, hRF⟩ := List.append_inj (congrArg Prod.snd hout2).symm (by rw [lf.1, la.1, hfc])
  have hfr : f.right = a.right := by
    have ht := congrArg (Free.cells Q.toSig).tgt cf
    rw [tgt_sq, tgt_sq, hfc] at ht
    exact iH_inj _ _ (Path.append_left_cancel _ _ _ ht)
  have sqf : sqOf f hf = sqOf a ha := sq_eq hfd hfc hleft hfr cf
  -- the right parts
  have gd2 : Good ((geo f 0 0 sL (sX.take k)).2.2 ++ sX.drop k) := by
    have := goodC hS 0 0 (sqOf f hf).cell [] (sL ++ sX.take k) (sX.drop k)
      (by rw [len_src, List.length_append, hL, l1]; rfl) (by simpa using gd)
    rw [bridge hS f hf _ _ _ _ hL l1] at this
    exact good_right (P := (geo f 0 0 sL (sX.take k)).2.1) (by simpa using this)
  have cg : (sqOf g hg).cell = (sqOf b hb).cell := by
    refine faithful hS (0 + tot (sX.take k)) 0 _ _
      (by rw [src_sq, src_sq, ← e1, hfr, e2, hgd])
      ((geo f 0 0 sL (sX.take k)).2.2 ++ sX.drop k)
      (by rw [len_src, List.length_append, lgl, l2]) gd2 ?_
    rw [bridge hS g hg _ _ _ _ lgl l2, hRF, bridge hS b hb _ _ _ _ lbl l2']
    exact hRF ▸ hG
  have sqg : sqOf g hg = sqOf b hb :=
    sq_eq hgd hgc (e1.symm.trans (hfr.trans e2)) hright cg
  exact ⟨rfl, rfl, heq_of_eq sqf, heq_of_eq sqg⟩

/-! ## Injectivity -/

/-- Terms with the same square have the same picture. -/
theorem geo_eq (hS : Scope Q.toSig) {A B C D : Q.Ob} {t t' : FreeSq.Term Q A B C D} {h h'}
    (hs : sqOf t h = sqOf t' h') (x y : Rat) (sL sX : List Item) (hL : sL.length = t.left.size)
    (hX : sX.length = t.dom.size) : geo t x y sL sX = geo t' x y sL sX := by
  obtain ⟨hd, hc, hl, -⟩ := bd_sq hs
  have hL' : sL.length = t'.left.size := hL.trans (by rw [hl])
  have hX' : sX.length = t'.dom.size := hX.trans (by rw [hd])
  have b1 := bridge hS t h x y sL sX hL hX
  rw [hs, bridge hS t' h' x y sL sX hL' hX'] at b1
  have l1 := geo_len t h x y sL sX hL hX
  have l2 := geo_len t' h' x y sL sX hL' hX'
  obtain ⟨e1, e2⟩ := List.append_inj (congrArg Prod.snd b1).symm (by rw [l1.1, l2.1, hc])
  exact Prod.ext (congrArg Prod.fst b1).symm (Prod.ext e1 e2)

theorem sq_of_mk {A B C D : Q.Ob} {t t' : FreeSq.Term Q A B C D} {h h'}
    (e : FreeSq.mk t h = FreeSq.mk t' h') : sqOf t h = sqOf t' h' :=
  congrArg (Embedding.ι Q).sq e

/-- The line between the parts of `f >> g` crosses no box. -/
theorem cross_comp (hS : Scope Q.toSig) {A B C D E F : Q.Ob} (f : FreeSq.Term Q A B C D)
    (g : FreeSq.Term Q C D E F) (h : (FreeSq.Term.comp f g).wf) (x y : Rat) (sL sX : List Item)
    (hL : sL.length = (FreeSq.Term.comp f g).left.size)
    (hX : sX.length = (FreeSq.Term.comp f g).dom.size) (hp : Pos (sL ++ sX)) :
    ∀ e, (geo (.comp f g) x y sL sX).1 e → ¬ (e.y < y + tot (sL.take g.left.size) ∧
      y + tot (sL.take g.left.size) < e.y + e.h) := by
  simp only [FreeSq.Term.left, Path.size_append] at hL
  have hpL := (pos_sub hp).1
  have l1 : (sL.take g.left.size).length = g.left.size := by simp; omega
  have l2 : (sL.drop g.left.size).length = f.left.size := by simp; omega
  have pf : Pos (sL.drop g.left.size ++ sX) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact pos_drop hpL _ i hi
    · exact (pos_sub hp).2 i hi
  have ff := geo_facts hS f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX pf
  have lf := geo_len f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX
  have pg : Pos (sL.take g.left.size ++ (geo f x (y + tot (sL.take g.left.size))
      (sL.drop g.left.size) sX).2.1) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact pos_take hpL _ i hi
    · exact ff.1 i hi
  have fg := geo_facts hS g h.2.1 x y _ _ l1 (lf.1.trans (congrArg Path.size h.2.2)) pg
  rintro e (he | he) ⟨h1, h2⟩
  · exact rat_lt_le h1 (ff.2.2.2.2 e he).2.2.2.1
  · exact rat_lt_le h2 (fg.2.2.2.2 e he).2.2.2.2.2

/-- The line between the parts of `f @ g` crosses no box. -/
theorem cross_tensor (hS : Scope Q.toSig) {A B C D E F : Q.Ob} (f : FreeSq.Term Q A B D E)
    (g : FreeSq.Term Q B C E F) (h : (FreeSq.Term.tensor f g).wf) (x y : Rat) (sL sX : List Item)
    (hL : sL.length = (FreeSq.Term.tensor f g).left.size)
    (hX : sX.length = (FreeSq.Term.tensor f g).dom.size) (hp : Pos (sL ++ sX)) :
    ∀ e, (geo (.tensor f g) x y sL sX).1 e → ¬ (e.x < x + tot (sX.take f.dom.size) ∧
      x + tot (sX.take f.dom.size) < e.x + e.w) := by
  simp only [FreeSq.Term.dom, Path.size_append] at hX
  simp only [FreeSq.Term.left] at hL
  have hpX := (pos_sub hp).2
  have l1 : (sX.take f.dom.size).length = f.dom.size := by simp; omega
  have l2 : (sX.drop f.dom.size).length = g.dom.size := by simp; omega
  have pf : Pos (sL ++ sX.take f.dom.size) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact (pos_sub hp).1 i hi
    · exact pos_take hpX _ i hi
  have ff := geo_facts hS f h.1 x y sL _ hL l1 pf
  have lf := geo_len f h.1 x y sL _ hL l1
  have pg : Pos ((geo f x y sL (sX.take f.dom.size)).2.2 ++ sX.drop f.dom.size) := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact ff.2.1 i hi
    · exact pos_drop hpX _ i hi
  have fg := geo_facts hS g h.2.1 (x + tot (geo f x y sL (sX.take f.dom.size)).2.1) y _ _
    (lf.2.trans (congrArg Path.size h.2.2)) l2 pg
  rintro e (he | he) ⟨h1, h2⟩
  · exact rat_lt_le h2 (ff.2.2.2.2 e he).2.2.2.2.1
  · have := (fg.2.2.2.2 e he).2.2.1
    rw [ff.2.2.1] at this
    exact rat_lt_le h1 this

/-- Standard items for a term. -/
abbrev sLof {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) : List Item :=
  (items (t.left.size + t.dom.size)).take t.left.size

abbrev sXof {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) : List Item :=
  (items (t.left.size + t.dom.size)).drop t.left.size

theorem sLof_len {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) : (sLof t).length = t.left.size := by
  simp [items_length]

theorem sXof_len {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) : (sXof t).length = t.dom.size := by
  simp [items_length]

theorem pos_of {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) : Pos (sLof t ++ sXof t) := by
  rw [List.take_append_drop]; exact pos_items _

theorem gen_inj (hS : Scope Q.toSig) {A B C D : Q.Ob} (b b' : Q.Sq A B C D)
    (hs : sqOf (.gen b) trivial = sqOf (.gen b') trivial) : b = b' := by
  have := congrFun (congrArg Prod.fst (geo_eq hS hs 0 0 _ _ (sLof_len (.gen b))
    (sXof_len (.gen b)))) (mkEv (S := Q.toSig) ⟨_, _, b⟩ 0 0 (sLof (.gen b) ++ sXof (.gen b)))
  simp only [geo, true_iff, eq_iff_iff] at this
  have h2 := congrArg Ev.box this
  simp only [mkEv, Sigma.mk.injEq, heq_eq_eq, true_and] at h2
  exact h2

theorem gen_ne (hS : Scope Q.toSig) {A B C D : Q.Ob} (b : Q.Sq A B C D)
    (t : FreeSq.Term Q A B C D) (h : t.wf) (ht : ∀ e, ¬ (geo t 0 0 (sLof (.gen b)) (sXof (.gen b))).1 e)
    (hs : sqOf (.gen b) trivial = sqOf t h) : False := by
  have := congrFun (congrArg Prod.fst (geo_eq hS hs 0 0 _ _ (sLof_len (.gen b))
    (sXof_len (.gen b)))) (mkEv (S := Q.toSig) ⟨_, _, b⟩ 0 0 (sLof (.gen b) ++ sXof (.gen b)))
  simp only [geo, true_iff, eq_iff_iff] at this
  exact ht _ this

/-- Two boxes or identities with the same square are equal. -/
theorem base_base (hS : Scope Q.toSig) {A B C D : Q.Ob} (t t' : FreeSq.Term Q A B C D) (h h')
    (ht : Base t) (ht' : Base t') (hs : sqOf t h = sqOf t' h') :
    FreeSq.mk t h = FreeSq.mk t' h' := by
  have bd := bd_sq hs
  cases t with
  | comp => exact ht.elim
  | tensor => exact ht.elim
  | gen b =>
    cases t' with
    | gen b' => cases gen_inj hS b b' hs; rfl
    | id X => exact (gen_ne hS b _ h' (fun _ e => e) hs).elim
    | unit L => exact (gen_ne hS b _ h' (fun _ e => e) hs).elim
    | comp => exact ht'.elim
    | tensor => exact ht'.elim
  | id X =>
    cases t' with
    | gen b' => exact (gen_ne hS b' _ h (fun _ e => e) hs.symm).elim
    | id X' => cases (show X = X' from bd.1); rfl
    | unit L =>
      have e1 : X = .nil _ := bd.1
      have e2 : Path.nil _ = L := bd.2.2.1
      subst e1 e2
      exact FreeSq.sound (.unit_identity _)
    | comp => exact ht'.elim
    | tensor => exact ht'.elim
  | unit L =>
    cases t' with
    | gen b' => exact (gen_ne hS b' _ h (fun _ e => e) hs.symm).elim
    | id X =>
      have e1 : Path.nil _ = X := bd.1
      have e2 : L = .nil _ := bd.2.2.1
      subst e1 e2
      exact (FreeSq.sound (.unit_identity _)).symm
    | unit L' => cases (show L = L' from bd.2.2.1); rfl
    | comp => exact ht'.elim
    | tensor => exact ht'.elim

/-- A term with the square of a box or an identity is that box or identity. -/
theorem inj_base (hS : Scope Q.toSig) : ∀ {A B C D : Q.Ob} (t' : FreeSq.Term Q A B C D) (h')
    (t : FreeSq.Term Q A B C D) (h), Base t → sqOf t h = sqOf t' h' →
    FreeSq.mk t h = FreeSq.mk t' h' := by
  intro A B C D t'
  induction t' with
  | gen b => intro h' t h ht hs; exact base_base hS t _ h h' ht trivial hs
  | id X => intro h' t h ht hs; exact base_base hS t _ h h' ht trivial hs
  | unit L => intro h' t h ht hs; exact base_base hS t _ h h' ht trivial hs
  | comp a b iha ihb =>
    intro h' t h ht hs
    obtain ⟨hd, -, hl, -⟩ := bd_sq hs
    have hL : (sLof t).length = (FreeSq.Term.comp a b).left.size := (sLof_len t).trans (by rw [hl])
    have hX : (sXof t).length = (FreeSq.Term.comp a b).dom.size := (sXof_len t).trans (by rw [hd])
    have hc := cross_comp hS a b h' 0 0 _ _ hL hX (pos_of t)
    rw [← geo_eq hS hs 0 0 _ _ (sLof_len t) (sXof_len t)] at hc
    obtain ⟨_, _, f, g, hf, hg, hfg, heq, hk, -, hb⟩ := cutH hS t h 0 0 _ _ (sLof_len t)
      (sXof_len t) (pos_of t) b.left.size
      (by rw [hl]; simp [FreeSq.Term.left]) hc
    obtain ⟨rfl, rfl, e1, e2⟩ := partH hS f g a b hf hg h'.1 h'.2.1 hfg h'.2.2
      ((sq_of_mk heq).symm.trans hs) hk.symm
    refine heq.trans (mk_comp_congr (iha h'.1 f hf (hb ht).1 (eq_of_heq e1))
      (ihb h'.2.1 g hg (hb ht).2 (eq_of_heq e2)) hfg h'.2.2)
  | tensor a b iha ihb =>
    intro h' t h ht hs
    obtain ⟨hd, -, hl, -⟩ := bd_sq hs
    have hL : (sLof t).length = (FreeSq.Term.tensor a b).left.size := (sLof_len t).trans (by rw [hl])
    have hX : (sXof t).length = (FreeSq.Term.tensor a b).dom.size := (sXof_len t).trans (by rw [hd])
    have hc := cross_tensor hS a b h' 0 0 _ _ hL hX (pos_of t)
    rw [← geo_eq hS hs 0 0 _ _ (sLof_len t) (sXof_len t)] at hc
    obtain ⟨_, _, f, g, hf, hg, hfg, heq, hk, -, hb⟩ := cutV hS t h 0 0 _ _ (sLof_len t)
      (sXof_len t) (pos_of t) a.dom.size
      (by rw [hd]; simp [FreeSq.Term.dom]) hc
    obtain ⟨rfl, rfl, e1, e2⟩ := partV hS f g a b hf hg h'.1 h'.2.1 hfg h'.2.2
      ((sq_of_mk heq).symm.trans hs) hk.symm
    refine heq.trans (mk_tensor_congr (iha h'.1 f hf (hb ht).1 (eq_of_heq e1))
      (ihb h'.2.1 g hg (hb ht).2 (eq_of_heq e2)) hfg h'.2.2)

/-- Terms with the same square are equal up to the laws. -/
theorem inj (hS : Scope Q.toSig) : ∀ {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h)
    (t' : FreeSq.Term Q A B C D) (h'), sqOf t h = sqOf t' h' → FreeSq.mk t h = FreeSq.mk t' h' := by
  intro A B C D t
  induction t with
  | gen b => intro h t' h' hs; exact inj_base hS t' h' _ h trivial hs
  | id X => intro h t' h' hs; exact inj_base hS t' h' _ h trivial hs
  | unit L => intro h t' h' hs; exact inj_base hS t' h' _ h trivial hs
  | comp f g ihf ihg =>
    intro h t' h' hs
    obtain ⟨hd, -, hl, -⟩ := bd_sq hs
    have hc := cross_comp hS f g h 0 0 _ _ (sLof_len _) (sXof_len _) (pos_of _)
    rw [geo_eq hS hs 0 0 _ _ (sLof_len _) (sXof_len _)] at hc
    obtain ⟨_, _, a, b, ha, hb, hab, heq, hk, -⟩ := cutH hS t' h' 0 0 _ _
      ((sLof_len _).trans (by rw [hl])) ((sXof_len _).trans (by rw [hd])) (pos_of _) g.left.size
      (by rw [← hl]; simp [FreeSq.Term.left]) hc
    obtain ⟨rfl, rfl, e1, e2⟩ := partH hS f g a b h.1 h.2.1 ha hb h.2.2 hab
      (hs.trans (sq_of_mk heq)) hk
    exact (mk_comp_congr (ihf h.1 a ha (eq_of_heq e1)) (ihg h.2.1 b hb (eq_of_heq e2))
      h.2.2 hab).trans heq.symm
  | tensor f g ihf ihg =>
    intro h t' h' hs
    obtain ⟨hd, -, hl, -⟩ := bd_sq hs
    have hc := cross_tensor hS f g h 0 0 _ _ (sLof_len _) (sXof_len _) (pos_of _)
    rw [geo_eq hS hs 0 0 _ _ (sLof_len _) (sXof_len _)] at hc
    obtain ⟨_, _, a, b, ha, hb, hab, heq, hk, -⟩ := cutV hS t' h' 0 0 _ _
      ((sLof_len _).trans (by rw [hl])) ((sXof_len _).trans (by rw [hd])) (pos_of _) f.dom.size
      (by rw [← hd]; simp [FreeSq.Term.dom]) hc
    obtain ⟨rfl, rfl, e1, e2⟩ := partV hS f g a b h.1 h.2.1 ha hb h.2.2 hab
      (hs.trans (sq_of_mk heq)) hk
    exact (mk_tensor_congr (ihf h.1 a ha (eq_of_heq e1)) (ihg h.2.1 b hb (eq_of_heq e2))
      h.2.2 hab).trans heq.symm

/-! ## The full-cut test -/

/-- A term whose picture has no box passes its items through. -/
theorem geo_flat : ∀ {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D), t.wf → ∀ (x y : Rat)
    (sL sX : List Item), sL.length = t.left.size → sX.length = t.dom.size →
    (∀ e, ¬ (geo t x y sL sX).1 e) → (geo t x y sL sX).2 = (sX, sL) := by
  intro A B C D t
  induction t with
  | gen b => intro _ x y sL sX _ _ hn; exact (hn _ rfl).elim
  | id X => intro _ _ _ _ _ _ _ _; rfl
  | unit L => intro _ _ _ _ _ _ _ _; rfl
  | comp f g ihf ihg =>
    intro h x y sL sX hL hX hn
    simp only [FreeSq.Term.left, Path.size_append] at hL
    have ef := ihf h.1 x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX
      (by simp; omega) hX (fun e he => hn e (Or.inl he))
    have hn' : ∀ e, ¬ (geo g x y (sL.take g.left.size) sX).1 e := by
      intro e he; apply hn e; right; show (geo g x y _ _).1 e; rw [congrArg Prod.fst ef]; exact he
    have lf := (geo_len f h.1 x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX
      (by simp; omega) hX).1
    rw [congrArg Prod.fst ef] at lf
    have eg := ihg h.2.1 x y (sL.take g.left.size) sX (by simp; omega)
      (lf.trans (congrArg Path.size h.2.2)) hn'
    show ((geo g x y (sL.take g.left.size) (geo f x _ _ sX).2.1).2.1,
      (geo g x y (sL.take g.left.size) (geo f x _ _ sX).2.1).2.2 ++ (geo f x _ _ sX).2.2) = _
    rw [congrArg Prod.fst ef, congrArg Prod.snd ef, congrArg Prod.fst eg, congrArg Prod.snd eg,
      List.take_append_drop]
  | tensor f g ihf ihg =>
    intro h x y sL sX hL hX hn
    simp only [FreeSq.Term.dom, Path.size_append] at hX
    have ef := ihf h.1 x y sL (sX.take f.dom.size) hL (by simp; omega)
      (fun e he => hn e (Or.inl he))
    have hn' : ∀ e, ¬ (geo g (x + tot (sX.take f.dom.size)) y sL (sX.drop f.dom.size)).1 e := by
      intro e he; apply hn e; right
      show (geo g _ y _ _).1 e; rw [congrArg Prod.fst ef, congrArg Prod.snd ef]; exact he
    have lf := (geo_len f h.1 x y sL (sX.take f.dom.size) hL (by simp; omega)).2
    rw [congrArg Prod.snd ef] at lf
    have eg := ihg h.2.1 _ y sL (sX.drop f.dom.size)
      (lf.trans (congrArg Path.size h.2.2)) (by simp; omega) hn'
    show ((geo f x y sL _).2.1 ++ (geo g _ y (geo f x y sL _).2.2 _).2.1,
      (geo g _ y (geo f x y sL _).2.2 _).2.2) = _
    rw [congrArg Prod.fst ef, congrArg Prod.snd ef, congrArg Prod.fst eg, congrArg Prod.snd eg,
      List.take_append_drop]

/-- A horizontal full cut at the `k`-th vertex of the left side, with a box on
each side. -/
def CutH {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (x y : Rat) (sL sX : List Item)
    (k : Nat) : Prop :=
  k ≤ t.left.size ∧
    (∀ e, (geo t x y sL sX).1 e → ¬ (e.y < y + tot (sL.take k) ∧ y + tot (sL.take k) < e.y + e.h)) ∧
    (∃ e, (geo t x y sL sX).1 e ∧ e.y < y + tot (sL.take k)) ∧
    (∃ e, (geo t x y sL sX).1 e ∧ y + tot (sL.take k) ≤ e.y)

/-- A vertical full cut at the `k`-th vertex of the top, with a box on each
side. -/
def CutV {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (x y : Rat) (sL sX : List Item)
    (k : Nat) : Prop :=
  k ≤ t.dom.size ∧
    (∀ e, (geo t x y sL sX).1 e → ¬ (e.x < x + tot (sX.take k) ∧ x + tot (sX.take k) < e.x + e.w)) ∧
    (∃ e, (geo t x y sL sX).1 e ∧ e.x < x + tot (sX.take k)) ∧
    (∃ e, (geo t x y sL sX).1 e ∧ x + tot (sX.take k) ≤ e.x)

/-- A picture with two boxes has a full cut with a box on each side. -/
theorem cut_exists (hS : Scope Q.toSig) : ∀ {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D), t.wf →
    ∀ (x y : Rat) (sL sX : List Item), sL.length = t.left.size → sX.length = t.dom.size →
    Pos (sL ++ sX) → ∀ e1 e2, (geo t x y sL sX).1 e1 → (geo t x y sL sX).1 e2 → e1 ≠ e2 →
    ∃ k, CutH t x y sL sX k ∨ CutV t x y sL sX k := by
  intro A B C D t
  induction t with
  | gen b => intro _ _ _ _ _ _ _ _ e1 e2 h1 h2 hne; exact (hne (h1.trans h2.symm)).elim
  | id X => intro _ _ _ _ _ _ _ _ _ _ h1; exact h1.elim
  | unit L => intro _ _ _ _ _ _ _ _ _ _ h1; exact h1.elim
  | comp f g ihf ihg =>
    intro h x y sL sX hL hX hp e1 e2 h1 h2 hne
    simp only [FreeSq.Term.left, Path.size_append] at hL
    have hpL := (pos_sub hp).1
    have l1 : (sL.take g.left.size).length = g.left.size := by simp; omega
    have l2 : (sL.drop g.left.size).length = f.left.size := by simp; omega
    have pf : Pos (sL.drop g.left.size ++ sX) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact pos_drop hpL _ i hi
      · exact (pos_sub hp).2 i hi
    have ff := geo_facts hS f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX pf
    have lf := geo_len f h.1 x (y + tot (sL.take g.left.size)) _ sX l2 hX
    have pg : Pos (sL.take g.left.size ++ (geo f x (y + tot (sL.take g.left.size))
        (sL.drop g.left.size) sX).2.1) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact pos_take hpL _ i hi
      · exact ff.1 i hi
    have lgx := lf.1.trans (congrArg Path.size h.2.2)
    have fg := geo_facts hS g h.2.1 x y _ _ l1 lgx pg
    have hc := cross_comp hS f g h x y sL sX (by simp [FreeSq.Term.left]; omega) hX hp
    by_cases nf : ∃ e, (geo f x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX).1 e
    · by_cases ng : ∃ e, (geo g x y (sL.take g.left.size) (geo f x (y + tot (sL.take g.left.size))
          (sL.drop g.left.size) sX).2.1).1 e
      · -- the line between `f` and `g`
        obtain ⟨ef, hef⟩ := nf
        obtain ⟨eg, heg⟩ := ng
        refine ⟨g.left.size, Or.inl ⟨by simp [FreeSq.Term.left], hc, ⟨eg, Or.inr heg, ?_⟩,
          ⟨ef, Or.inl hef, (ff.2.2.2.2 ef hef).2.2.2.1⟩⟩⟩
        obtain ⟨-, hh, -, -, -, hy⟩ := fg.2.2.2.2 eg heg
        exact rat_lt_of_add hh hy
      · -- every box is in `f`
        have only : ∀ e, (geo (.comp f g) x y sL sX).1 e →
            (geo f x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX).1 e := by
          rintro e (he | he)
          · exact he
          · exact (ng ⟨e, he⟩).elim
        obtain ⟨k, hk | hk⟩ := ihf h.1 x _ _ sX l2 hX pf e1 e2 (only e1 h1) (only e2 h2) hne
        · have e3 : y + tot (sL.take (g.left.size + k)) = y + tot (sL.take g.left.size) +
              tot ((sL.drop g.left.size).take k) := by
            rw [List.take_add, tot_append, Rat.add_assoc]
          obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
          refine ⟨g.left.size + k, Or.inl ⟨by simp [FreeSq.Term.left]; omega, ?_, ⟨a1, Or.inl ha1, ?_⟩,
            ⟨b1, Or.inl hb1, ?_⟩⟩⟩
          · intro e he; rw [e3]; exact hk2 e (only e he)
          · rw [e3]; exact ha2
          · rw [e3]; exact hb2
        · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
          exact ⟨k, Or.inr ⟨hk1, fun e he => hk2 e (only e he), ⟨a1, Or.inl ha1, ha2⟩,
            ⟨b1, Or.inl hb1, hb2⟩⟩⟩
    · -- every box is in `g`, and `f` passes the top through
      have ef := geo_flat f h.1 x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX l2 hX
        (fun e he => nf ⟨e, he⟩)
      have hb : (geo f x (y + tot (sL.take g.left.size)) (sL.drop g.left.size) sX).2.1 = sX :=
        congrArg Prod.fst ef
      have only : ∀ e, (geo (.comp f g) x y sL sX).1 e →
          (geo g x y (sL.take g.left.size) sX).1 e := by
        rintro e (he | he)
        · exact (nf ⟨e, he⟩).elim
        · rw [← hb]; exact he
      have back : ∀ e, (geo g x y (sL.take g.left.size) sX).1 e →
          (geo (.comp f g) x y sL sX).1 e := by
        intro e he; right; show (geo g x y _ _).1 e; rw [hb]; exact he
      have lgx' : sX.length = g.dom.size := hb ▸ lgx
      have pg' : Pos (sL.take g.left.size ++ sX) := hb ▸ pg
      obtain ⟨k, hk | hk⟩ := ihg h.2.1 x y _ _ l1 lgx' pg' e1 e2 (only e1 h1) (only e2 h2) hne
      · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
        have e3 : (sL.take g.left.size).take k = sL.take k := by
          rw [List.take_take, Nat.min_eq_left hk1]
        rw [e3] at hk2 ha2 hb2
        refine ⟨k, Or.inl ⟨by simp [FreeSq.Term.left]; omega, fun e he => hk2 e (only e he),
          ⟨a1, back _ ha1, ha2⟩, ⟨b1, back _ hb1, hb2⟩⟩⟩
      · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
        have hX' := hX
        simp only [FreeSq.Term.dom] at hX'
        refine ⟨k, Or.inr ⟨by show k ≤ f.dom.size; omega, fun e he => hk2 e (only e he),
          ⟨a1, back _ ha1, ha2⟩, ⟨b1, back _ hb1, hb2⟩⟩⟩
  | tensor f g ihf ihg =>
    intro h x y sL sX hL hX hp e1 e2 h1 h2 hne
    simp only [FreeSq.Term.dom, Path.size_append] at hX
    simp only [FreeSq.Term.left] at hL
    have hpX := (pos_sub hp).2
    have l1 : (sX.take f.dom.size).length = f.dom.size := by simp; omega
    have l2 : (sX.drop f.dom.size).length = g.dom.size := by simp; omega
    have pf : Pos (sL ++ sX.take f.dom.size) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact (pos_sub hp).1 i hi
      · exact pos_take hpX _ i hi
    have ff := geo_facts hS f h.1 x y sL _ hL l1 pf
    have lf := geo_len f h.1 x y sL _ hL l1
    have lgl := lf.2.trans (congrArg Path.size h.2.2)
    have pg : Pos ((geo f x y sL (sX.take f.dom.size)).2.2 ++ sX.drop f.dom.size) := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact ff.2.1 i hi
      · exact pos_drop hpX _ i hi
    have fg := geo_facts hS g h.2.1 (x + tot (geo f x y sL (sX.take f.dom.size)).2.1) y _ _
      lgl l2 pg
    have hc := cross_tensor hS f g h x y sL sX hL (by simp [FreeSq.Term.dom]; omega) hp
    by_cases nf : ∃ e, (geo f x y sL (sX.take f.dom.size)).1 e
    · by_cases ng : ∃ e, (geo g (x + tot (geo f x y sL (sX.take f.dom.size)).2.1) y
          (geo f x y sL (sX.take f.dom.size)).2.2 (sX.drop f.dom.size)).1 e
      · -- the line between `f` and `g`
        obtain ⟨ef, hef⟩ := nf
        obtain ⟨eg, heg⟩ := ng
        refine ⟨f.dom.size, Or.inr ⟨by simp [FreeSq.Term.dom], hc, ⟨ef, Or.inl hef, ?_⟩,
          ⟨eg, Or.inr heg, ?_⟩⟩⟩
        · obtain ⟨hw, -, -, -, hx, -⟩ := ff.2.2.2.2 ef hef
          exact rat_lt_of_add hw hx
        · have := (fg.2.2.2.2 eg heg).2.2.1
          rw [ff.2.2.1] at this
          exact this
      · -- every box is in `f`
        have only : ∀ e, (geo (.tensor f g) x y sL sX).1 e →
            (geo f x y sL (sX.take f.dom.size)).1 e := by
          rintro e (he | he)
          · exact he
          · exact (ng ⟨e, he⟩).elim
        obtain ⟨k, hk | hk⟩ := ihf h.1 x y sL _ hL l1 pf e1 e2 (only e1 h1) (only e2 h2) hne
        · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
          exact ⟨k, Or.inl ⟨by simpa [FreeSq.Term.left] using hk1, fun e he => hk2 e (only e he),
            ⟨a1, Or.inl ha1, ha2⟩, ⟨b1, Or.inl hb1, hb2⟩⟩⟩
        · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
          have e3 : (sX.take f.dom.size).take k = sX.take k := by
            rw [List.take_take, Nat.min_eq_left hk1]
          rw [e3] at hk2 ha2 hb2
          exact ⟨k, Or.inr ⟨by simp [FreeSq.Term.dom]; omega, fun e he => hk2 e (only e he),
            ⟨a1, Or.inl ha1, ha2⟩, ⟨b1, Or.inl hb1, hb2⟩⟩⟩
    · -- every box is in `g`, and `f` passes the left side through
      have ef := geo_flat f h.1 x y sL (sX.take f.dom.size) hL l1 (fun e he => nf ⟨e, he⟩)
      have hb1' : (geo f x y sL (sX.take f.dom.size)).2.1 = sX.take f.dom.size := congrArg Prod.fst ef
      have hb2' : (geo f x y sL (sX.take f.dom.size)).2.2 = sL := congrArg Prod.snd ef
      have only : ∀ e, (geo (.tensor f g) x y sL sX).1 e →
          (geo g (x + tot (sX.take f.dom.size)) y sL (sX.drop f.dom.size)).1 e := by
        rintro e (he | he)
        · exact (nf ⟨e, he⟩).elim
        · have he' := he
          rw [hb1', hb2'] at he'
          exact he'
      have back : ∀ e, (geo g (x + tot (sX.take f.dom.size)) y sL (sX.drop f.dom.size)).1 e →
          (geo (.tensor f g) x y sL sX).1 e := by
        intro e he; right; show (geo g _ y _ _).1 e; rw [hb1', hb2']; exact he
      have lgl' : sL.length = g.left.size := hb2' ▸ lgl
      have pg' : Pos (sL ++ sX.drop f.dom.size) := hb2' ▸ pg
      obtain ⟨k, hk | hk⟩ := ihg h.2.1 _ y _ _ lgl' l2 pg' e1 e2 (only e1 h1) (only e2 h2) hne
      · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
        exact ⟨k, Or.inl ⟨by simp only [FreeSq.Term.left]; omega, fun e he => hk2 e (only e he),
          ⟨a1, back _ ha1, ha2⟩, ⟨b1, back _ hb1, hb2⟩⟩⟩
      · obtain ⟨hk1, hk2, ⟨a1, ha1, ha2⟩, ⟨b1, hb1, hb2⟩⟩ := hk
        have e3 : x + tot (sX.take (f.dom.size + k)) = x + tot (sX.take f.dom.size) +
            tot ((sX.drop f.dom.size).take k) := by
          rw [List.take_add, tot_append, Rat.add_assoc]
        refine ⟨f.dom.size + k, Or.inr ⟨by simp [FreeSq.Term.dom]; omega, ?_,
          ⟨a1, back _ ha1, ?_⟩, ⟨b1, back _ hb1, ?_⟩⟩⟩
        · intro e he; rw [e3]; exact hk2 e (only e he)
        · rw [e3]; exact ha2
        · rw [e3]; exact hb2

end Inject

variable (Q) in
/-- When every square of `Q` has an arrow above and below it and a proarrow on
each side, `Free_dbl Q` embeds in `U_dbl F_sig Q`. -/
theorem ι_injective (hQ : Inject.Full Q) {A B C D : Q.Ob} (s s' : (FreeSq.free Q).Sq A B C D)
    (e : (Embedding.ι Q).sq s = (Embedding.ι Q).sq s') : s = s' := by
  induction s using FreeSq.ind with
  | mk' t h =>
    induction s' using FreeSq.ind with
    | mk' t' h' => exact Inject.inj (Inject.scope hQ) t h t' h' e

end DisCoLean.Double
