import DisCoLean.Double.DoubleCategory

/-!
# The free staircase category on a double category

`FreeDbl.free D` is the left adjoint `F_dbl` to `StaircaseCat.dbl`. It keeps
the objects and the categories `V` and `H` of `D`. Its staircases form the
coproduct `Cat.coprod V H` of the two categories, with the same objects:
paths of arrows and proarrows where two neighbours of the same kind compose
and identities vanish. Its cells are the terms of a strict 2-category whose
generators are the squares of `D`, a square with sides `X`, `Y`, `L`, `R`
going from `L ≫ X` to `Y ≫ R`, up to the laws of a 2-category and the
identities, `>>` and `@` of `D`.

The adjunction is `transpose_lift` and `lift_transpose`: a strict double
functor `D → dbl C` and a morphism of staircase categories `free D → C`
determine each other.
-/

namespace DisCoLean.Double

universe u

namespace Cat

variable {O : Type u} (V H : Cat.{u, u} O)

/-- One step that merges two neighbours of the same kind or drops an identity. -/
inductive Red : ∀ {A B : O}, Path (Step V.Hom H.Hom) A B → Path (Step V.Hom H.Hom) A B → Prop
  | vcomp {A B C D E : O} (p : Path (Step V.Hom H.Hom) A B) (x : V.Hom B C) (y : V.Hom C D)
      (q : Path (Step V.Hom H.Hom) D E) :
      Red ((p ++ Path.cons (Path.single (E := Step V.Hom H.Hom) (Sum.inl x)) (Sum.inl y)) ++ q)
        ((p ++ Path.single (E := Step V.Hom H.Hom) (Sum.inl (x ≫ y))) ++ q)
  | hcomp {A B C D E : O} (p : Path (Step V.Hom H.Hom) A B) (x : H.Hom B C) (y : H.Hom C D)
      (q : Path (Step V.Hom H.Hom) D E) :
      Red ((p ++ Path.cons (Path.single (E := Step V.Hom H.Hom) (Sum.inr x)) (Sum.inr y)) ++ q)
        ((p ++ Path.single (E := Step V.Hom H.Hom) (Sum.inr (x ≫ y))) ++ q)
  | vid {A B C : O} (p : Path (Step V.Hom H.Hom) A B) (q : Path (Step V.Hom H.Hom) B C) :
      Red ((p ++ Path.single (E := Step V.Hom H.Hom) (Sum.inl (V.id B))) ++ q) (p ++ q)
  | hid {A B C : O} (p : Path (Step V.Hom H.Hom) A B) (q : Path (Step V.Hom H.Hom) B C) :
      Red ((p ++ Path.single (E := Step V.Hom H.Hom) (Sum.inr (H.id B))) ++ q) (p ++ q)

variable {V H}

theorem Red.append_right {A B C : O} {p p' : Path (Step V.Hom H.Hom) A B}
    (r : Red V H p p') (q : Path (Step V.Hom H.Hom) B C) : Red V H (p ++ q) (p' ++ q) := by
  cases r with
  | vcomp a x y b => rw [Path.append_assoc _ b, Path.append_assoc _ b]; exact .vcomp a x y _
  | hcomp a x y b => rw [Path.append_assoc _ b, Path.append_assoc _ b]; exact .hcomp a x y _
  | vid a b => rw [Path.append_assoc _ b, Path.append_assoc _ b]; exact .vid a _
  | hid a b => rw [Path.append_assoc _ b, Path.append_assoc _ b]; exact .hid a _

theorem Red.append_left {A B C : O} {p p' : Path (Step V.Hom H.Hom) B C}
    (q : Path (Step V.Hom H.Hom) A B) (r : Red V H p p') : Red V H (q ++ p) (q ++ p') := by
  cases r with
  | vcomp a x y b =>
    rw [← Path.append_assoc q, ← Path.append_assoc q, ← Path.append_assoc q,
      ← Path.append_assoc q]; exact .vcomp _ x y b
  | hcomp a x y b =>
    rw [← Path.append_assoc q, ← Path.append_assoc q, ← Path.append_assoc q,
      ← Path.append_assoc q]; exact .hcomp _ x y b
  | vid a b =>
    rw [← Path.append_assoc q, ← Path.append_assoc q, ← Path.append_assoc q]; exact .vid _ b
  | hid a b =>
    rw [← Path.append_assoc q, ← Path.append_assoc q, ← Path.append_assoc q]; exact .hid _ b

variable (V H)

/-- The coproduct of two categories with the same objects. -/
def coprod : Cat.{u, u} O where
  Hom A B := Quot (@Red O V H A B)
  id A := Quot.mk _ (.nil A)
  comp f g := Quot.lift (fun p => Quot.lift (fun q => Quot.mk _ (p ++ q))
      (fun _ _ r => Quot.sound (r.append_left p)) g)
    (fun _ _ r => by induction g using Quot.ind; exact Quot.sound (r.append_right _)) f
  id_comp f := by induction f using Quot.ind; exact congrArg _ (Path.nil_append _)
  comp_id f := by induction f using Quot.ind; rfl
  assoc f g k := by
    induction f using Quot.ind; induction g using Quot.ind; induction k using Quot.ind
    exact congrArg _ (Path.append_assoc _ _ _)

/-- The class of a path. -/
def coprod.mk {A B : O} (p : Path (Step V.Hom H.Hom) A B) : (coprod V H).Hom A B := Quot.mk _ p

theorem coprod.mk_append {A B C : O} (p : Path (Step V.Hom H.Hom) A B)
    (q : Path (Step V.Hom H.Hom) B C) : coprod.mk V H (p ++ q) = coprod.mk V H p ≫ coprod.mk V H q :=
  rfl

/-- The inclusion of the arrows. -/
def coprod.iV : Functor V (coprod V H) (fun A => A) where
  map x := coprod.mk V H (.single (.inl x))
  map_id A := by
    have e := Quot.sound (Red.vid (V := V) (H := H) (.nil A) (.nil A))
    simp only [Path.nil_append, Path.append_nil] at e
    exact e
  map_comp x y := by
    have e := Quot.sound (Red.vcomp (V := V) (H := H) (.nil _) x y (.nil _))
    simp only [Path.nil_append, Path.append_nil] at e
    exact e.symm

/-- The inclusion of the proarrows. -/
def coprod.iH : Functor H (coprod V H) (fun A => A) where
  map x := coprod.mk V H (.single (.inr x))
  map_id A := by
    have e := Quot.sound (Red.hid (V := V) (H := H) (.nil A) (.nil A))
    simp only [Path.nil_append, Path.append_nil] at e
    exact e
  map_comp x y := by
    have e := Quot.sound (Red.hcomp (V := V) (H := H) (.nil _) x y (.nil _))
    simp only [Path.nil_append, Path.append_nil] at e
    exact e.symm

variable {V H} {O' : Type u} {Q : Cat.{u, u} O'} {ob : O → O'}

/-- A step sent by two functors. -/
def coprod.step (FV : Functor V Q ob) (FH : Functor H Q ob) {A B : O} :
    Step V.Hom H.Hom A B → Q.Hom (ob A) (ob B)
  | .inl x => FV.map x
  | .inr y => FH.map y

theorem coprod.fold_red (FV : Functor V Q ob) (FH : Functor H Q ob) {A B : O}
    {p p' : Path (Step V.Hom H.Hom) A B} (r : Red V H p p') :
    Path.fold Q ob (coprod.step FV FH) p = Path.fold Q ob (coprod.step FV FH) p' := by
  cases r with
  | vcomp a x y b =>
    simp only [Path.fold_append, Path.single, Path.fold, coprod.step, FV.map_comp,
      Cat.assoc']
  | hcomp a x y b =>
    simp only [Path.fold_append, Path.single, Path.fold, coprod.step, FH.map_comp,
      Cat.assoc']
  | vid a b =>
    simp only [Path.fold_append, Path.single, Path.fold, coprod.step, FV.map_id,
      Cat.comp_id']
  | hid a b =>
    simp only [Path.fold_append, Path.single, Path.fold, coprod.step, FH.map_id,
      Cat.comp_id']

/-- The functor from the coproduct given by a functor on each side. -/
def coprod.lift (FV : Functor V Q ob) (FH : Functor H Q ob) : Functor (coprod V H) Q ob where
  map f := Quot.lift (Path.fold Q ob (coprod.step FV FH)) (fun _ _ r => coprod.fold_red FV FH r) f
  map_id _ := rfl
  map_comp f g := by
    induction f using Quot.ind; induction g using Quot.ind
    exact Path.fold_append _ _ _ _ _

theorem coprod.lift_iV (FV : Functor V Q ob) (FH : Functor H Q ob) {A B : O} (x : V.Hom A B) :
    (coprod.lift FV FH).map ((coprod.iV V H).map x) = FV.map x := Q.id_comp _

theorem coprod.lift_iH (FV : Functor V Q ob) (FH : Functor H Q ob) {A B : O} (x : H.Hom A B) :
    (coprod.lift FV FH).map ((coprod.iH V H).map x) = FH.map x := Q.id_comp _

/-- A functor from the coproduct is determined by its two restrictions. -/
theorem coprod.lift_unique (FV : Functor V Q ob) (FH : Functor H Q ob)
    (F : Functor (coprod V H) Q ob)
    (hV : ∀ {A B : O} (x : V.Hom A B), F.map ((coprod.iV V H).map x) = FV.map x)
    (hH : ∀ {A B : O} (x : H.Hom A B), F.map ((coprod.iH V H).map x) = FH.map x)
    {A B : O} (f : (coprod V H).Hom A B) : F.map f = (coprod.lift FV FH).map f := by
  induction f using Quot.ind with
  | mk p =>
    induction p with
    | nil => exact F.map_id _
    | cons p e ih =>
      show F.map (coprod.mk V H p ≫ coprod.mk V H (.single e))
        = Q.comp ((coprod.lift FV FH).map (coprod.mk V H p)) (coprod.step FV FH e)
      rw [F.map_comp, show F.map (coprod.mk V H p) = _ from ih]
      cases e with
      | inl x => exact congrArg (Q.comp _) (hV x)
      | inr y => exact congrArg (Q.comp _) (hH y)

end Cat

namespace DoubleCat

theorem Hom.ext' {D E : DoubleCat.{u}} {f g : Hom D E} (h0 : f.ob = g.ob)
    (hV : ∀ {A B : D.Ob} (x : D.V.Hom A B), HEq (f.V.map x) (g.V.map x))
    (hH : ∀ {A B : D.Ob} (x : D.H.Hom A B), HEq (f.H.map x) (g.H.map x))
    (hs : ∀ {A B C C' : D.Ob} (x : D.Sq A B C C'), HEq (f.sq x) (g.sq x)) : f = g := by
  cases f with
  | mk ob V H sq =>
    cases g with
    | mk ob' V' H' sq' =>
      cases h0
      obtain ⟨Vm, _, _⟩ := V
      obtain ⟨Hm, _, _⟩ := H
      obtain ⟨Vm', _, _⟩ := V'
      obtain ⟨Hm', _, _⟩ := H'
      have e1 : @Vm = @Vm' := by funext A B x; exact eq_of_heq (hV x)
      have e2 : @Hm = @Hm' := by funext A B x; exact eq_of_heq (hH x)
      have e3 : @sq = @sq' := by funext A B C C' x; exact eq_of_heq (hs x)
      subst e1 e2 e3; rfl

end DoubleCat

namespace FreeDbl

open Cat

variable (D : DoubleCat.{u})

/-- The staircases of `free D`, the coproduct of its arrows and proarrows. -/
abbrev P : Cat.{u, u} D.Ob := coprod D.V D.H

/-- The terms of a 2-category on `P D` whose generators are the squares of `D`:
a square with corners `A B C E` is a cell from `C` to `B`. -/
inductive Raw : D.Ob → D.Ob → Type u
  | id {A B : D.Ob} (S : (P D).Hom A B) : Raw A B
  | box {A B C E : D.Ob} (f : D.Sq A B C E) : Raw C B
  | vc {A B : D.Ob} (t t' : Raw A B) : Raw A B
  | W {A B C E : D.Ob} (u : (P D).Hom A B) (t : Raw B C) (v : (P D).Hom C E) : Raw A E

variable {D}

namespace Raw

/-- The source of a term. -/
def src : {A B : D.Ob} → Raw D A B → (P D).Hom A B
  | _, _, .id S => S
  | _, _, .box f => (coprod.iH D.V D.H).map (D.left f) ≫ (coprod.iV D.V D.H).map (D.dom f)
  | _, _, .vc t _ => t.src
  | _, _, .W u t v => u ≫ t.src ≫ v

/-- The target of a term. -/
def tgt : {A B : D.Ob} → Raw D A B → (P D).Hom A B
  | _, _, .id S => S
  | _, _, .box f => (coprod.iV D.V D.H).map (D.cod f) ≫ (coprod.iH D.V D.H).map (D.right f)
  | _, _, .vc _ t => t.tgt
  | _, _, .W u t v => u ≫ t.tgt ≫ v

/-- A term is well formed when the two sides of each vertical composite agree. -/
def wf : {A B : D.Ob} → Raw D A B → Prop
  | _, _, .id _ => True
  | _, _, .box _ => True
  | _, _, .vc t t' => t.wf ∧ t'.wf ∧ t.tgt = t'.src
  | _, _, .W _ t _ => t.wf

theorem wf_vc {A B : D.Ob} {t t' : Raw D A B} (h : t.wf) (h' : t'.wf) (e : t.tgt = t'.src) :
    (Raw.vc t t').wf := ⟨h, h', e⟩

end Raw

/-- The laws of a 2-category, and the identities, `>>` and `@` of `D`. -/
inductive Eqv : ∀ {A B : D.Ob}, Raw D A B → Raw D A B → Prop
  | id_vc {A B : D.Ob} (t : Raw D A B) : Eqv (.vc (.id t.src) t) t
  | vc_id {A B : D.Ob} (t : Raw D A B) : Eqv (.vc t (.id t.tgt)) t
  | vc_assoc {A B : D.Ob} (a b c : Raw D A B) : Eqv (.vc (.vc a b) c) (.vc a (.vc b c))
  | W_one {A B : D.Ob} (t : Raw D A B) : Eqv (.W ((P D).id A) t ((P D).id B)) t
  | W_W {A B C E F G : D.Ob} (u : (P D).Hom A B) (u' : (P D).Hom B C) (t : Raw D C E)
      (v' : (P D).Hom E F) (v : (P D).Hom F G) : Eqv (.W u (.W u' t v') v) (.W (u ≫ u') t (v' ≫ v))
  | W_id {A B C E : D.Ob} (u : (P D).Hom A B) (S : (P D).Hom B C) (v : (P D).Hom C E) :
      Eqv (.W u (.id S) v) (.id (u ≫ S ≫ v))
  | W_vc {A B C E : D.Ob} (u : (P D).Hom A B) (a b : Raw D B C) (v : (P D).Hom C E) :
      Eqv (.W u (.vc a b) v) (.vc (.W u a v) (.W u b v))
  | exchange {A B C : D.Ob} (a : Raw D A B) (b : Raw D B C) :
      Eqv (.vc (.W a.src b ((P D).id C)) (.W ((P D).id A) a b.tgt))
        (.vc (.W ((P D).id A) a b.src) (.W a.tgt b ((P D).id C)))
  | box_id {A B : D.Ob} (X : D.V.Hom A B) : Eqv (.box (D.id X)) (.id ((coprod.iV D.V D.H).map X))
  | box_unit {A B : D.Ob} (L : D.H.Hom A B) :
      Eqv (.box (D.unit L)) (.id ((coprod.iH D.V D.H).map L))
  | box_comp {A B C E F G : D.Ob} (f : D.Sq A B C E) (g : D.Sq C E F G) h :
      Eqv (.box (D.comp f g h))
        (.vc (.W ((coprod.iH D.V D.H).map (D.left g)) (.box f) ((P D).id B))
          (.W ((P D).id F) (.box g) ((coprod.iH D.V D.H).map (D.right f))))
  | box_tensor {A B C E F G : D.Ob} (f : D.Sq A B E F) (g : D.Sq B C F G) h :
      Eqv (.box (D.tensor f g h))
        (.vc (.W ((P D).id E) (.box f) ((coprod.iV D.V D.H).map (D.dom g)))
          (.W ((coprod.iV D.V D.H).map (D.cod f)) (.box g) ((P D).id C)))
  | vc_l {A B : D.Ob} {a a' : Raw D A B} (b : Raw D A B) : Eqv a a' → Eqv (.vc a b) (.vc a' b)
  | vc_r {A B : D.Ob} (a : Raw D A B) {b b' : Raw D A B} : Eqv b b' → Eqv (.vc a b) (.vc a b')
  | W_c {A B C E : D.Ob} (u : (P D).Hom A B) {t t' : Raw D B C} (v : (P D).Hom C E) :
      Eqv t t' → Eqv (.W u t v) (.W u t' v)

theorem Eqv.src_tgt {A B : D.Ob} {t t' : Raw D A B} (r : Eqv t t') :
    t.src = t'.src ∧ t.tgt = t'.tgt := by
  induction r with
  | W_one t => simp [Raw.src, Raw.tgt]
  | W_W => simp [Raw.src, Raw.tgt]
  | exchange => simp [Raw.src, Raw.tgt]
  | box_id X => simp [Raw.src, Raw.tgt, D.left_id, D.dom_id, D.cod_id, D.right_id,
      (coprod.iH D.V D.H).map_id]
  | box_unit L => simp [Raw.src, Raw.tgt, D.left_unit, D.dom_unit, D.cod_unit, D.right_unit,
      (coprod.iV D.V D.H).map_id]
  | box_comp f g h => simp [Raw.src, Raw.tgt, D.left_comp, D.dom_comp, D.cod_comp, D.right_comp,
      (coprod.iH D.V D.H).map_comp]
  | box_tensor f g h => simp [Raw.src, Raw.tgt, D.left_tensor, D.dom_tensor, D.cod_tensor,
      D.right_tensor, (coprod.iV D.V D.H).map_comp]
  | vc_l b _ ih => exact ⟨ih.1, rfl⟩
  | vc_r a _ ih => exact ⟨rfl, ih.2⟩
  | W_c u v _ ih => simp [Raw.src, Raw.tgt, ih.1, ih.2]
  | _ => exact ⟨rfl, rfl⟩

variable (D) in
/-- Well-formed terms up to `Eqv`. -/
def cells : Cells.{u, u, u} (P D) where
  Cell A B := Quot (fun a b : {t : Raw D A B // t.wf} => Eqv a.1 b.1)
  src := Quot.lift (fun a => a.1.src) (fun _ _ r => r.src_tgt.1)
  tgt := Quot.lift (fun a => a.1.tgt) (fun _ _ r => r.src_tgt.2)

/-- The class of a well-formed term. -/
def mk {A B : D.Ob} (t : Raw D A B) (h : t.wf) : (cells D).Cell A B := Quot.mk _ ⟨t, h⟩

theorem sound {A B : D.Ob} {t t' : Raw D A B} {h h'} (r : Eqv t t') : mk t h = mk t' h' :=
  Quot.sound r

theorem mk_congr {A B : D.Ob} {t t' : Raw D A B} {h h'} (e : t = t') : mk t h = mk t' h' := by
  subst e; rfl

/-- A step of `Eqv` followed by an equation of terms. -/
theorem sound' {A B : D.Ob} {t t' t'' : Raw D A B} {h h'} (r : Eqv t t'') (e : t'' = t') :
    mk t h = mk t' h' := (sound (h' := e ▸ h') r).trans (mk_congr e)

theorem ind {A B : D.Ob} {p : (cells D).Cell A B → Prop} (mk' : ∀ t h, p (mk t h)) (c) : p c :=
  Quot.ind (fun a => mk' a.1 a.2) c

@[simp] theorem src_mk {A B : D.Ob} (t : Raw D A B) h : (cells D).src (mk t h) = t.src := rfl
@[simp] theorem tgt_mk {A B : D.Ob} (t : Raw D A B) h : (cells D).tgt (mk t h) = t.tgt := rfl

section

open Classical

/-- Vertical composition, defined on classes. -/
noncomputable def vcomp {A B : D.Ob} (f g : (cells D).Cell A B)
    (_ : (cells D).tgt f = (cells D).src g) : (cells D).Cell A B :=
  Quot.lift (fun a => Quot.lift
    (fun b => if h : a.1.tgt = b.1.src then mk (.vc a.1 b.1) (Raw.wf_vc a.2 b.2 h) else mk a.1 a.2)
    (fun b1 b2 r => by
      by_cases h : a.1.tgt = b1.1.src
      · rw [dite_eq_left h, dite_eq_left (h.trans r.src_tgt.1)]
        exact sound (.vc_r _ r)
      · rw [dite_eq_right h, dite_eq_right (fun h' => h (h'.trans r.src_tgt.1.symm))]) g)
    (fun a1 a2 r => by
      induction g using ind with
      | mk' t ht =>
        show (if h : a1.1.tgt = t.src then _ else _) = (if h : a2.1.tgt = t.src then _ else _)
        by_cases h : a1.1.tgt = t.src
        · rw [dite_eq_left h, dite_eq_left (r.src_tgt.2 ▸ h)]
          exact sound (.vc_l _ r)
        · rw [dite_eq_right h, dite_eq_right (fun h' => h (r.src_tgt.2.trans h'))]
          exact Quot.sound r) f

theorem vcomp_mk {A B : D.Ob} (t t' : Raw D A B) (h h') (e : t.tgt = t'.src) :
    vcomp (mk t h) (mk t' h') e = mk (.vc t t') (Raw.wf_vc h h' e) := by
  show (if h : t.tgt = t'.src then _ else _) = _
  rw [dite_eq_left e]

theorem vcomp_eq {A B : D.Ob} {f f' g g' : (cells D).Cell A B} {h} (ef : f = f') (eg : g = g') (h') :
    vcomp f g h = vcomp f' g' h' := by subst ef eg; rfl

end

/-- Whiskering on both sides, defined on classes. -/
def whisk {A B C E : D.Ob} (u : (P D).Hom A B) (f : (cells D).Cell B C) (v : (P D).Hom C E) :
    (cells D).Cell A E :=
  Quot.lift (fun a => mk (.W u a.1 v) a.2) (fun _ _ r => sound (.W_c u v r)) f

@[simp] theorem whisk_mk {A B C E : D.Ob} (u : (P D).Hom A B) (t : Raw D B C) h
    (v : (P D).Hom C E) : whisk u (mk t h) v = mk (.W u t v) h := rfl

variable (D) in
/-- The strict 2-category of terms. -/
noncomputable def twoCat : TwoCategory (cells D) where
  id S := mk (.id S) trivial
  vcomp := vcomp
  whiskerLeft u f := whisk u f ((P D).id _)
  whiskerRight f v := whisk ((P D).id _) f v
  src_id _ := rfl
  tgt_id _ := rfl
  src_vcomp f g h := by
    induction f using ind; induction g using ind; rw [vcomp_mk _ _ _ _ h]; rfl
  tgt_vcomp f g h := by
    induction f using ind; induction g using ind; rw [vcomp_mk _ _ _ _ h]; rfl
  src_whiskerLeft u f := by
    induction f using ind with | mk' t _ => exact show u ≫ t.src ≫ _ = _ by simp
  tgt_whiskerLeft u f := by
    induction f using ind with | mk' t _ => exact show u ≫ t.tgt ≫ _ = _ by simp
  src_whiskerRight f v := by
    induction f using ind with | mk' t _ => exact show (P D).id _ ≫ t.src ≫ v = t.src ≫ v by simp
  tgt_whiskerRight f v := by
    induction f using ind with | mk' t _ => exact show (P D).id _ ≫ t.tgt ≫ v = t.tgt ≫ v by simp
  id_vcomp f h := by
    induction f using ind with
    | mk' t ht => exact (vcomp_mk _ _ _ _ h).trans (sound (.id_vc t))
  vcomp_id f h := by
    induction f using ind with
    | mk' t ht => exact (vcomp_mk _ _ _ _ h).trans (sound (.vc_id t))
  vcomp_assoc f g k h1 h2 h3 h4 := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb => induction k using ind with
        | mk' c hc =>
          exact (vcomp_eq (vcomp_mk a b ha hb h1) rfl h3).trans ((vcomp_mk (.vc a b) c (Raw.wf_vc ha hb h1) hc h3).trans
            ((sound (.vc_assoc a b c)).trans ((vcomp_mk a (.vc b c) ha (Raw.wf_vc hb hc h3) h1).symm.trans
              (vcomp_eq rfl (vcomp_mk b c hb hc h3).symm h4))))
  whiskerLeft_id u S := sound' (.W_id _ _ _) (by simp)
  whiskerLeft_vcomp u f g h h' := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb =>
        rw [vcomp_mk _ _ _ _ h]
        exact (sound (.W_vc _ a b _)).trans (vcomp_mk _ _ _ _ h').symm
  id_whiskerLeft f := by induction f using ind; exact sound (.W_one _)
  comp_whiskerLeft u u' f := by
    induction f using ind; exact Eq.symm (sound' (.W_W _ _ _ _ _) (by simp))
  id_whiskerRight S v := sound' (.W_id _ _ _) (by simp)
  vcomp_whiskerRight f g h v h' := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb =>
        rw [vcomp_mk _ _ _ _ h]
        exact (sound (.W_vc _ a b _)).trans (vcomp_mk _ _ _ _ h').symm
  whiskerRight_id f := by induction f using ind; exact sound (.W_one _)
  whiskerRight_comp f v v' := by
    induction f using ind; exact Eq.symm (sound' (.W_W _ _ _ _ _) (by simp))
  whisker_assoc u f v := by
    induction f using ind with
    | mk' t ht =>
      exact (sound' (t' := .W u t v) (h' := ht) (.W_W _ _ _ _ _) (by simp)).trans
        (Eq.symm (sound' (.W_W _ _ _ _ _) (by simp)))
  whisker_exchange f g h1 h2 := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb =>
        exact (vcomp_mk (.W a.src b ((P D).id _)) (.W ((P D).id _) a b.tgt) hb ha h1).trans
          ((sound (.exchange a b)).trans
            (vcomp_mk (.W ((P D).id _) a b.src) (.W a.tgt b ((P D).id _)) ha hb h2).symm)

/-- The free staircase category on a double category, `F_dbl`. -/
@[reducible] noncomputable def free (D : DoubleCat.{u}) : StaircaseCat.{u} where
  Ob := D.Ob
  V := D.V
  H := D.H
  P := P D
  iV := coprod.iV D.V D.H
  iH := coprod.iH D.V D.H
  G := cells D
  S := (twoCat D).ofTwo

/-- A square as a cell. -/
def gen {A B C E : D.Ob} (f : D.Sq A B C E) : (cells D).Cell C B := mk (.box f) trivial

theorem free_vcomp {A B : D.Ob} (f g : (cells D).Cell A B) h :
    (twoCat D).ofTwo.vcomp f g h = vcomp f g h := by
  exact @TwoCategory.vcomp_congr _ _ _ (twoCat D) _ _ f f _ g (by simpa using h) h rfl
    ((twoCat D).W_one g)

theorem free_W {A B C E : D.Ob} (u : (P D).Hom A B) (f : (cells D).Cell B C) (v : (P D).Hom C E) :
    (twoCat D).ofTwo.W u f v = whisk u (whisk ((P D).id _) f v) ((P D).id _) :=
  (twoCat D).id_vcomp' _ _ (by simp)

theorem W_mk {A B C E : D.Ob} (u : (P D).Hom A B) (t : Raw D B C) (h : t.wf) (v : (P D).Hom C E) :
    (twoCat D).ofTwo.W u (mk t h) v = mk (.W u t v) h :=
  (free_W u _ v).trans (sound' (.W_W _ _ _ _ _) (by simp))

theorem vcomp_mk' {A B : D.Ob} (t t' : Raw D A B) (h h') (e : t.tgt = t'.src) :
    (twoCat D).ofTwo.vcomp (mk t h) (mk t' h') e = mk (.vc t t') (Raw.wf_vc h h' e) :=
  (free_vcomp _ _ _).trans (vcomp_mk t t' h h' e)

section lift

variable {C : StaircaseCat.{u}} (φ : DoubleCat.Hom D C.dbl)

/-- The functor on staircases given by a double functor. -/
def Pm : Functor (P D) C.P φ.ob :=
  coprod.lift ⟨fun x => C.iV.map (φ.V.map x), fun A => by
      show C.iV.map (φ.V.map _) = _; rw [φ.V.map_id]; exact C.iV.map_id _,
    fun x y => by show C.iV.map (φ.V.map _) = _; rw [φ.V.map_comp]; exact C.iV.map_comp _ _⟩
    ⟨fun x => C.iH.map (φ.H.map x), fun A => by
      show C.iH.map (φ.H.map _) = _; rw [φ.H.map_id]; exact C.iH.map_id _,
    fun x y => by show C.iH.map (φ.H.map _) = _; rw [φ.H.map_comp]; exact C.iH.map_comp _ _⟩

theorem Pm_iV {A B : D.Ob} (x : D.V.Hom A B) :
    (Pm φ).map ((coprod.iV D.V D.H).map x) = C.iV.map (φ.V.map x) := coprod.lift_iV _ _ x

theorem Pm_iH {A B : D.Ob} (x : D.H.Hom A B) :
    (Pm φ).map ((coprod.iH D.V D.H).map x) = C.iH.map (φ.H.map x) := coprod.lift_iH _ _ x

/-- A term evaluated in `C`. -/
noncomputable def eval : {A B : D.Ob} → Raw D A B → C.G.Cell (φ.ob A) (φ.ob B)
  | _, _, .id S => C.S.id ((Pm φ).map S)
  | _, _, .box f => (show C.Square _ _ _ _ from φ.sq f).cell
  | _, _, .vc t t' => C.S.vc (eval t) (eval t')
  | _, _, .W u t v => C.S.W ((Pm φ).map u) (eval t) ((Pm φ).map v)

theorem src_tgt_eval {A B : D.Ob} (t : Raw D A B) (h : t.wf) :
    C.G.src (eval φ t) = (Pm φ).map t.src ∧ C.G.tgt (eval φ t) = (Pm φ).map t.tgt := by
  induction t with
  | id S => exact ⟨C.S.src_id _, C.S.tgt_id _⟩
  | box f =>
    have hX : (show C.Square _ _ _ _ from φ.sq f).X = φ.V.map (D.dom f) := φ.dom_sq f
    have hY : (show C.Square _ _ _ _ from φ.sq f).Y = φ.V.map (D.cod f) := φ.cod_sq f
    have hL : (show C.Square _ _ _ _ from φ.sq f).L = φ.H.map (D.left f) := φ.left_sq f
    have hR : (show C.Square _ _ _ _ from φ.sq f).R = φ.H.map (D.right f) := φ.right_sq f
    refine ⟨(φ.sq f).src_cell.trans ?_, (φ.sq f).tgt_cell.trans ?_⟩
    · simp only [Raw.src, (Pm φ).map_comp, Pm_iV, Pm_iH, ← hX, ← hL]
    · simp only [Raw.tgt, (Pm φ).map_comp, Pm_iV, Pm_iH, ← hY, ← hR]
  | vc t t' ih ih' =>
    obtain ⟨h1, h2, e⟩ := h
    have c : C.G.tgt (eval φ t) = C.G.src (eval φ t') := by
      rw [(ih h1).2, (ih' h2).1, e]
    exact ⟨(C.S.src_vc _ _ c).trans (ih h1).1, (C.S.tgt_vc _ _ c).trans (ih' h2).2⟩
  | W u t v ih =>
    refine ⟨(C.S.src_W _ _ _).trans ?_, (C.S.tgt_W _ _ _).trans ?_⟩
    · rw [(ih h).1]; simp [Raw.src, (Pm φ).map_comp]
    · rw [(ih h).2]; simp [Raw.tgt, (Pm φ).map_comp]

theorem eval_comp {A B : D.Ob} (t t' : Raw D A B) (h : t.wf) (h' : t'.wf) (e : t.tgt = t'.src) :
    C.G.tgt (eval φ t) = C.G.src (eval φ t') := by
  rw [(src_tgt_eval φ t h).2, (src_tgt_eval φ t' h').1, e]

theorem eval_eqv {A B : D.Ob} {t t' : Raw D A B} (r : Eqv t t') (h : t.wf) (h' : t'.wf) :
    eval φ t = eval φ t' := by
  induction r with
  | id_vc t => exact C.S.id_vc _ _ (src_tgt_eval φ t h').1
  | vc_id t => exact C.S.vc_id _ _ (src_tgt_eval φ t h').2
  | vc_assoc a b c =>
    obtain ⟨⟨ha, hb, e1⟩, hc, e2⟩ := h
    exact C.S.vc_assoc _ _ _ (eval_comp φ a b ha hb e1) (eval_comp φ b c hb hc e2)
  | W_one t =>
    show C.S.W ((Pm φ).map ((P D).id _)) _ ((Pm φ).map ((P D).id _)) = _
    rw [(Pm φ).map_id, (Pm φ).map_id]; exact C.S.W_one _
  | W_W u u' t v' v =>
    show C.S.W _ (C.S.W _ _ _) _ = C.S.W _ _ _
    rw [C.S.W_W, (Pm φ).map_comp, (Pm φ).map_comp]
  | W_id u S v =>
    show C.S.W _ (C.S.id _) _ = C.S.id _
    rw [C.S.W_idc, (Pm φ).map_comp, (Pm φ).map_comp]
  | W_vc u a b v =>
    obtain ⟨ha, hb, e⟩ := h
    exact C.S.W_vc _ _ _ _ (eval_comp φ a b ha hb e)
  | exchange a b =>
    obtain ⟨hb, ha, _⟩ := h
    show C.S.vc (C.S.W ((Pm φ).map a.src) (eval φ b) ((Pm φ).map ((P D).id _)))
        (C.S.W ((Pm φ).map ((P D).id _)) (eval φ a) ((Pm φ).map b.tgt))
      = C.S.vc (C.S.W ((Pm φ).map ((P D).id _)) (eval φ a) ((Pm φ).map b.src))
        (C.S.W ((Pm φ).map a.tgt) (eval φ b) ((Pm φ).map ((P D).id _)))
    rw [← (src_tgt_eval φ a ha).1, ← (src_tgt_eval φ a ha).2, ← (src_tgt_eval φ b hb).1,
      ← (src_tgt_eval φ b hb).2, (Pm φ).map_id, (Pm φ).map_id,
      C.S.vc_eq _ _ (by simp), C.S.vc_eq _ _ (by simp)]
    exact C.S.W_exchange _ _ _ _
  | box_id X =>
    show (show C.Square _ _ _ _ from φ.sq (D.id X)).cell = C.S.id _
    rw [show φ.sq (D.id X) = C.dbl.id (φ.V.map X) from φ.sq_id X, Pm_iV]; rfl
  | box_unit L =>
    show (show C.Square _ _ _ _ from φ.sq (D.unit L)).cell = C.S.id _
    rw [show φ.sq (D.unit L) = C.dbl.unit (φ.H.map L) from φ.sq_unit L, Pm_iH]; rfl
  | box_comp f g e =>
    have e' : C.dbl.cod (φ.sq f) = C.dbl.dom (φ.sq g) := by rw [φ.cod_sq, φ.dom_sq, e]
    show (show C.Square _ _ _ _ from φ.sq (D.comp f g e)).cell
      = C.S.vc (C.S.W ((Pm φ).map ((coprod.iH D.V D.H).map (D.left g))) (φ.sq f).cell
          ((Pm φ).map ((P D).id _)))
        (C.S.W ((Pm φ).map ((P D).id _)) (φ.sq g).cell
          ((Pm φ).map ((coprod.iH D.V D.H).map (D.right f))))
    rw [show φ.sq (D.comp f g e) = C.dbl.comp (φ.sq f) (φ.sq g) e' from φ.sq_comp f g e e',
      Pm_iH, Pm_iH, (Pm φ).map_id, (Pm φ).map_id, ← φ.left_sq, ← φ.right_sq]
    rfl
  | box_tensor f g e =>
    have e' : C.dbl.right (φ.sq f) = C.dbl.left (φ.sq g) := by rw [φ.right_sq, φ.left_sq, e]
    show (show C.Square _ _ _ _ from φ.sq (D.tensor f g e)).cell
      = C.S.vc (C.S.W ((Pm φ).map ((P D).id _)) (φ.sq f).cell
          ((Pm φ).map ((coprod.iV D.V D.H).map (D.dom g))))
        (C.S.W ((Pm φ).map ((coprod.iV D.V D.H).map (D.cod f))) (φ.sq g).cell
          ((Pm φ).map ((P D).id _)))
    rw [show φ.sq (D.tensor f g e) = C.dbl.tensor (φ.sq f) (φ.sq g) e' from
        φ.sq_tensor f g e e', Pm_iV, Pm_iV, (Pm φ).map_id, (Pm φ).map_id, ← φ.dom_sq, ← φ.cod_sq]
    rfl
  | vc_l b _ ih => exact congrArg (C.S.vc · _) (ih h.1 h'.1)
  | vc_r a _ ih => exact congrArg (C.S.vc _) (ih h.2.1 h'.2.1)
  | W_c u v _ ih => exact congrArg (C.S.W _ · _) (ih h h')

end lift

variable {C : StaircaseCat.{u}}

/-- The morphism from the free staircase category given by a double functor
into the squares of `C`. -/
noncomputable def lift (φ : DoubleCat.Hom D C.dbl) : StaircaseCat.Hom (free D) C where
  ob := φ.ob
  V := φ.V
  H := φ.H
  P := Pm φ
  P_iV x := Pm_iV φ x
  P_iH x := Pm_iH φ x
  cell := Quot.lift (fun a => eval φ a.1) (fun a b r => eval_eqv φ r a.2 b.2)
  src_cell c := by induction c using ind with | mk' t h => exact (src_tgt_eval φ t h).1
  tgt_cell c := by induction c using ind with | mk' t h => exact (src_tgt_eval φ t h).2
  cell_id _ := rfl
  cell_vcomp f g h h' := by
    induction f using ind with
    | mk' t ht => induction g using ind with
      | mk' t' ht' =>
        rw [vcomp_mk' t t' ht ht' h]
        exact C.S.vc_eq _ _ h'
  cell_W u f v := by
    induction f using ind with
    | mk' t ht => rw [W_mk]; rfl

section cell

variable (ψ : StaircaseCat.Hom (free D) C)

theorem cell_sound {A B : D.Ob} {t t' : Raw D A B} (h : t.wf) (h' : t'.wf) (r : Eqv t t') :
    ψ.cell (mk t h) = ψ.cell (mk t' h') := congrArg ψ.cell (sound r)

theorem cell_vc {A B : D.Ob} (t t' : Raw D A B) (h : (Raw.vc t t').wf) :
    ψ.cell (mk (.vc t t') h) = C.S.vc (ψ.cell (mk t h.1)) (ψ.cell (mk t' h.2.1)) := by
  rw [← vcomp_mk' t t' h.1 h.2.1 h.2.2, ψ.cell_vcomp (mk t h.1) (mk t' h.2.1) h.2.2
    (by rw [ψ.tgt_cell, ψ.src_cell]; exact congrArg _ h.2.2)]
  exact (C.S.vc_eq _ _ _).symm

theorem cell_W {A B C' E : D.Ob} (u : (P D).Hom A B) (t : Raw D B C') (v : (P D).Hom C' E)
    (h : (Raw.W u t v).wf) :
    ψ.cell (mk (.W u t v) h) = C.S.W (ψ.P.map u) (ψ.cell (mk t h)) (ψ.P.map v) := by
  rw [← W_mk u t h v]; exact ψ.cell_W _ _ _

end cell

/-- The double functor into the squares of `C` given by a morphism from the
free staircase category. -/
noncomputable def transpose (ψ : StaircaseCat.Hom (free D) C) : DoubleCat.Hom D C.dbl where
  ob := ψ.ob
  V := ψ.V
  H := ψ.H
  sq f := (⟨ψ.V.map (D.dom f), ψ.V.map (D.cod f), ψ.H.map (D.left f), ψ.H.map (D.right f),
    ψ.cell (gen f),
    (by rw [ψ.src_cell]
        show ψ.P.map ((coprod.iH D.V D.H).map (D.left f) ≫ (coprod.iV D.V D.H).map (D.dom f)) = _
        rw [ψ.P.map_comp, ψ.P_iH, ψ.P_iV]),
    (by rw [ψ.tgt_cell]
        show ψ.P.map ((coprod.iV D.V D.H).map (D.cod f) ≫ (coprod.iH D.V D.H).map (D.right f)) = _
        rw [ψ.P.map_comp, ψ.P_iV, ψ.P_iH])⟩ : C.Square _ _ _ _)
  dom_sq _ := rfl
  cod_sq _ := rfl
  left_sq _ := rfl
  right_sq _ := rfl
  sq_id X := by
    refine StaircaseCat.Square.ext' (by simp [D.dom_id]; rfl) (by simp [D.cod_id]; rfl)
      (by simp [D.left_id, ψ.H.map_id]; rfl) (by simp [D.right_id, ψ.H.map_id]; rfl) ?_
    show ψ.cell (gen (D.id X)) = C.S.id (C.iV.map (ψ.V.map X))
    rw [show gen (D.id X) = (free D).S.id ((coprod.iV D.V D.H).map X) from sound (.box_id X),
      ψ.cell_id, ψ.P_iV]
  sq_unit L := by
    refine StaircaseCat.Square.ext' (by simp [D.dom_unit, ψ.V.map_id]; rfl)
      (by simp [D.cod_unit, ψ.V.map_id]; rfl) (by simp [D.left_unit]; rfl)
      (by simp [D.right_unit]; rfl) ?_
    show ψ.cell (gen (D.unit L)) = C.S.id (C.iH.map (ψ.H.map L))
    rw [show gen (D.unit L) = (free D).S.id ((coprod.iH D.V D.H).map L) from
      sound (.box_unit L), ψ.cell_id, ψ.P_iH]
  sq_comp f g h h' := by
    refine StaircaseCat.Square.ext' (by simp [D.dom_comp]; rfl) (by simp [D.cod_comp]; rfl)
      (by simp [D.left_comp, ψ.H.map_comp]; rfl) (by simp [D.right_comp, ψ.H.map_comp]; rfl) ?_
    show ψ.cell (mk (.box (D.comp f g h)) trivial)
      = C.S.vc (C.S.W (C.iH.map (ψ.H.map (D.left g))) (ψ.cell (gen f)) (C.P.id _))
        (C.S.W (C.P.id _) (ψ.cell (gen g)) (C.iH.map (ψ.H.map (D.right f))))
    rw [cell_sound ψ (by exact trivial) (Raw.wf_vc (by exact trivial) (by exact trivial) (by simp [Raw.src, Raw.tgt, h]))
      (.box_comp f g h), cell_vc, cell_W, cell_W, ψ.P_iH, ψ.P_iH, ψ.P.map_id, ψ.P.map_id]
    rfl
  sq_tensor f g h h' := by
    refine StaircaseCat.Square.ext' (by simp [D.dom_tensor, ψ.V.map_comp]; rfl)
      (by simp [D.cod_tensor, ψ.V.map_comp]; rfl) (by simp [D.left_tensor]; rfl)
      (by simp [D.right_tensor]; rfl) ?_
    show ψ.cell (mk (.box (D.tensor f g h)) trivial)
      = C.S.vc (C.S.W (C.P.id _) (ψ.cell (gen f)) (C.iV.map (ψ.V.map (D.dom g))))
        (C.S.W (C.iV.map (ψ.V.map (D.cod f))) (ψ.cell (gen g)) (C.P.id _))
    rw [cell_sound ψ (by exact trivial) (Raw.wf_vc (by exact trivial) (by exact trivial) (by simp [Raw.src, Raw.tgt, h]))
      (.box_tensor f g h), cell_vc, cell_W, cell_W, ψ.P_iV, ψ.P_iV, ψ.P.map_id, ψ.P.map_id]
    rfl

/-- Sending a double functor to a morphism and back gives the double functor. -/
theorem transpose_lift (φ : DoubleCat.Hom D C.dbl) : transpose (lift φ) = φ :=
  DoubleCat.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun f => heq_of_eq
    (StaircaseCat.Square.ext' (φ.dom_sq f).symm (φ.cod_sq f).symm (φ.left_sq f).symm
      (φ.right_sq f).symm rfl))

theorem Pm_transpose (ψ : StaircaseCat.Hom (free D) C) {A B : D.Ob} (x : (P D).Hom A B) :
    (Pm (transpose ψ)).map x = ψ.P.map x :=
  (coprod.lift_unique _ _ ψ.P (fun x => ψ.P_iV x) (fun x => ψ.P_iH x) x).symm

theorem eval_transpose (ψ : StaircaseCat.Hom (free D) C) {A B : D.Ob} (t : Raw D A B)
    (h : t.wf) : eval (transpose ψ) t = ψ.cell (mk t h) := by
  induction t with
  | id S =>
    show C.S.id ((Pm (transpose ψ)).map S) = ψ.cell ((free D).S.id S)
    rw [Pm_transpose, ψ.cell_id]; rfl
  | box f => rfl
  | vc t t' ih ih' =>
    show C.S.vc _ _ = _
    rw [cell_vc, ih h.1, ih' h.2.1]; rfl
  | W u t v ih =>
    show C.S.W _ _ _ = _
    rw [cell_W, ih h, Pm_transpose, Pm_transpose]; rfl

/-- Sending a morphism to a double functor and back gives the morphism: with
`transpose_lift`, `F_dbl ⊣ U_dbl`. -/
theorem lift_transpose (ψ : StaircaseCat.Hom (free D) C) : lift (transpose ψ) = ψ := by
  refine StaircaseCat.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun x => heq_of_eq (Pm_transpose ψ x)) (fun c => heq_of_eq ?_)
  induction c using ind with
  | mk' t h => exact eval_transpose ψ t h

end FreeDbl

end DisCoLean.Double
