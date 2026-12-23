import DisCoLean.Double.Adjunction

/-!
# The free double category on a signature of squares

A signature of squares `SqSig` has objects, two quivers of arrows and
proarrows, and squares, each with paths of arrows `dom` above and `cod` below
and paths of proarrows `left` and `right` on its sides. `FreeSq.free Q` is the
free double category `Free_dbl Q` on it: the categories of paths of the two
quivers, and as squares the terms built from the squares of `Q` by the
identities, `>>` and `@`, up to the laws of `abc.DoubleCategory`.

`SqSig.Map Q E` is a morphism from `Q` to the underlying signature of squares
`U_sq E` of a double category: arrows to arrows, proarrows to proarrows and
squares to squares whose sides are the composites of the images. `lift` and
`transpose` are inverse bijections between these and the double functors
`free Q → E` (`transpose_lift`, `lift_transpose`).
-/

namespace DisCoLean.Double

universe u

/-- A signature of squares. -/
structure SqSig where
  Ob : Type u
  V : Ob → Ob → Type u
  H : Ob → Ob → Type u
  Sq : Ob → Ob → Ob → Ob → Type u
  dom : ∀ {A B C D : Ob}, Sq A B C D → Path V A B
  cod : ∀ {A B C D : Ob}, Sq A B C D → Path V C D
  left : ∀ {A B C D : Ob}, Sq A B C D → Path H C A
  right : ∀ {A B C D : Ob}, Sq A B C D → Path H D B

namespace SqSig

/-- A morphism from a signature of squares to the underlying signature of
squares of a double category. -/
structure Map (Q : SqSig.{u}) (E : DoubleCat.{u}) where
  ob : Q.Ob → E.Ob
  V : ∀ {A B : Q.Ob}, Q.V A B → E.V.Hom (ob A) (ob B)
  H : ∀ {A B : Q.Ob}, Q.H A B → E.H.Hom (ob A) (ob B)
  sq : ∀ {A B C D : Q.Ob}, Q.Sq A B C D → E.Sq (ob A) (ob B) (ob C) (ob D)
  dom_sq : ∀ {A B C D : Q.Ob} (b : Q.Sq A B C D), E.dom (sq b) = Path.fold E.V ob V (Q.dom b)
  cod_sq : ∀ {A B C D : Q.Ob} (b : Q.Sq A B C D), E.cod (sq b) = Path.fold E.V ob V (Q.cod b)
  left_sq : ∀ {A B C D : Q.Ob} (b : Q.Sq A B C D), E.left (sq b) = Path.fold E.H ob H (Q.left b)
  right_sq : ∀ {A B C D : Q.Ob} (b : Q.Sq A B C D),
    E.right (sq b) = Path.fold E.H ob H (Q.right b)

theorem Map.ext' {Q : SqSig.{u}} {E : DoubleCat.{u}} {f g : Map Q E} (h0 : f.ob = g.ob)
    (hV : ∀ {A B : Q.Ob} (x : Q.V A B), HEq (f.V x) (g.V x))
    (hH : ∀ {A B : Q.Ob} (x : Q.H A B), HEq (f.H x) (g.H x))
    (hs : ∀ {A B C D : Q.Ob} (b : Q.Sq A B C D), HEq (f.sq b) (g.sq b)) : f = g := by
  cases f with
  | mk ob V H sq =>
    cases g with
    | mk ob' V' H' sq' =>
      cases h0
      have e1 : @V = @V' := by funext A B x; exact eq_of_heq (hV x)
      have e2 : @H = @H' := by funext A B x; exact eq_of_heq (hH x)
      have e3 : @sq = @sq' := by funext A B C D x; exact eq_of_heq (hs x)
      subst e1 e2 e3; rfl

end SqSig

namespace DoubleCat

variable (D : DoubleCat.{u})

theorem comp_congr {A B C C' E F : D.Ob} {f f' : D.Sq A B C C'} {g g' : D.Sq C C' E F} {h h'}
    (ef : f = f') (eg : g = g') : D.comp f g h = D.comp f' g' h' := by subst ef eg; rfl

theorem tensor_congr {A B C C' E F : D.Ob} {f f' : D.Sq A B C' E} {g g' : D.Sq B C E F} {h h'}
    (ef : f = f') (eg : g = g') : D.tensor f g h = D.tensor f' g' h' := by subst ef eg; rfl

end DoubleCat

namespace FreeSq

variable (Q : SqSig.{u})

/-- The terms of a double category on the squares of `Q`. -/
inductive Term : Q.Ob → Q.Ob → Q.Ob → Q.Ob → Type u
  | gen {A B C D : Q.Ob} (b : Q.Sq A B C D) : Term A B C D
  | id {A B : Q.Ob} (X : Path Q.V A B) : Term A B A B
  | unit {A B : Q.Ob} (L : Path Q.H A B) : Term B B A A
  | comp {A B C D E F : Q.Ob} (f : Term A B C D) (g : Term C D E F) : Term A B E F
  | tensor {A B C D E F : Q.Ob} (f : Term A B D E) (g : Term B C E F) : Term A C D F

variable {Q}

namespace Term

/-- The arrows above a term. -/
def dom : {A B C D : Q.Ob} → Term Q A B C D → Path Q.V A B
  | _, _, _, _, .gen b => Q.dom b
  | _, _, _, _, .id X => X
  | _, _, _, _, .unit _ => .nil _
  | _, _, _, _, .comp f _ => f.dom
  | _, _, _, _, .tensor f g => f.dom ++ g.dom

/-- The arrows below a term. -/
def cod : {A B C D : Q.Ob} → Term Q A B C D → Path Q.V C D
  | _, _, _, _, .gen b => Q.cod b
  | _, _, _, _, .id X => X
  | _, _, _, _, .unit _ => .nil _
  | _, _, _, _, .comp _ g => g.cod
  | _, _, _, _, .tensor f g => f.cod ++ g.cod

/-- The proarrows on the left of a term. -/
def left : {A B C D : Q.Ob} → Term Q A B C D → Path Q.H C A
  | _, _, _, _, .gen b => Q.left b
  | _, _, _, _, .id _ => .nil _
  | _, _, _, _, .unit L => L
  | _, _, _, _, .comp f g => g.left ++ f.left
  | _, _, _, _, .tensor f _ => f.left

/-- The proarrows on the right of a term. -/
def right : {A B C D : Q.Ob} → Term Q A B C D → Path Q.H D B
  | _, _, _, _, .gen b => Q.right b
  | _, _, _, _, .id _ => .nil _
  | _, _, _, _, .unit L => L
  | _, _, _, _, .comp f g => g.right ++ f.right
  | _, _, _, _, .tensor _ g => g.right

/-- A term is well formed when the sides of each composite agree. -/
def wf : {A B C D : Q.Ob} → Term Q A B C D → Prop
  | _, _, _, _, .gen _ => True
  | _, _, _, _, .id _ => True
  | _, _, _, _, .unit _ => True
  | _, _, _, _, .comp f g => f.wf ∧ g.wf ∧ f.cod = g.dom
  | _, _, _, _, .tensor f g => f.wf ∧ g.wf ∧ f.right = g.left

theorem wf_comp {A B C D E F : Q.Ob} {f : Term Q A B C D} {g : Term Q C D E F} (hf : f.wf)
    (hg : g.wf) (e : f.cod = g.dom) : (Term.comp f g).wf := ⟨hf, hg, e⟩

theorem wf_tensor {A B C D E F : Q.Ob} {f : Term Q A B D E} {g : Term Q B C E F} (hf : f.wf)
    (hg : g.wf) (e : f.right = g.left) : (Term.tensor f g).wf := ⟨hf, hg, e⟩

end Term

/-- The laws of `abc.DoubleCategory`. -/
inductive Eqv : ∀ {A B C D : Q.Ob}, Term Q A B C D → Term Q A B C D → Prop
  | id_comp {A B C D : Q.Ob} (f : Term Q A B C D) : Eqv (.comp (.id f.dom) f) f
  | comp_id {A B C D : Q.Ob} (f : Term Q A B C D) : Eqv (.comp f (.id f.cod)) f
  | comp_assoc {A B C D E F G K : Q.Ob} (f : Term Q A B C D) (g : Term Q C D E F)
      (k : Term Q E F G K) : Eqv (.comp (.comp f g) k) (.comp f (.comp g k))
  | unit_tensor {A B C D : Q.Ob} (f : Term Q A B C D) : Eqv (.tensor (.unit f.left) f) f
  | tensor_unit {A B C D : Q.Ob} (f : Term Q A B C D) : Eqv (.tensor f (.unit f.right)) f
  | tensor_assoc {A B C D E F G K : Q.Ob} (f : Term Q A B E F) (g : Term Q B C F G)
      (k : Term Q C D G K) : Eqv (.tensor (.tensor f g) k) (.tensor f (.tensor g k))
  | interchanging {A B C D E F G K I : Q.Ob} (f : Term Q A B D E) (g : Term Q B C E F)
      (h : Term Q D E G K) (k : Term Q E F K I) :
      Eqv (.comp (.tensor f g) (.tensor h k)) (.tensor (.comp f h) (.comp g k))
  | tensor_unitality {A B C : Q.Ob} (X : Path Q.V A B) (Y : Path Q.V B C) :
      Eqv (.tensor (.id X) (.id Y)) (.id (X ++ Y))
  | unit_composition {A B C : Q.Ob} (L : Path Q.H A B) (M : Path Q.H B C) :
      Eqv (.comp (.unit M) (.unit L)) (.unit (L ++ M))
  | unit_identity (A : Q.Ob) : Eqv (.id (.nil A)) (.unit (.nil A))
  | comp_l {A B C D E F : Q.Ob} {f f' : Term Q A B C D} (g : Term Q C D E F) :
      Eqv f f' → Eqv (.comp f g) (.comp f' g)
  | comp_r {A B C D E F : Q.Ob} (f : Term Q A B C D) {g g' : Term Q C D E F} :
      Eqv g g' → Eqv (.comp f g) (.comp f g')
  | tensor_l {A B C D E F : Q.Ob} {f f' : Term Q A B D E} (g : Term Q B C E F) :
      Eqv f f' → Eqv (.tensor f g) (.tensor f' g)
  | tensor_r {A B C D E F : Q.Ob} (f : Term Q A B D E) {g g' : Term Q B C E F} :
      Eqv g g' → Eqv (.tensor f g) (.tensor f g')

theorem Eqv.bd {A B C D : Q.Ob} {t t' : Term Q A B C D} (r : Eqv t t') :
    t.dom = t'.dom ∧ t.cod = t'.cod ∧ t.left = t'.left ∧ t.right = t'.right := by
  induction r with
  | comp_l g _ ih => exact ⟨ih.1, rfl, by simp [Term.left, ih.2.2.1], by simp [Term.right, ih.2.2.2]⟩
  | comp_r f _ ih => exact ⟨rfl, ih.2.1, by simp [Term.left, ih.2.2.1], by simp [Term.right, ih.2.2.2]⟩
  | tensor_l g _ ih => exact ⟨by simp [Term.dom, ih.1], by simp [Term.cod, ih.2.1], ih.2.2.1, rfl⟩
  | tensor_r f _ ih => exact ⟨by simp [Term.dom, ih.1], by simp [Term.cod, ih.2.1], rfl, ih.2.2.2⟩
  | _ => simp [Term.dom, Term.cod, Term.left, Term.right]

variable (Q) in
/-- The squares of the free double category: well-formed terms up to `Eqv`. -/
def Sq (A B C D : Q.Ob) : Type u := Quot (fun a b : {t : Term Q A B C D // t.wf} => Eqv a.1 b.1)

/-- The class of a well-formed term. -/
def mk {A B C D : Q.Ob} (t : Term Q A B C D) (h : t.wf) : Sq Q A B C D := Quot.mk _ ⟨t, h⟩

theorem sound {A B C D : Q.Ob} {t t' : Term Q A B C D} {h h'} (r : Eqv t t') :
    mk t h = mk t' h' := Quot.sound r

theorem ind {A B C D : Q.Ob} {p : Sq Q A B C D → Prop} (mk' : ∀ t h, p (mk t h)) (c) : p c :=
  Quot.ind (fun a => mk' a.1 a.2) c

/-- The arrows above a square. -/
def sdom {A B C D : Q.Ob} : Sq Q A B C D → Path Q.V A B :=
  Quot.lift (fun a => a.1.dom) (fun _ _ r => r.bd.1)
/-- The arrows below a square. -/
def scod {A B C D : Q.Ob} : Sq Q A B C D → Path Q.V C D :=
  Quot.lift (fun a => a.1.cod) (fun _ _ r => r.bd.2.1)
/-- The proarrows on the left of a square. -/
def sleft {A B C D : Q.Ob} : Sq Q A B C D → Path Q.H C A :=
  Quot.lift (fun a => a.1.left) (fun _ _ r => r.bd.2.2.1)
/-- The proarrows on the right of a square. -/
def sright {A B C D : Q.Ob} : Sq Q A B C D → Path Q.H D B :=
  Quot.lift (fun a => a.1.right) (fun _ _ r => r.bd.2.2.2)

section

open Classical

/-- `>>` on classes. When the representatives do not compose, which does not
happen, it returns any square with the right corners. -/
noncomputable def comp {A B C D E F : Q.Ob} (f : Sq Q A B C D) (g : Sq Q C D E F)
    (h : scod f = sdom g) : Sq Q A B E F :=
  have ne : Nonempty (Sq Q A B E F) := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb => exact ⟨mk (.comp a b) (Term.wf_comp ha hb h)⟩
  Quot.lift (fun a => Quot.lift
    (fun b => if e : a.1.cod = b.1.dom then mk (.comp a.1 b.1) (Term.wf_comp a.2 b.2 e)
      else Classical.choice ne)
    (fun b1 b2 r => by
      by_cases e : a.1.cod = b1.1.dom
      · rw [dite_eq_left e, dite_eq_left (e.trans r.bd.1)]
        exact sound (.comp_r _ r)
      · rw [dite_eq_right e, dite_eq_right (fun e' => e (e'.trans r.bd.1.symm))]) g)
    (fun a1 a2 r => by
      induction g using ind with
      | mk' t ht =>
        show (if e : a1.1.cod = t.dom then _ else _) = (if e : a2.1.cod = t.dom then _ else _)
        by_cases e : a1.1.cod = t.dom
        · rw [dite_eq_left e, dite_eq_left (r.bd.2.1 ▸ e)]
          exact sound (.comp_l _ r)
        · rw [dite_eq_right e, dite_eq_right (fun e' => e (r.bd.2.1.trans e'))]) f

/-- `@` on classes. -/
noncomputable def tensor {A B C D E F : Q.Ob} (f : Sq Q A B D E) (g : Sq Q B C E F)
    (h : sright f = sleft g) : Sq Q A C D F :=
  have ne : Nonempty (Sq Q A C D F) := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb => exact ⟨mk (.tensor a b) (Term.wf_tensor ha hb h)⟩
  Quot.lift (fun a => Quot.lift
    (fun b => if e : a.1.right = b.1.left then mk (.tensor a.1 b.1) (Term.wf_tensor a.2 b.2 e)
      else Classical.choice ne)
    (fun b1 b2 r => by
      by_cases e : a.1.right = b1.1.left
      · rw [dite_eq_left e, dite_eq_left (e.trans r.bd.2.2.1)]
        exact sound (.tensor_r _ r)
      · rw [dite_eq_right e, dite_eq_right (fun e' => e (e'.trans r.bd.2.2.1.symm))]) g)
    (fun a1 a2 r => by
      induction g using ind with
      | mk' t ht =>
        show (if e : a1.1.right = t.left then _ else _) = (if e : a2.1.right = t.left then _ else _)
        by_cases e : a1.1.right = t.left
        · rw [dite_eq_left e, dite_eq_left (r.bd.2.2.2 ▸ e)]
          exact sound (.tensor_l _ r)
        · rw [dite_eq_right e, dite_eq_right (fun e' => e (r.bd.2.2.2.trans e'))]) f

theorem comp_mk {A B C D E F : Q.Ob} (t : Term Q A B C D) (t' : Term Q C D E F) (h h')
    (e : t.cod = t'.dom) : comp (mk t h) (mk t' h') e = mk (.comp t t') (Term.wf_comp h h' e) := by
  show (if e : t.cod = t'.dom then _ else _) = _
  rw [dite_eq_left e]

theorem tensor_mk {A B C D E F : Q.Ob} (t : Term Q A B D E) (t' : Term Q B C E F) (h h')
    (e : t.right = t'.left) :
    tensor (mk t h) (mk t' h') e = mk (.tensor t t') (Term.wf_tensor h h' e) := by
  show (if e : t.right = t'.left then _ else _) = _
  rw [dite_eq_left e]

end

theorem comp_eq {A B C D E F : Q.Ob} {f f' : Sq Q A B C D} {g g' : Sq Q C D E F} {h}
    (ef : f = f') (eg : g = g') (h') : comp f g h = comp f' g' h' := by subst ef eg; rfl

theorem tensor_eq {A B C D E F : Q.Ob} {f f' : Sq Q A B D E} {g g' : Sq Q B C E F} {h}
    (ef : f = f') (eg : g = g') (h') : tensor f g h = tensor f' g' h' := by subst ef eg; rfl

variable (Q) in
/-- The free double category on a signature of squares, `Free_dbl Q`. -/
@[reducible] noncomputable def free : DoubleCat.{u} where
  Ob := Q.Ob
  V := Path.cat Q.V
  H := Path.cat Q.H
  Sq := Sq Q
  dom := sdom
  cod := scod
  left := sleft
  right := sright
  id X := mk (.id X) trivial
  unit L := mk (.unit L) trivial
  comp := comp
  tensor := tensor
  dom_id _ := rfl
  cod_id _ := rfl
  left_id _ := rfl
  right_id _ := rfl
  dom_unit _ := rfl
  cod_unit _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl
  dom_comp f g h := by
    induction f using ind; induction g using ind; rw [comp_mk _ _ _ _ h]; rfl
  cod_comp f g h := by
    induction f using ind; induction g using ind; rw [comp_mk _ _ _ _ h]; rfl
  left_comp f g h := by
    induction f using ind; induction g using ind; rw [comp_mk _ _ _ _ h]; rfl
  right_comp f g h := by
    induction f using ind; induction g using ind; rw [comp_mk _ _ _ _ h]; rfl
  dom_tensor f g h := by
    induction f using ind; induction g using ind; rw [tensor_mk _ _ _ _ h]; rfl
  cod_tensor f g h := by
    induction f using ind; induction g using ind; rw [tensor_mk _ _ _ _ h]; rfl
  left_tensor f g h := by
    induction f using ind; induction g using ind; rw [tensor_mk _ _ _ _ h]; rfl
  right_tensor f g h := by
    induction f using ind; induction g using ind; rw [tensor_mk _ _ _ _ h]; rfl
  id_comp f h := by
    induction f using ind with
    | mk' t ht => exact (comp_mk _ _ _ _ h).trans (sound (.id_comp t))
  comp_id f h := by
    induction f using ind with
    | mk' t ht => exact (comp_mk _ _ _ _ h).trans (sound (.comp_id t))
  comp_assoc f g k h1 h2 h3 h4 := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb => induction k using ind with
        | mk' c hc =>
          exact (comp_eq (comp_mk a b ha hb h1) rfl h3).trans
            ((comp_mk (.comp a b) c (Term.wf_comp ha hb h1) hc h3).trans
            ((sound (.comp_assoc a b c)).trans
            ((comp_mk a (.comp b c) ha (Term.wf_comp hb hc h3) h1).symm.trans
              (comp_eq rfl (comp_mk b c hb hc h3).symm h4))))
  unit_tensor f h := by
    induction f using ind with
    | mk' t ht => exact (tensor_mk _ _ _ _ h).trans (sound (.unit_tensor t))
  tensor_unit f h := by
    induction f using ind with
    | mk' t ht => exact (tensor_mk _ _ _ _ h).trans (sound (.tensor_unit t))
  tensor_assoc f g k h1 h2 h3 h4 := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb => induction k using ind with
        | mk' c hc =>
          exact (tensor_eq (tensor_mk a b ha hb h1) rfl h3).trans
            ((tensor_mk (.tensor a b) c (Term.wf_tensor ha hb h1) hc h3).trans
            ((sound (.tensor_assoc a b c)).trans
            ((tensor_mk a (.tensor b c) ha (Term.wf_tensor hb hc h3) h1).symm.trans
              (tensor_eq rfl (tensor_mk b c hb hc h3).symm h4))))
  interchanging f g h k h1 h2 h3 h4 h5 h6 := by
    induction f using ind with
    | mk' a ha => induction g using ind with
      | mk' b hb => induction h using ind with
        | mk' c hc => induction k using ind with
          | mk' d hd =>
            have e3 : (Term.tensor a b).cod = (Term.tensor c d).dom := by
              show a.cod ++ b.cod = c.dom ++ d.dom
              rw [show a.cod = c.dom from h4, show b.cod = d.dom from h5]
            have e6 : (Term.comp a c).right = (Term.comp b d).left := by
              show c.right ++ a.right = d.left ++ b.left
              rw [show c.right = d.left from h2, show a.right = b.left from h1]
            exact (comp_eq (tensor_mk a b ha hb h1) (tensor_mk c d hc hd h2) e3).trans
              ((comp_mk (.tensor a b) (.tensor c d) (Term.wf_tensor ha hb h1)
                (Term.wf_tensor hc hd h2) e3).trans
              ((sound (.interchanging a b c d)).trans
              ((tensor_mk (.comp a c) (.comp b d) (Term.wf_comp ha hc h4)
                (Term.wf_comp hb hd h5) e6).symm.trans
                (tensor_eq (comp_mk a c ha hc h4).symm (comp_mk b d hb hd h5).symm h6))))
  tensor_unitality X Y h := (tensor_mk _ _ _ _ h).trans (sound (.tensor_unitality X Y))
  unit_composition L M h := (comp_mk _ _ _ _ h).trans (sound (.unit_composition L M))
  unit_identity A := sound (.unit_identity A)

/-- A square of the signature as a square of the free double category. -/
def gen {A B C D : Q.Ob} (b : Q.Sq A B C D) : (free Q).Sq A B C D := mk (.gen b) trivial

section lift

variable {E : DoubleCat.{u}} (m : SqSig.Map Q E)

/-- The images of the sides of a term. -/
def Bd {A B C D : Q.Ob} (t : Term Q A B C D) (s : E.Sq (m.ob A) (m.ob B) (m.ob C) (m.ob D)) :
    Prop :=
  E.dom s = Path.fold E.V m.ob m.V t.dom ∧ E.cod s = Path.fold E.V m.ob m.V t.cod
    ∧ E.left s = Path.fold E.H m.ob m.H t.left ∧ E.right s = Path.fold E.H m.ob m.H t.right

/-- A well-formed term evaluated in `E`, with its sides. -/
noncomputable def eval : {A B C D : Q.Ob} → (t : Term Q A B C D) → t.wf →
    {s : E.Sq (m.ob A) (m.ob B) (m.ob C) (m.ob D) // Bd m t s}
  | _, _, _, _, .gen b, _ => ⟨m.sq b, m.dom_sq b, m.cod_sq b, m.left_sq b, m.right_sq b⟩
  | _, _, _, _, .id X, _ => ⟨E.id (Path.fold E.V m.ob m.V X), E.dom_id _, E.cod_id _,
      E.left_id _, E.right_id _⟩
  | _, _, _, _, .unit L, _ => ⟨E.unit (Path.fold E.H m.ob m.H L), E.dom_unit _, E.cod_unit _,
      E.left_unit _, E.right_unit _⟩
  | _, _, _, _, .comp f g, h =>
    let x := eval f h.1
    let y := eval g h.2.1
    ⟨E.comp x.1 y.1 (by rw [x.2.2.1, y.2.1, h.2.2]),
      (E.dom_comp _ _ _).trans x.2.1, (E.cod_comp _ _ _).trans y.2.2.1,
      by rw [E.left_comp, x.2.2.2.1, y.2.2.2.1]; exact (Path.fold_append _ _ _ _ _).symm,
      by rw [E.right_comp, x.2.2.2.2, y.2.2.2.2]; exact (Path.fold_append _ _ _ _ _).symm⟩
  | _, _, _, _, .tensor f g, h =>
    let x := eval f h.1
    let y := eval g h.2.1
    ⟨E.tensor x.1 y.1 (by rw [x.2.2.2.2, y.2.2.2.1, h.2.2]),
      by rw [E.dom_tensor, x.2.1, y.2.1]; exact (Path.fold_append _ _ _ _ _).symm,
      by rw [E.cod_tensor, x.2.2.1, y.2.2.1]; exact (Path.fold_append _ _ _ _ _).symm,
      (E.left_tensor _ _ _).trans x.2.2.2.1, (E.right_tensor _ _ _).trans y.2.2.2.2⟩

theorem eval_eqv {A B C D : Q.Ob} {t t' : Term Q A B C D} (r : Eqv t t') (h : t.wf) (h' : t'.wf) :
    (eval m t h).1 = (eval m t' h').1 := by
  induction r with
  | id_comp f =>
    exact (E.comp_congr (h' := E.cod_id _) (congrArg E.id (eval m f h').2.1.symm) rfl).trans
      (E.id_comp _ (E.cod_id _))
  | comp_id f =>
    exact (E.comp_congr (h' := (E.dom_id _).symm) rfl (congrArg E.id (eval m f h').2.2.1.symm)).trans
      (E.comp_id _ (E.dom_id _).symm)
  | comp_assoc f g k => exact E.comp_assoc _ _ _ _ _ _ _
  | unit_tensor f =>
    exact (E.tensor_congr (h' := E.right_unit _) (congrArg E.unit (eval m f h').2.2.2.1.symm)
      rfl).trans (E.unit_tensor _ (E.right_unit _))
  | tensor_unit f =>
    exact (E.tensor_congr (h' := (E.left_unit _).symm) rfl
      (congrArg E.unit (eval m f h').2.2.2.2.symm)).trans (E.tensor_unit _ (E.left_unit _).symm)
  | tensor_assoc f g k => exact E.tensor_assoc _ _ _ _ _ _ _
  | interchanging f g k l => exact E.interchanging _ _ _ _ _ _ _ _ _ _
  | tensor_unitality X Y =>
    exact (E.tensor_unitality _ _ _).trans (congrArg E.id (Path.fold_append _ _ _ _ _).symm)
  | unit_composition L M =>
    exact (E.unit_composition _ _ _).trans (congrArg E.unit (Path.fold_append _ _ _ _ _).symm)
  | unit_identity A => exact E.unit_identity _
  | comp_l g _ ih => exact E.comp_congr (ih h.1 h'.1) rfl
  | comp_r f _ ih => exact E.comp_congr rfl (ih h.2.1 h'.2.1)
  | tensor_l g _ ih => exact E.tensor_congr (ih h.1 h'.1) rfl
  | tensor_r f _ ih => exact E.tensor_congr rfl (ih h.2.1 h'.2.1)

/-- The double functor from the free double category given by a morphism of
signatures of squares. -/
noncomputable def lift : DoubleCat.Hom (free Q) E where
  ob := m.ob
  V := ⟨Path.fold E.V m.ob m.V, fun _ => rfl, fun p q => Path.fold_append _ _ _ p q⟩
  H := ⟨Path.fold E.H m.ob m.H, fun _ => rfl, fun p q => Path.fold_append _ _ _ p q⟩
  sq := Quot.lift (fun a => (eval m a.1 a.2).1) (fun a b r => eval_eqv m r a.2 b.2)
  dom_sq f := by induction f using ind with | mk' t h => exact (eval m t h).2.1
  cod_sq f := by induction f using ind with | mk' t h => exact (eval m t h).2.2.1
  left_sq f := by induction f using ind with | mk' t h => exact (eval m t h).2.2.2.1
  right_sq f := by induction f using ind with | mk' t h => exact (eval m t h).2.2.2.2
  sq_id _ := rfl
  sq_unit _ := rfl
  sq_comp f g h h' := by
    induction f using ind with
    | mk' t ht => induction g using ind with
      | mk' t' ht' => exact congrArg (Quot.lift _ _) (comp_mk t t' ht ht' h)
  sq_tensor f g h h' := by
    induction f using ind with
    | mk' t ht => induction g using ind with
      | mk' t' ht' => exact congrArg (Quot.lift _ _) (tensor_mk t t' ht ht' h)

end lift

variable {E : DoubleCat.{u}}

/-- The morphism of signatures of squares of a double functor from the free
double category: its values on the generators. -/
def transpose (F : DoubleCat.Hom (free Q) E) : SqSig.Map Q E where
  ob := F.ob
  V x := F.V.map (Path.single x)
  H y := F.H.map (Path.single y)
  sq b := F.sq (gen b)
  dom_sq _ := (F.dom_sq _).trans (Path.fold_unique E.V F.ob F.V.map F.V.map_id F.V.map_comp _)
  cod_sq _ := (F.cod_sq _).trans (Path.fold_unique E.V F.ob F.V.map F.V.map_id F.V.map_comp _)
  left_sq _ := (F.left_sq _).trans (Path.fold_unique E.H F.ob F.H.map F.H.map_id F.H.map_comp _)
  right_sq _ :=
    (F.right_sq _).trans (Path.fold_unique E.H F.ob F.H.map F.H.map_id F.H.map_comp _)

theorem transpose_lift (m : SqSig.Map Q E) : transpose (lift m) = m :=
  SqSig.Map.ext' rfl (fun _ => heq_of_eq (E.V.id_comp _)) (fun _ => heq_of_eq (E.H.id_comp _))
    (fun _ => HEq.rfl)

theorem eval_transpose (F : DoubleCat.Hom (free Q) E) {A B C D : Q.Ob} (t : Term Q A B C D)
    (h : t.wf) : (eval (transpose F) t h).1 = F.sq (mk t h) := by
  have hV := fun {A B : Q.Ob} (p : Path Q.V A B) =>
    (Path.fold_unique E.V F.ob F.V.map F.V.map_id F.V.map_comp p).symm
  have hH := fun {A B : Q.Ob} (p : Path Q.H A B) =>
    (Path.fold_unique E.H F.ob F.H.map F.H.map_id F.H.map_comp p).symm
  induction t with
  | gen b => rfl
  | id X => exact (congrArg E.id (hV X)).trans (F.sq_id X).symm
  | unit L => exact (congrArg E.unit (hH L)).trans (F.sq_unit L).symm
  | comp f g ihf ihg =>
    have e : E.cod (F.sq (mk f h.1)) = E.dom (F.sq (mk g h.2.1)) := by
      rw [F.cod_sq, F.dom_sq]; exact congrArg _ h.2.2
    refine (E.comp_congr (h' := e) (ihf h.1) (ihg h.2.1)).trans ?_
    exact ((F.sq_comp (mk f h.1) (mk g h.2.1) h.2.2 e).symm.trans
      (congrArg F.sq (comp_mk f g h.1 h.2.1 h.2.2)))
  | tensor f g ihf ihg =>
    have e : E.right (F.sq (mk f h.1)) = E.left (F.sq (mk g h.2.1)) := by
      rw [F.right_sq, F.left_sq]; exact congrArg _ h.2.2
    refine (E.tensor_congr (h' := e) (ihf h.1) (ihg h.2.1)).trans ?_
    exact ((F.sq_tensor (mk f h.1) (mk g h.2.1) h.2.2 e).symm.trans
      (congrArg F.sq (tensor_mk f g h.1 h.2.1 h.2.2)))

/-- With `transpose_lift`, `Free_dbl ⊣ U_sq` as a bijection of hom-sets. -/
theorem lift_transpose (F : DoubleCat.Hom (free Q) E) : lift (transpose F) = F := by
  refine DoubleCat.Hom.ext' rfl
    (fun x => heq_of_eq (Path.fold_unique E.V F.ob F.V.map F.V.map_id F.V.map_comp x).symm)
    (fun x => heq_of_eq (Path.fold_unique E.H F.ob F.H.map F.H.map_id F.H.map_comp x).symm)
    (fun c => heq_of_eq ?_)
  induction c using ind with
  | mk' t h => exact eval_transpose F t h

end FreeSq

end DisCoLean.Double
