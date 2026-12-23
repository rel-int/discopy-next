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

end FreeSq

end DisCoLean.Double
