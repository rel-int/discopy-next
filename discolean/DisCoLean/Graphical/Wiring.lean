import DisCoLean.Graphical.Object
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Logic.Equiv.Option

/-!
# Tracing the wires of a bijection

A wiring is a bijection from where wires start to where they end. `trace X e`
joins each wire of the object term `X` at the end of `e` to the same wire at its
start, one wire at a time, and `loops X e` lists the variables of the closed
loops that this leaves.

The laws are those of a trace, on bijections that keep the labels:

* `trace_conj`, tightening; `trace_par`, strength;
* `trace_exchange`: the order in which wires are joined does not matter;
* `trace_direct`: wires that do not come back compose, with no loop;
* `trace_slide`, sliding, from the last two.
-/

namespace DisCoLean.Graphical.Wiring

universe u

variable {α : Type u} {A A' B B' C D : Type}

open Equiv

/-! ### One wire -/

/-- Join one wire. -/
def cut (e : A ⊕ Unit ≃ B ⊕ Unit) : A ≃ B :=
  removeNone ((optionEquivSumPUnit A).trans (e.trans (optionEquivSumPUnit B).symm))

theorem cut_inl {e : A ⊕ Unit ≃ B ⊕ Unit} {a : A} {b : B} (h : e (.inl a) = .inl b) :
    cut e a = b := by
  apply Option.some_injective
  exact (removeNone_some _ ⟨b, by simp [h]⟩).trans (by simp [h])

theorem cut_inr {e : A ⊕ Unit ≃ B ⊕ Unit} {a : A} {b : B} (h : e (.inl a) = .inr ())
    (h' : e (.inr ()) = .inl b) : cut e a = b := by
  apply Option.some_injective
  exact (removeNone_none _ (by simp [h])).trans (by simp [h'])

theorem cut_cases (e : A ⊕ Unit ≃ B ⊕ Unit) (a : A) :
    (e (.inl a) = .inl (cut e a)) ∨ (e (.inl a) = .inr () ∧ e (.inr ()) = .inl (cut e a)) := by
  rcases h : e (.inl a) with b | ⟨⟩
  · exact .inl (by rw [cut_inl h])
  · rcases h' : e (.inr ()) with b | ⟨⟩
    · exact .inr ⟨rfl, by rw [cut_inr h h']⟩
    · exact absurd (e.injective (h.trans h'.symm)) Sum.inl_ne_inr

/-- The loop that joining one wire closes, if any. -/
def loop (a : α) (e : A ⊕ Unit ≃ B ⊕ Unit) : Multiset α :=
  match e (.inr ()) with
  | .inl _ => 0
  | .inr _ => {a}

theorem loop_inl {a : α} {e : A ⊕ Unit ≃ B ⊕ Unit} {b : B} (h : e (.inr ()) = .inl b) :
    loop a e = 0 := by simp [loop, h]

theorem loop_inr {a : α} {e : A ⊕ Unit ≃ B ⊕ Unit} (h : e (.inr ()) = .inr ()) :
    loop a e = {a} := by simp [loop, h]

/-! ### The wires of an object term -/

/-- The wires of a tensor, the last ones apart. -/
def split {X Y : Type} (e : A ⊕ (X ⊕ Y) ≃ B ⊕ (X ⊕ Y)) : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y :=
  (sumAssoc A X Y).trans (e.trans (sumAssoc B X Y).symm)

/-- Join the wires of an object term. -/
def trace : (X : Obj α) → {A B : Type} → (A ⊕ X.Wire ≃ B ⊕ X.Wire) → (A ≃ B)
  | .of _, _, _, e => cut e
  | .unit, A, B, e => (sumEmpty A Empty).symm.trans (e.trans (sumEmpty B Empty))
  | .tensor X Y, _, _, e => trace X (trace Y (split e))

/-- The variables of the loops that joining the wires of an object term closes. -/
def loops : (X : Obj α) → {A B : Type} → (A ⊕ X.Wire ≃ B ⊕ X.Wire) → Multiset α
  | .of a, _, _, e => loop a e
  | .unit, _, _, _ => 0
  | .tensor X Y, _, _, e => loops Y (split e) + loops X (trace Y (split e))

/-- Two composites through the same bijection. -/
theorem through {P P' Q Q' : Type} {u u' : P ≃ P'} {v v' : Q ≃ Q'} (e : P' ≃ Q)
    (hu : ∀ p, u p = u' p) (hv : ∀ q, v q = v' q) :
    u.trans (e.trans v) = u'.trans (e.trans v') := by
  rw [Equiv.ext hu, Equiv.ext hv]

/-! ### Tightening -/

/-- A bijection between bijections of the other wires. -/
def conj {X : Type} (f : A' ≃ A) (g : B ≃ B') (e : A ⊕ X ≃ B ⊕ X) : A' ⊕ X ≃ B' ⊕ X :=
  (sumCongr f (.refl X)).trans (e.trans (sumCongr g (.refl X)))

theorem split_conj {X Y : Type} (f : A' ≃ A) (g : B ≃ B') (e : A ⊕ (X ⊕ Y) ≃ B ⊕ (X ⊕ Y)) :
    split (conj f g e) = conj (sumCongr f (.refl X)) (sumCongr g (.refl X)) (split e) :=
  through (u := (sumAssoc A' X Y).trans (sumCongr f (.refl _)))
    (u' := (sumCongr (sumCongr f (.refl X)) (.refl Y)).trans (sumAssoc A X Y))
    (v := (sumCongr g (.refl _)).trans (sumAssoc B' X Y).symm)
    (v' := (sumAssoc B X Y).symm.trans (sumCongr (sumCongr g (.refl X)) (.refl Y))) e
    (by rintro ((_ | _) | _) <;> rfl) (by rintro (_ | _ | _) <;> rfl)

theorem cut_conj (f : A' ≃ A) (g : B ≃ B') (e : A ⊕ Unit ≃ B ⊕ Unit) :
    cut (conj f g e) = f.trans ((cut e).trans g) := by
  refine Equiv.ext fun p => ?_
  rcases cut_cases e (f p) with h | ⟨h, h'⟩
  · exact cut_inl (by simp [conj, h])
  · exact cut_inr (by simp [conj, h]) (by simp [conj, h'])

theorem loop_conj (a : α) (f : A' ≃ A) (g : B ≃ B') (e : A ⊕ Unit ≃ B ⊕ Unit) :
    loop a (conj f g e) = loop a e := by
  rcases h : e (.inr ()) with b | ⟨⟩
  · exact (loop_inl (b := g b) (by simp [conj, h])).trans (loop_inl h).symm
  · exact (loop_inr (by simp [conj, h])).trans (loop_inr h).symm

theorem trace_conj : ∀ (X : Obj α) {A A' B B' : Type} (f : A' ≃ A) (g : B ≃ B')
    (e : A ⊕ X.Wire ≃ B ⊕ X.Wire),
    trace X (conj f g e) = f.trans ((trace X e).trans g) ∧ loops X (conj f g e) = loops X e
  | .of a, _, _, _, _, f, g, e => ⟨cut_conj f g e, loop_conj a f g e⟩
  | .unit, _, _, _, _, f, g, e => by
    refine ⟨Equiv.ext fun p => ?_, rfl⟩
    change sumEmpty _ Empty (Sum.map g id (e (.inl (f p)))) = g (sumEmpty _ Empty (e (.inl (f p))))
    rcases e (.inl (f p)) with b | b
    · rfl
    · exact b.elim
  | .tensor X Y, _, _, _, _, f, g, e => by
    have hY := trace_conj Y (sumCongr f (.refl X.Wire)) (sumCongr g (.refl X.Wire)) (split e)
    have hX := trace_conj X f g (trace Y (split e))
    simp only [trace, loops]
    erw [split_conj, hY.1, hY.2]
    exact ⟨hX.1, congrArg (_ + ·) hX.2⟩

/-! ### Strength -/

/-- A bijection beside one with wires to join. -/
def par {X : Type} (k : C ≃ D) (e : A ⊕ X ≃ B ⊕ X) : (C ⊕ A) ⊕ X ≃ (D ⊕ B) ⊕ X :=
  (sumAssoc C A X).trans ((sumCongr k e).trans (sumAssoc D B X).symm)

theorem split_par {X Y : Type} (k : C ≃ D) (e : A ⊕ (X ⊕ Y) ≃ B ⊕ (X ⊕ Y)) :
    split (par k e) = conj (sumAssoc C A X) (sumAssoc D B X).symm (par k (split e)) := by
  refine Equiv.ext ?_
  rintro (((c | a) | x) | y)
  · rfl
  · change (sumAssoc _ X Y).symm ((sumAssoc _ _ _).symm (.inr (e (.inl a)))) =
      Sum.map (sumAssoc D B X).symm id ((sumAssoc _ _ _).symm (.inr ((sumAssoc B X Y).symm (e (.inl a)))))
    rcases e (.inl a) with _ | _ | _ <;> rfl
  · change (sumAssoc _ X Y).symm ((sumAssoc _ _ _).symm (.inr (e (.inr (.inl x))))) =
      Sum.map (sumAssoc D B X).symm id
        ((sumAssoc _ _ _).symm (.inr ((sumAssoc B X Y).symm (e (.inr (.inl x))))))
    rcases e (.inr (.inl x)) with _ | _ | _ <;> rfl
  · change (sumAssoc _ X Y).symm ((sumAssoc _ _ _).symm (.inr (e (.inr (.inr y))))) =
      Sum.map (sumAssoc D B X).symm id
        ((sumAssoc _ _ _).symm (.inr ((sumAssoc B X Y).symm (e (.inr (.inr y))))))
    rcases e (.inr (.inr y)) with _ | _ | _ <;> rfl

theorem cut_par (k : C ≃ D) (e : A ⊕ Unit ≃ B ⊕ Unit) :
    cut (par k e) = sumCongr k (cut e) := by
  refine Equiv.ext ?_
  rintro (c | p)
  · exact cut_inl rfl
  · rcases cut_cases e p with h | ⟨h, h'⟩
    · exact cut_inl (by simp [par, h])
    · exact cut_inr (by simp [par, h]) (by simp [par, h'])

theorem loop_par (a : α) (k : C ≃ D) (e : A ⊕ Unit ≃ B ⊕ Unit) :
    loop a (par k e) = loop a e := by
  rcases h : e (.inr ()) with b | ⟨⟩
  · exact (loop_inl (b := .inr b) (by simp [par, h])).trans (loop_inl h).symm
  · exact (loop_inr (by simp [par, h])).trans (loop_inr h).symm

theorem trace_par : ∀ (X : Obj α) {A B C D : Type} (k : C ≃ D) (e : A ⊕ X.Wire ≃ B ⊕ X.Wire),
    trace X (par k e) = sumCongr k (trace X e) ∧ loops X (par k e) = loops X e
  | .of a, _, _, _, _, k, e => ⟨cut_par k e, loop_par a k e⟩
  | .unit, _, _, _, _, k, e => by
    refine ⟨Equiv.ext ?_, rfl⟩
    rintro (c | p)
    · rfl
    · change sumEmpty _ Empty ((sumAssoc _ _ Empty).symm (.inr (e (.inl p)))) =
        .inr (sumEmpty _ Empty (e (.inl p)))
      rcases e (.inl p) with b | b
      · rfl
      · exact b.elim
  | .tensor X Y, A, B, C, D, k, e => by
    have hY := trace_par Y k (split e)
    have hc := trace_conj Y (sumAssoc C A X.Wire) (sumAssoc D B X.Wire).symm (par k (split e))
    have hX := trace_par X k (trace Y (split e))
    simp only [trace, loops]
    erw [split_par, hc.1, hc.2, hY.1, hY.2]
    exact ⟨hX.1, congrArg (_ + ·) hX.2⟩

/-! ### Labels -/

/-- A bijection that keeps the labels. -/
def Labelled (l : A → α) (m : B → α) (e : A ≃ B) : Prop := ∀ p, m (e p) = l p

theorem Labelled.trans {l : A → α} {m : B → α} {n : C → α} {e : A ≃ B} {f : B ≃ C}
    (he : Labelled l m e) (hf : Labelled m n f) : Labelled l n (e.trans f) :=
  fun p => (hf _).trans (he p)

theorem Labelled.split {X Y : Type} {l : A → α} {m : B → α} {x : X → α} {y : Y → α}
    {e : A ⊕ (X ⊕ Y) ≃ B ⊕ (X ⊕ Y)}
    (h : Labelled (Sum.elim l (Sum.elim x y)) (Sum.elim m (Sum.elim x y)) e) :
    Labelled (Sum.elim (Sum.elim l x) y) (Sum.elim (Sum.elim m x) y) (split e) := by
  refine Labelled.trans (m := Sum.elim l (Sum.elim x y)) ?_
    (Labelled.trans (m := Sum.elim m (Sum.elim x y)) h ?_)
  · rintro ((_ | _) | _) <;> rfl
  · rintro (_ | _ | _) <;> rfl

theorem label_tensor (X Y : Obj α) : (Obj.tensor X Y).label = Sum.elim X.label Y.label := rfl

theorem Labelled.cut {l : A → α} {m : B → α} {a : α} {e : A ⊕ Unit ≃ B ⊕ Unit}
    (h : Labelled (Sum.elim l fun _ => a) (Sum.elim m fun _ => a) e) : Labelled l m (cut e) := by
  intro p
  have h3 := h (.inl p)
  have h4 := h (.inr ())
  rcases cut_cases e p with h1 | ⟨h1, h2⟩
  · rw [h1] at h3; exact h3
  · rw [h1] at h3; rw [h2] at h4; exact h4.trans h3

theorem Labelled.trace : ∀ (X : Obj α) {A B : Type} {l : A → α} {m : B → α}
    {e : A ⊕ X.Wire ≃ B ⊕ X.Wire}, Labelled (Sum.elim l X.label) (Sum.elim m X.label) e →
    Labelled l m (trace X e)
  | .of _, _, _, _, _, _, h => Labelled.cut h
  | .unit, _, _, l, m, e, h => fun p => by
    have := h (.inl p)
    change m (sumEmpty _ Empty (e (.inl p))) = l p
    rcases h1 : e (.inl p) with b | b
    · rw [h1] at this; exact this
    · exact b.elim
  | .tensor X Y, _, _, _, _, _, h =>
    Labelled.trace X (Labelled.trace Y (Labelled.split h))

/-! ### The order of the wires does not matter -/

/-- The last two of three summands, swapped. -/
def right (A X Y : Type) : (A ⊕ Y) ⊕ X ≃ (A ⊕ X) ⊕ Y :=
  (sumAssoc A Y X).trans ((sumCongr (.refl A) (sumComm Y X)).trans (sumAssoc A X Y).symm)

/-- A bijection with its last two groups of wires swapped. -/
def twist {X Y : Type} (e : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y) : (A ⊕ Y) ⊕ X ≃ (B ⊕ Y) ⊕ X :=
  (right A X Y).trans (e.trans (right B Y X))

theorem twist_twist {X Y : Type} (e : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y) : twist (twist e) = e :=
  (through (u := (right A Y X).trans (right A X Y)) (u' := .refl _)
    (v := (right B Y X).trans (right B X Y)) (v' := .refl _) e
    (by rintro ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl)).trans rfl

theorem Labelled.twist {X Y : Type} {l : A → α} {m : B → α} {x : X → α} {y : Y → α}
    {e : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y}
    (h : Labelled (Sum.elim (Sum.elim l x) y) (Sum.elim (Sum.elim m x) y) e) :
    Labelled (Sum.elim (Sum.elim l y) x) (Sum.elim (Sum.elim m y) x) (twist e) := by
  refine Labelled.trans (m := Sum.elim (Sum.elim l x) y) ?_
    (Labelled.trans (m := Sum.elim (Sum.elim m x) y) h ?_)
  · rintro ((_ | _) | _) <;> rfl
  · rintro ((_ | _) | _) <;> rfl

/-- Joining the wires of `Y` then those of `X`, or the other way around. -/
def Exchange (X Y : Obj α) : Prop :=
  ∀ {A B : Type} {l : A → α} {m : B → α} (e : (A ⊕ X.Wire) ⊕ Y.Wire ≃ (B ⊕ X.Wire) ⊕ Y.Wire),
    Labelled (Sum.elim (Sum.elim l X.label) Y.label) (Sum.elim (Sum.elim m X.label) Y.label) e →
    trace X (trace Y e) = trace Y (trace X (twist e)) ∧
    loops Y e + loops X (trace Y e) = loops X (twist e) + loops Y (trace X (twist e))

theorem Exchange.symm {X Y : Obj α} (h : Exchange X Y) : Exchange Y X := by
  intro A B l m e he
  have := h (twist e) he.twist
  rw [twist_twist] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem cut_cut {e : (A ⊕ Unit) ⊕ Unit ≃ (B ⊕ Unit) ⊕ Unit} {a : A} {b : B}
    (h : e (.inl (.inl a)) = .inl (.inl b) ∨
      (e (.inl (.inl a)) = .inl (.inr ()) ∧ e (.inl (.inr ())) = .inl (.inl b)) ∨
      (e (.inl (.inl a)) = .inr () ∧ e (.inr ()) = .inl (.inl b)) ∨
      (e (.inl (.inl a)) = .inl (.inr ()) ∧ e (.inl (.inr ())) = .inr () ∧
        e (.inr ()) = .inl (.inl b)) ∨
      (e (.inl (.inl a)) = .inr () ∧ e (.inr ()) = .inl (.inr ()) ∧
        e (.inl (.inr ())) = .inl (.inl b))) : cut (cut e) a = b := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
  · exact cut_inl (cut_inl h)
  · exact cut_inr (cut_inl h) (cut_inl h')
  · exact cut_inl (cut_inr h h')
  · exact cut_inr (cut_inl h) (cut_inr h' h'')
  · exact cut_inr (cut_inr h h') (cut_inl h'')

theorem cut_cut_cases (e : (A ⊕ Unit) ⊕ Unit ≃ (B ⊕ Unit) ⊕ Unit) (a : A) : ∃ b,
    e (.inl (.inl a)) = .inl (.inl b) ∨
      (e (.inl (.inl a)) = .inl (.inr ()) ∧ e (.inl (.inr ())) = .inl (.inl b)) ∨
      (e (.inl (.inl a)) = .inr () ∧ e (.inr ()) = .inl (.inl b)) ∨
      (e (.inl (.inl a)) = .inl (.inr ()) ∧ e (.inl (.inr ())) = .inr () ∧
        e (.inr ()) = .inl (.inl b)) ∨
      (e (.inl (.inl a)) = .inr () ∧ e (.inr ()) = .inl (.inr ()) ∧
        e (.inl (.inr ())) = .inl (.inl b)) := by
  refine ⟨cut (cut e) a, ?_⟩
  rcases cut_cases (cut e) a with h | ⟨h, h'⟩ <;> rcases cut_cases e (.inl a) with k | ⟨k, k'⟩
  · exact .inl (by rw [k, h])
  · exact .inr (.inr (.inl ⟨k, by rw [k', h]⟩))
  · rcases cut_cases e (.inr ()) with j | ⟨j, j'⟩
    · exact .inr (.inl ⟨by rw [k, h], by rw [j, h']⟩)
    · exact .inr (.inr (.inr (.inl ⟨by rw [k, h], j, by rw [j', h']⟩)))
  · rcases cut_cases e (.inr ()) with j | ⟨j, _⟩
    · exact .inr (.inr (.inr (.inr ⟨k, by rw [k', h], by rw [j, h']⟩)))
    · exact absurd (e.injective (k.trans j.symm)) (by simp)

theorem twist_ll {X Y : Type} (e : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y) (a : A) :
    twist e (.inl (.inl a)) = right B Y X (e (.inl (.inl a))) := rfl

theorem twist_lr {X Y : Type} (e : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y) (y : Y) :
    twist e (.inl (.inr y)) = right B Y X (e (.inr y)) := rfl

theorem twist_r {X Y : Type} (e : (A ⊕ X) ⊕ Y ≃ (B ⊕ X) ⊕ Y) (x : X) :
    twist e (.inr x) = right B Y X (e (.inl (.inr x))) := rfl

theorem cut_exchange (e : (A ⊕ Unit) ⊕ Unit ≃ (B ⊕ Unit) ⊕ Unit) :
    cut (cut e) = cut (cut (twist e)) := by
  refine Equiv.ext fun a => ?_
  obtain ⟨b, h⟩ := cut_cut_cases e a
  rw [cut_cut h]
  symm
  apply cut_cut
  rw [twist_ll, twist_lr, twist_r]
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
  · exact .inl (by rw [h]; rfl)
  · exact .inr (.inr (.inl ⟨by rw [h]; rfl, by rw [h']; rfl⟩))
  · exact .inr (.inl ⟨by rw [h]; rfl, by rw [h']; rfl⟩)
  · exact .inr (.inr (.inr (.inr ⟨by rw [h]; rfl, by rw [h']; rfl, by rw [h'']; rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨by rw [h]; rfl, by rw [h']; rfl, by rw [h'']; rfl⟩)))

theorem loop_exchange {a b : α} (e : (A ⊕ Unit) ⊕ Unit ≃ (B ⊕ Unit) ⊕ Unit)
    (hab : e (.inl (.inr ())) = .inr () → a = b) :
    loop b e + loop a (cut e) = loop a (twist e) + loop b (cut (twist e)) := by
  rcases hx : e (.inl (.inr ())) with (x | ⟨⟩) | ⟨⟩ <;>
    rcases hy : e (.inr ()) with (y | ⟨⟩) | ⟨⟩
  case inl.inr.inl.inr => exact absurd (e.injective (hx.trans hy.symm)) (by simp)
  case inr.inr => exact absurd (e.injective (hx.trans hy.symm)) (by simp)
  all_goals
    have tx := (twist_r e ()).trans (congrArg _ hx)
    have ty := (twist_lr e ()).trans (congrArg _ hy)
  · rw [loop_inl hy, loop_inl (cut_inl hx), loop_inl tx, loop_inl (cut_inl ty)]
  · rw [loop_inl hy, loop_inl (cut_inl hx), loop_inl tx, loop_inl (cut_inr ty tx)]
  · rw [loop_inr hy, loop_inl (cut_inl hx), loop_inl tx, loop_inr (cut_inl ty), add_comm]
  · rw [loop_inl hy, loop_inr (cut_inl hx), loop_inr tx, loop_inl (cut_inl ty), add_comm]
  · rw [loop_inr hy, loop_inr (cut_inl hx), loop_inr tx, loop_inr (cut_inl ty), add_comm]
  · rw [loop_inl hy, loop_inl (cut_inr hx hy), loop_inl tx, loop_inl (cut_inl ty)]
  · rw [loop_inl hy, loop_inr (cut_inr hx hy), loop_inl tx, loop_inr (cut_inr ty tx), hab hx]

theorem exchange_of (a b : α) : Exchange (.of a) (.of b) := by
  intro A B l m e he
  refine ⟨cut_exchange e, loop_exchange e fun h => ?_⟩
  exact (he (.inl (.inr ()))).symm.trans (congrArg (Sum.elim (Sum.elim m _) _) h)

theorem exchange_unit (Y : Obj α) : Exchange .unit Y := by
  intro A B l m e he
  have key : trace .unit (twist e) = conj (sumEmpty A Empty).symm (sumEmpty B Empty) e := by
    refine Equiv.ext ?_
    rintro (p | p)
    · change sumEmpty _ Empty (right B Y.Wire Empty (e (.inl (.inl p)))) =
        Sum.map (sumEmpty B Empty) id (e (.inl (.inl p)))
      rcases e (.inl (.inl p)) with (_ | b) | _
      · rfl
      · exact b.elim
      · rfl
    · change sumEmpty _ Empty (right B Y.Wire Empty (e (.inr p))) =
        Sum.map (sumEmpty B Empty) id (e (.inr p))
      rcases e (.inr p) with (_ | b) | _
      · rfl
      · exact b.elim
      · rfl
  have hc := trace_conj Y (sumEmpty A Empty).symm (sumEmpty B Empty) e
  rw [key, hc.1, hc.2]
  exact ⟨rfl, add_comm _ _⟩

theorem exchange_tensor {X₁ X₂ Y : Obj α} (h₁ : Exchange X₁ Y) (h₂ : Exchange X₂ Y) :
    Exchange (.tensor X₁ X₂) Y := by
  intro A B l m e he
  let e₁ : ((A ⊕ X₁.Wire) ⊕ X₂.Wire) ⊕ Y.Wire ≃ ((B ⊕ X₁.Wire) ⊕ X₂.Wire) ⊕ Y.Wire :=
    conj (sumAssoc A X₁.Wire X₂.Wire) (sumAssoc B X₁.Wire X₂.Wire).symm e
  have he₁ : Labelled (Sum.elim (Sum.elim (Sum.elim l X₁.label) X₂.label) Y.label)
      (Sum.elim (Sum.elim (Sum.elim m X₁.label) X₂.label) Y.label) e₁ := by
    refine Labelled.trans (m := Sum.elim (Sum.elim l (Sum.elim X₁.label X₂.label)) Y.label) ?_
      (Labelled.trans (m := Sum.elim (Sum.elim m (Sum.elim X₁.label X₂.label)) Y.label) he ?_)
    · rintro (((_ | _) | _) | _) <;> rfl
    · rintro ((_ | _ | _) | _) <;> rfl
  have hc := trace_conj Y (sumAssoc A X₁.Wire X₂.Wire) (sumAssoc B X₁.Wire X₂.Wire).symm e
  have hs : split (trace Y e) = trace Y e₁ := hc.1.symm
  have h2 := h₂ e₁ he₁
  have h1 := h₁ (trace X₂ (twist e₁)) (Labelled.trace X₂ he₁.twist)
  have ht : split (twist e) = conj (right A X₁.Wire Y.Wire) (right B Y.Wire X₁.Wire) (twist e₁) :=
    through (u := (sumAssoc _ _ _).trans (right A (X₁.Wire ⊕ X₂.Wire) Y.Wire))
      (u' := (sumCongr (right A X₁.Wire Y.Wire) (.refl X₂.Wire)).trans
        ((right (A ⊕ X₁.Wire) X₂.Wire Y.Wire).trans (sumCongr (sumAssoc A X₁.Wire X₂.Wire) (.refl _))))
      (v := (right B Y.Wire (X₁.Wire ⊕ X₂.Wire)).trans (sumAssoc _ _ _).symm)
      (v' := (sumCongr (sumAssoc B X₁.Wire X₂.Wire).symm (.refl _)).trans
        ((right (B ⊕ X₁.Wire) Y.Wire X₂.Wire).trans (sumCongr (right B Y.Wire X₁.Wire) (.refl X₂.Wire))))
      e (by rintro (((_ | _) | _) | _) <;> rfl) (by rintro ((_ | _ | _) | _) <;> rfl)
  have hd := trace_conj X₂ (right A X₁.Wire Y.Wire) (right B Y.Wire X₁.Wire) (twist e₁)
  have hl : loops Y e = loops Y e₁ := hc.2.symm
  have t1 : trace X₂ (split (twist e)) = twist (trace X₂ (twist e₁)) := by rw [ht]; exact hd.1
  have t2 : loops X₂ (split (twist e)) = loops X₂ (twist e₁) := by rw [ht]; exact hd.2
  constructor
  · change trace X₁ (trace X₂ (split (trace Y e))) = trace Y (trace X₁ (trace X₂ (split (twist e))))
    rw [hs, h2.1, h1.1, t1]
  · change loops Y e + (loops X₂ (split (trace Y e)) + loops X₁ (trace X₂ (split (trace Y e)))) =
      (loops X₂ (split (twist e)) + loops X₁ (trace X₂ (split (twist e)))) +
        loops Y (trace X₁ (trace X₂ (split (twist e))))
    rw [hs, hl, t1, t2, ← add_assoc, h2.2, h2.1, add_assoc, h1.2, add_assoc]

theorem trace_exchange : ∀ X Y : Obj α, Exchange X Y := by
  have atom : ∀ (a : α) (Y : Obj α), Exchange Y (.of a) := by
    intro a Y
    induction Y with
    | of b => exact exchange_of b a
    | unit => exact exchange_unit _
    | tensor _ _ h₁ h₂ => exact exchange_tensor h₁ h₂
  intro X Y
  induction X with
  | of a => exact Exchange.symm (atom a Y)
  | unit => exact exchange_unit Y
  | tensor _ _ h₁ h₂ => exact exchange_tensor h₁ h₂

/-! ### Wires that do not come back -/

theorem trace_direct : ∀ (X : Obj α) {A B : Type} (e : A ⊕ X.Wire ≃ B ⊕ X.Wire),
    (∀ x, ∃ b, e (.inr x) = .inl b) → loops X e = 0 ∧
    ∀ a b, (e (.inl a) = .inl b ∨ ∃ x, e (.inl a) = .inr x ∧ e (.inr x) = .inl b) → trace X e a = b
  | .of _, _, _, e, h => by
    obtain ⟨b, hb⟩ := h ()
    refine ⟨loop_inl hb, ?_⟩
    rintro a b (h | ⟨⟨⟩, h, h'⟩)
    · exact cut_inl h
    · exact cut_inr h h'
  | .unit, _, _, e, _ => by
    refine ⟨rfl, ?_⟩
    rintro a b (h | ⟨x, _⟩)
    · change sumEmpty _ Empty (e (.inl a)) = b
      rw [h]; rfl
    · exact x.elim
  | .tensor X Y, A, B, e, h => by
    have s1 : ∀ p b, e p = .inl b → (sumAssoc B X.Wire Y.Wire).symm (e p) = .inl (.inl b) :=
      fun p b h => by rw [h]; rfl
    have hY := trace_direct Y (split e) fun y => by
      obtain ⟨b, hb⟩ := h (.inr y)
      exact ⟨.inl b, s1 _ _ hb⟩
    have hx : ∀ x b, e (.inr (.inl x)) = .inl b → trace Y (split e) (.inr x) = .inl b :=
      fun x b hb => hY.2 _ _ (.inl (s1 _ _ hb))
    have hX := trace_direct X (trace Y (split e)) fun x => by
      obtain ⟨b, hb⟩ := h (.inl x)
      exact ⟨b, hx x b hb⟩
    refine ⟨by change loops Y _ + loops X _ = 0; rw [hY.1, hX.1, add_zero], ?_⟩
    rintro a b (h1 | ⟨x | y, h1, h2⟩)
    · exact hX.2 _ _ (.inl (hY.2 _ _ (.inl (s1 _ _ h1))))
    · refine hX.2 _ _ (.inr ⟨x, hY.2 _ _ (.inl ?_), hx x b h2⟩)
      change (sumAssoc B X.Wire Y.Wire).symm (e (.inl a)) = _
      rw [h1]; rfl
    · refine hX.2 _ _ (.inl (hY.2 _ _ (.inr ⟨y, ?_, s1 _ _ h2⟩)))
      change (sumAssoc B X.Wire Y.Wire).symm (e (.inl a)) = _
      rw [h1]; rfl

/-- Yanking. -/
theorem trace_yank (X : Obj α) :
    trace X (sumComm X.Wire X.Wire) = .refl _ ∧ loops X (sumComm X.Wire X.Wire) = 0 := by
  have h := trace_direct X (sumComm X.Wire X.Wire) fun x => ⟨x, rfl⟩
  exact ⟨Equiv.ext fun x => h.2 x x (.inr ⟨x, rfl, rfl⟩), h.1⟩

/-! ### Around a trace -/

/-- Join the wires of `X` in `e`, which is `e'` between `pre` and `post`: a start of
`e` is either one of `e'` or goes to an end of `e` without meeting `X`. -/
theorem trace_along : ∀ (X : Obj α) {P P' Q Q' : Type} {e : P ⊕ X.Wire ≃ Q ⊕ X.Wire}
    {e' : P' ⊕ X.Wire ≃ Q' ⊕ X.Wire} (pre : P → P' ⊕ Q) (post : Q' → Q),
    (∀ p, e (.inl p) = Sum.elim (fun p' => Sum.map post id (e' (.inl p'))) .inl (pre p)) →
    (∀ x, e (.inr x) = Sum.map post id (e' (.inr x))) →
    (∀ p, trace X e p = Sum.elim (fun p' => post (trace X e' p')) id (pre p)) ∧
    loops X e = loops X e'
  | .of a, P, P', Q, Q', e, e', pre, post, h, k => by
    replace k := k ()
    constructor
    · intro p
      have hp := h p
      rcases hq : pre p with p' | q <;> rw [hq] at hp
      · rcases cut_cases e' p' with h1 | ⟨h1, h2⟩
        · exact cut_inl (hp.trans (congrArg (Sum.map post id) h1))
        · exact cut_inr (hp.trans (congrArg (Sum.map post id) h1))
            (k.trans (congrArg (Sum.map post id) h2))
      · exact cut_inl hp
    · rcases h1 : e' (.inr ()) with b | ⟨⟩
      · exact (loop_inl (k.trans (congrArg (Sum.map post id) h1))).trans (loop_inl h1).symm
      · exact (loop_inr (k.trans (congrArg (Sum.map post id) h1))).trans (loop_inr h1).symm
  | .unit, P, P', Q, Q', e, e', pre, post, h, _ => by
    refine ⟨fun p => ?_, rfl⟩
    change sumEmpty _ Empty (e (.inl p)) = _
    rw [h p]
    rcases pre p with p' | q
    · change sumEmpty _ Empty (Sum.map post id (e' (.inl p'))) =
        post (sumEmpty _ Empty (e' (.inl p')))
      rcases e' (.inl p') with b | b
      · rfl
      · exact b.elim
    · rfl
  | .tensor X Y, P, P', Q, Q', e, e', pre, post, h, k => by
    have key : ∀ q : Q' ⊕ (X.Wire ⊕ Y.Wire), (sumAssoc Q X.Wire Y.Wire).symm (Sum.map post id q) =
        Sum.map (Sum.map post id) id ((sumAssoc Q' X.Wire Y.Wire).symm q) := by
      rintro (_ | _ | _) <;> rfl
    have hY := trace_along Y (e := split e) (e' := split e')
      (Sum.elim (fun p => Sum.map .inl .inl (pre p)) fun x => .inl (.inr x)) (Sum.map post id)
      (by
        rintro (p | x)
        · refine (congrArg (sumAssoc Q X.Wire Y.Wire).symm (h p)).trans ?_
          rcases hp : pre p with p' | q
          · exact (key _).trans (by simp only [Sum.elim_inl, hp]; rfl)
          · simp only [Sum.elim_inl, hp]; rfl
        · exact (congrArg (sumAssoc Q X.Wire Y.Wire).symm (k (.inl x))).trans (key _))
      (fun y => (congrArg (sumAssoc Q X.Wire Y.Wire).symm (k (.inr y))).trans (key _))
    have hX := trace_along X (e := trace Y (split e)) (e' := trace Y (split e')) pre post
      (fun p => (hY.1 (.inl p)).trans (by simp only [Sum.elim_inl]; rcases pre p with _ | _ <;> rfl))
      (fun x => hY.1 (.inr x))
    exact ⟨hX.1, congrArg₂ (· + ·) hY.2 hX.2⟩

/-! ### Sliding -/

/-- `P` then `Q`, along the wires of `Y`. -/
def slide {X Y : Type} (P : A ⊕ X ≃ B ⊕ Y) (Q : C ⊕ Y ≃ D ⊕ X) : (A ⊕ C) ⊕ X ≃ (B ⊕ D) ⊕ X :=
  (right A X C).trans <| (sumCongr P (.refl C)).trans <| (sumAssoc B Y C).trans <|
    (sumCongr (.refl B) ((sumComm Y C).trans Q)).trans (sumAssoc B D X).symm

/-- `P` and `Q` side by side, the wires of `X` and `Y` to join. -/
def beside {X Y : Type} (P : A ⊕ X ≃ B ⊕ Y) (Q : C ⊕ Y ≃ D ⊕ X) :
    ((A ⊕ C) ⊕ X) ⊕ Y ≃ ((B ⊕ D) ⊕ X) ⊕ Y :=
  (sumCongr (right A X C) (.refl Y)).trans <| (sumAssoc (A ⊕ X) C Y).trans <|
    (sumCongr P Q).trans <| (sumAssoc (B ⊕ Y) D X).symm.trans <|
      (sumCongr (right B D Y) (.refl X)).trans (right (B ⊕ D) X Y)

theorem trace_beside (Y : Obj α) {X : Type} (P : A ⊕ X ≃ B ⊕ Y.Wire) (Q : C ⊕ Y.Wire ≃ D ⊕ X) :
    trace Y (beside P Q) = slide P Q ∧ loops Y (beside P Q) = 0 := by
  let R : (B ⊕ Y.Wire) ⊕ (D ⊕ X) → ((B ⊕ D) ⊕ X) ⊕ Y.Wire := fun q =>
    right (B ⊕ D) X Y.Wire (Sum.map (right B D Y.Wire) id ((sumAssoc (B ⊕ Y.Wire) D X).symm q))
  have hQ : ∀ q, R (.inr q) = .inl ((sumAssoc B D X).symm (.inr q)) := by
    rintro (d | x) <;> rfl
  have h := trace_direct Y (beside P Q) fun y => ⟨_, hQ (Q (.inr y))⟩
  have hP : ∀ (s : (A ⊕ C) ⊕ X) (p : A ⊕ X), beside P Q (.inl s) = R (.inl (P p)) →
      slide P Q s = (sumAssoc B D X).symm (Sum.map id ((sumComm Y.Wire C).trans Q)
        (sumAssoc B Y.Wire C (.inl (P p)))) → trace Y (beside P Q) s = slide P Q s := by
    intro s p h1 h2
    apply h.2
    rw [h1, h2]
    rcases P p with b | y
    · exact .inl rfl
    · exact .inr ⟨y, rfl, hQ (Q (.inr y))⟩
  refine ⟨Equiv.ext ?_, h.1⟩
  rintro ((a | c) | x)
  · exact hP _ (.inl a) rfl rfl
  · exact h.2 _ _ (.inl (hQ (Q (.inl c))))
  · exact hP _ (.inr x) rfl rfl

theorem twist_beside {X Y : Type} (P : A ⊕ X ≃ B ⊕ Y) (Q : C ⊕ Y ≃ D ⊕ X) :
    twist (beside P Q) = conj (sumCongr (sumComm A C) (.refl Y)) (sumCongr (sumComm D B) (.refl Y))
      (beside Q P) := by
  refine Equiv.ext ?_
  have key : ∀ q : (B ⊕ Y) ⊕ (D ⊕ X), right (B ⊕ D) Y X (right (B ⊕ D) X Y
      (Sum.map (right B D Y) id ((sumAssoc (B ⊕ Y) D X).symm q))) =
      Sum.map (Sum.map (sumComm D B) id) id (right (D ⊕ B) Y X (Sum.map (right D B X) id
        ((sumAssoc (D ⊕ X) B Y).symm (sumComm _ _ q)))) := by
    rintro ((_ | _) | (_ | _)) <;> rfl
  rintro (((a | c) | y) | x)
  · exact key (.inl (P (.inl a)))
  · exact key (.inr (Q (.inl c)))
  · exact key (.inr (Q (.inr y)))
  · exact key (.inl (P (.inr x)))

/-- Sliding. -/
theorem trace_slide (X Y : Obj α) {l : A → α} {m : B → α} {n : C → α} {k : D → α}
    (P : A ⊕ X.Wire ≃ B ⊕ Y.Wire) (Q : C ⊕ Y.Wire ≃ D ⊕ X.Wire)
    (hP : Labelled (Sum.elim l X.label) (Sum.elim m Y.label) P)
    (hQ : Labelled (Sum.elim n Y.label) (Sum.elim k X.label) Q) :
    trace X (slide P Q) = (sumComm A C).trans ((trace Y (slide Q P)).trans (sumComm D B)) ∧
    loops X (slide P Q) = loops Y (slide Q P) := by
  have hl : Labelled (Sum.elim (Sum.elim (Sum.elim l n) X.label) Y.label)
      (Sum.elim (Sum.elim (Sum.elim m k) X.label) Y.label) (beside P Q) := by
    have key : ∀ q : (B ⊕ Y.Wire) ⊕ (D ⊕ X.Wire),
        Sum.elim (Sum.elim (Sum.elim m k) X.label) Y.label (right (B ⊕ D) X.Wire Y.Wire
          (Sum.map (right B D Y.Wire) id ((sumAssoc (B ⊕ Y.Wire) D X.Wire).symm q))) =
        Sum.elim (Sum.elim m Y.label) (Sum.elim k X.label) q := by
      rintro ((_ | _) | (_ | _)) <;> rfl
    rintro (((a | c) | x) | y)
    · exact (key (.inl (P _))).trans (hP (.inl a))
    · exact (key (.inr (Q _))).trans (hQ (.inl c))
    · exact (key (.inl (P _))).trans (hP (.inr x))
    · exact (key (.inr (Q _))).trans (hQ (.inr y))
  have h := trace_exchange X Y (beside P Q) hl
  obtain ⟨h1, h2⟩ := trace_beside Y P Q
  obtain ⟨h3, h4⟩ := trace_beside X Q P
  have hc := trace_conj X (sumCongr (sumComm A C) (.refl Y.Wire))
    (sumCongr (sumComm D B) (.refl Y.Wire)) (beside Q P)
  have hd := trace_conj Y (sumComm A C) (sumComm D B) (slide Q P)
  rw [h1, h2, twist_beside, hc.1, hc.2, h3, h4, zero_add, zero_add] at h
  exact ⟨h.1.trans hd.1, h.2.trans hd.2⟩

end DisCoLean.Graphical.Wiring
