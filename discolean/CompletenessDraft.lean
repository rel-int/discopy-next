import DisCoLean.Peirce.Beta.Completeness
import DisCoLean.Peirce.Beta.Theory
import DisCoLean.Peirce.Beta.Signature
import DisCoLean.Peirce.Beta.Translation
import DisCoLean.Peirce.Beta.Mathlib

/-!
# Draft: the completeness of the calculus, on what the stack has yet to prove

Everything from Proposition 8.5 to Theorem 3.2 of arXiv:2401.07055 and its
corollary through Mathlib, proved from the statements that the calculus, the
theories and the Henkin pull requests have announced and not yet pushed. Each
is an `axiom` here, under a heading `PENDING`, so this file is outside the
library, nothing imports it and `Audit.lean` does not read it: it proves
nothing until they are theorems. It goes away when its proofs move to
`DisCoLean/Peirce/Beta/Completeness.lean` on those theorems.

Check it with `lake env lean CompletenessDraft.lean`, which ends by printing
the axioms that `complete_bounded` depends on.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

namespace Diagram

variable {I : Theory S} {n m k l n' m' : ℕ}

/-! ## PENDING from PR 1 -/

axiom IsMap (I : Theory S) {n m : ℕ} (k : Diagram S n m) : Prop
axiom seq_id (c : Diagram S n m) : c ⨾ id .white m ≈[I] c
/-- PR 2's name, on PR 1's structure. -/
axiom Le.closed_le_empty (c : Diagram S 0 0) : c ≲[I] empty .white
axiom IsMap.copy {k : Diagram S n m} (h : IsMap I k) :
    k ⨾ copy .white m ≈[I] copy .white n ⨾ (k ⊗ k)
axiom IsMap.discard {k : Diagram S n m} (h : IsMap I k) :
    k ⨾ discard .white m ≈[I] discard .white n
axiom IsMap.dagger_seq {k : Diagram S n m} (h : IsMap I k) : k.dagger ⨾ k ≲[I] id .white m
axiom IsMap.seq_dagger {k : Diagram S n m} (h : IsMap I k) : id .white n ≲[I] k ⨾ k.dagger
axiom IsMap.seq_cut {k : Diagram S n m} (h : IsMap I k) (c : Diagram S m l) :
    k ⨾ c.cut ≈[I] (k ⨾ c).cut
axiom IsMap.empty : IsMap I (empty .white : Diagram S 0 0)
axiom IsMap.prod {N M' : ℕ} {k : Diagram S n m} {l : Diagram S n' m'} (hk : IsMap I k)
    (hl : IsMap I l) (hn : N = n + n') (hm : M' = m + m') : IsMap I (prod .white k l hn hm)
axiom bend {o : ℕ} (p : Diagram S 0 o) (q : Diagram S o 0) :
    p ⨾ q ≲[I] cap .white o ⨾ prod .white p.dagger q rfl rfl

/-! ## Mine -/

/-- A theory derives a closed diagram. -/
local notation:50 "⊢[" I "] " a => Le I (Diagram.empty Region.white) a

theorem empty_seq (c : Diagram S 0 m) : empty .white ⨾ c ≈[I] c := Equiv.equation (.id_seq c)

theorem seq_empty (c : Diagram S n 0) : c ⨾ empty .white ≈[I] c := seq_id c

theorem seq_assoc (a : Diagram S n k) (b : Diagram S k l) (c : Diagram S l m) :
    a ⨾ b ⨾ c ≈[I] a ⨾ (b ⨾ c) := Equiv.equation (.seq_assoc a b c)

theorem interchange {k' : ℕ} (a : Diagram S n k) (b : Diagram S n' k') (c : Diagram S k m)
    (d : Diagram S k' m') : (a ⊗ b) ⨾ (c ⊗ d) ≈[I] (a ⨾ c) ⊗ (b ⨾ d) :=
  Equiv.equation (.interchange a b c d)

theorem seq_wire (c : Diagram S n 1) : c ⨾ wire .white ≈[I] c :=
  (Equiv.seq .white (.refl c) (Equiv.equation (.empty_prod (wire .white) rfl rfl)).symm).trans
    (seq_id c)

/-- A theory derives the composition of two closed diagrams when it derives
both. -/
theorem derives_seq {a b : Diagram S 0 0} : (⊢[I] a ⨾ b) ↔ (⊢[I] a) ∧ (⊢[I] b) := by
  constructor
  · intro h
    exact ⟨h.trans ((Le.seq .white (.refl a) (Le.closed_le_empty b)).trans (seq_empty a).1),
      h.trans ((Le.seq .white (Le.closed_le_empty a) (.refl b)).trans (empty_seq b).1)⟩
  · rintro ⟨ha, hb⟩
    exact (empty_seq (empty .white)).2.trans (.seq .white ha hb)

/-- The tensor of two closed diagrams is their composition. -/
theorem scalar_prod (a b : Diagram S 0 0) : prod .white a b rfl rfl ≈[I] a ⨾ b := by
  have h₁ : (a ⊗ empty .white) ⨾ (empty .white ⊗ b) ≈[I] (a ⨾ empty .white) ⊗ (empty .white ⨾ b) :=
    interchange _ _ _ _
  have h₂ : (a ⊗ empty .white) ≈[I] a := Equiv.equation (.prod_empty a)
  have h₃ : prod .white (empty .white) b rfl rfl ≈[I] b := Equiv.equation (.empty_prod b rfl rfl)
  exact ((Equiv.prod .white rfl rfl (seq_empty a) (empty_seq b)).symm.trans h₁.symm).trans
    (Equiv.seq .white h₂ h₃)

theorem derives_prod {a b : Diagram S 0 0} :
    (⊢[I] prod .white a b rfl rfl) ↔ (⊢[I] a) ∧ (⊢[I] b) := by
  rw [← derives_seq]
  exact ⟨fun h => h.trans (scalar_prod a b).1, fun h => h.trans (scalar_prod a b).2⟩

/-- Two maps out of nothing are equivalent when the theory derives that they
meet. -/
theorem derives_iff_of_isMap {k l : Diagram S 0 n} (hk : IsMap I k) (hl : IsMap I l) :
    (⊢[I] k ⨾ l.dagger) ↔ k ≈[I] l := by
  have key : ∀ {k l : Diagram S 0 n}, IsMap I l → (⊢[I] k ⨾ l.dagger) → l ≲[I] k := by
    intro k l hl h
    calc l ≲[I] empty .white ⨾ l := (empty_seq l).2
      _ ≲[I] (k ⨾ l.dagger) ⨾ l := .seq .white h (.refl l)
      _ ≲[I] k ⨾ (l.dagger ⨾ l) := (seq_assoc _ _ _).1
      _ ≲[I] k ⨾ id .white n := .seq .white (.refl k) hl.dagger_seq
      _ ≲[I] k := (seq_id k).1
  constructor
  · intro h
    have h' := h.dagger
    rw [dagger_seq, dagger_dagger] at h'
    exact ⟨key hk h', key hl h⟩
  · intro h
    exact hk.seq_dagger.trans (.seq .white (.refl k) h.1.dagger)

theorem vec_isMap {a : Fin n → Diagram S 0 1} (h : ∀ i, IsMap I (a i)) : IsMap I (vec a) := by
  induction n with
  | zero => exact IsMap.empty
  | succ n ih => exact IsMap.prod (ih fun i => h i.castSucc) (h _) rfl rfl

theorem vec_copy {a : Fin n → Diagram S 0 1} (h : ∀ i, IsMap I (a i)) :
    vec a ⨾ copy .white n ≈[I] vec a ⊗ vec a :=
  (vec_isMap h).copy.trans (empty_seq _)

theorem vec_proj {a : Fin n → Diagram S 0 1} (h : ∀ i, IsMap I (a i)) (i : Fin n) :
    vec a ⨾ proj i ≈[I] a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have ha : ∀ j : Fin n, IsMap I ((a ∘ Fin.castSucc) j) := fun j => h j.castSucc
    unfold proj
    split_ifs with hi
    · subst hi
      calc vec a ⨾ (discard .white n ⊗ gen .white .wire)
          ≈[I] (vec (a ∘ Fin.castSucc) ⨾ discard .white n) ⊗ (a (Fin.last n) ⨾ wire .white) :=
            interchange _ _ _ _
        _ ≈[I] prod .white (empty .white) (a (Fin.last n)) rfl rfl :=
            .prod .white rfl rfl (vec_isMap ha).discard (seq_wire _)
        _ ≈[I] a (Fin.last n) := Equiv.equation (.empty_prod _ rfl rfl)
    · calc vec a ⨾ (proj (i.castPred hi) ⊗ discard .white 1)
          ≈[I] (vec (a ∘ Fin.castSucc) ⨾ proj (i.castPred hi))
            ⊗ (a (Fin.last n) ⨾ discard .white 1) := interchange _ _ _ _
        _ ≈[I] a i ⊗ empty .white := by
            refine .prod .white rfl rfl ?_ (h (Fin.last n)).discard
            simpa using ih ha (i.castPred hi)
        _ ≈[I] a i := Equiv.equation (.prod_empty _)

/-- A vector of maps through a wiring is the vector the wiring selects. -/
theorem vec_select {a : Fin n → Diagram S 0 1} (h : ∀ i, IsMap I (a i)) (f : Fin m → Fin n) :
    vec a ⨾ select f ≈[I] vec (a ∘ f) := by
  induction m with
  | zero => exact (vec_isMap h).discard
  | succ m ih =>
    calc vec a ⨾ select f
        ≈[I] (vec a ⨾ copy .white n) ⨾ (select (f ∘ Fin.castSucc) ⊗ proj (f (Fin.last m))) :=
          (seq_assoc _ _ _).symm
      _ ≈[I] (vec a ⊗ vec a) ⨾ (select (f ∘ Fin.castSucc) ⊗ proj (f (Fin.last m))) :=
          .seq .white (vec_copy h) (.refl _)
      _ ≈[I] (vec a ⨾ select (f ∘ Fin.castSucc)) ⊗ (vec a ⨾ proj (f (Fin.last m))) :=
          interchange _ _ _ _
      _ ≈[I] vec (a ∘ f) := .prod .white rfl rfl (ih _) (vec_proj h _)

/-- A theory derives that two vectors of maps meet when their constants are
equivalent. -/
theorem derives_vec {a b : Fin n → Diagram S 0 1} (ha : ∀ i, IsMap I (a i))
    (hb : ∀ i, IsMap I (b i)) : (⊢[I] vec a ⨾ (vec b).dagger) ↔ ∀ i, a i ≈[I] b i := by
  rw [derives_iff_of_isMap (vec_isMap ha) (vec_isMap hb)]
  exact ⟨fun h i => ((vec_proj ha i).symm.trans (.seq .white h (.refl _))).trans (vec_proj hb i),
    vec_equiv⟩

/-- A cut goes through the maps that close a diagram (Proposition 6.4). -/
theorem cut_seq_dagger_of_isMap {l : Diagram S 0 m} (hl : IsMap I l) (u : Diagram S n m) :
    (u ⨾ l.dagger).cut ≈[I] u.cut ⨾ l.dagger := by
  have h := (hl.seq_cut u.dagger).dagger
  simp only [dagger_seq, dagger_cut, dagger_dagger] at h
  exact h.symm

theorem close_cut {x : Fin n → Diagram S 0 1} (hx : ∀ i, IsMap I (x i))
    {y : Fin m → Diagram S 0 1} (hy : ∀ j, IsMap I (y j)) (c : Diagram S n m) :
    (close x c y).cut ≈[I] close x c.cut y :=
  (cut_seq_dagger_of_isMap (vec_isMap hy) (vec x ⨾ c)).trans
    (.seq .white ((vec_isMap hx).seq_cut c).symm (.refl _))

theorem close_comp (x : Fin n → Diagram S 0 1) (c : Diagram S n k) (d : Diagram S k m)
    (y : Fin m → Diagram S 0 1) :
    close x (c ⨾ d) y ≈[I] (vec x ⨾ c) ⨾ (d ⨾ (vec y).dagger) :=
  (Equiv.seq .white (seq_assoc _ _ _).symm (.refl _)).trans (seq_assoc _ _ _)

theorem seq_mid {p : Diagram S n k} {u : Diagram S k l} {v : Diagram S l k} {q : Diagram S k m}
    (h : u ⨾ v ≲[I] id .white k) : (p ⨾ u) ⨾ (v ⨾ q) ≲[I] p ⨾ q :=
  calc (p ⨾ u) ⨾ (v ⨾ q) ≲[I] p ⨾ (u ⨾ (v ⨾ q)) := (seq_assoc p u (v ⨾ q)).1
    _ ≲[I] p ⨾ ((u ⨾ v) ⨾ q) := .seq .white (.refl p) (seq_assoc u v q).2
    _ ≲[I] p ⨾ (id .white k ⨾ q) := .seq .white (.refl p) (.seq .white h (.refl q))
    _ ≲[I] p ⨾ q := .seq .white (.refl p) (Equiv.equation (.id_seq q)).1

theorem close_tensor (x : Fin (n + n') → Diagram S 0 1) (c : Diagram S n m)
    (d : Diagram S n' m') (y : Fin (m + m') → Diagram S 0 1) :
    close x (c ⊗ d) y ≈[I] prod .white (close (fun i => x (Fin.castAdd n' i)) c
      fun j => y (Fin.castAdd m' j)) (close (fun i => x (Fin.natAdd n i)) d
      fun j => y (Fin.natAdd m j)) rfl rfl := by
  have hx : vec x ≈[I] vec (fun i => x (Fin.castAdd n' i)) ⊗ vec fun i => x (Fin.natAdd n i) :=
    (Equiv.of_eq (congrArg vec Fin.append_castAdd_natAdd.symm)).trans (vec_append _ _)
  have hy : vec y ≈[I] vec (fun j => y (Fin.castAdd m' j)) ⊗ vec fun j => y (Fin.natAdd m j) :=
    (Equiv.of_eq (congrArg vec Fin.append_castAdd_natAdd.symm)).trans (vec_append _ _)
  exact ((Equiv.seq .white ((Equiv.seq .white hx (.refl _)).trans (interchange _ _ _ _))
    hy.dagger).trans (interchange _ _ _ _))

/-! ## The Henkin interpretation -/

/-- The constants of a theory, its maps `0 → 1`, up to its equivalence. -/
def constants (I : Theory S) : Setoid {k : Diagram S 0 1 // IsMap I k} where
  r k l := k.1 ≈[I] l.1
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

/-- The domain of the Henkin interpretation. -/
def Henkin (I : Theory S) : Type := Quotient (constants I)

/-- A constant of each element. -/
noncomputable def rep (q : Henkin I) : Diagram S 0 1 := (Quotient.out q).1

theorem rep_isMap (q : Henkin I) : IsMap I (rep q) := (Quotient.out q).2

theorem rep_mk (k : {k : Diagram S 0 1 // IsMap I k}) :
    rep (Quotient.mk (constants I) k) ≈[I] k.1 :=
  Quotient.mk_out (s := constants I) k

theorem rep_equiv_iff {p q : Henkin I} : (rep p ≈[I] rep q) ↔ p = q :=
  ⟨fun h => by
    rw [← Quotient.out_eq p, ← Quotient.out_eq q]
    exact Quotient.sound (s := constants I) h, fun h => h ▸ .refl _⟩

/-- The Henkin interpretation of a theory (Definition 8.4): a box holds of
two vectors of constants when the theory derives the closed diagram. -/
noncomputable def henkin (I : Theory S) : Model S (Henkin I) where
  rel R x y := ⊢[I] close (fun i => rep (x i)) (box R) fun j => rep (y j)

/-- A diagram holds in the Henkin interpretation of what the theory derives
of it. -/
def Holds (I : Theory S) (c : Diagram S n m) : Prop :=
  ∀ (x : Fin n → Henkin I) (y : Fin m → Henkin I),
    sem (henkin I) c x y ↔ ⊢[I] close (fun i => rep (x i)) c fun j => rep (y j)

/-- Witnesses of every arity (Lemma G.8). -/
def Witnessed (I : Theory S) : Prop :=
  ∀ (o : ℕ) (e : Diagram S o 0), (⊢[I] start .white o ⨾ e) →
    ∃ t : Fin o → Diagram S 0 1, (∀ i, IsMap I (t i)) ∧ ⊢[I] vec t ⨾ e

theorem Holds.dagger {c : Diagram S n m} (h : Holds I c) : Holds I c.dagger := fun x y => by
  rw [sem_dagger, h y x]
  exact (le_close_dagger _ c _).symm

theorem derives_cut (hnc : ¬ ⊢[I] empty .black) (hsc : ∀ c : Diagram S 0 0, (⊢[I] c) ∨ ⊢[I] c.cut)
    (a : Diagram S 0 0) : (⊢[I] a.cut) ↔ ¬ ⊢[I] a :=
  ⟨fun h' h => hnc (h'.trans h.cut), fun h => (hsc a).resolve_left h⟩

theorem Holds.cut (hnc : ¬ ⊢[I] empty .black)
    (hsc : ∀ c : Diagram S 0 0, (⊢[I] c) ∨ ⊢[I] c.cut) {c : Diagram S n m} (h : Holds I c) :
    Holds I c.cut := fun x y => by
  have hc := close_cut (I := I) (fun i => rep_isMap (x i)) (fun j => rep_isMap (y j)) c
  rw [sem_cut, h x y, ← derives_cut hnc hsc]
  exact ⟨fun h => h.trans hc.1, fun h => h.trans hc.2⟩

theorem holds_select (f : Fin m → Fin n) : Holds I (select f) := fun x y => by
  rw [sem_select]
  have h₁ : close (fun i => rep (x i)) (select f) (fun j => rep (y j))
      ≈[I] vec (fun j => rep (x (f j))) ⨾ (vec fun j => rep (y j)).dagger :=
    .seq .white (vec_select (fun i => rep_isMap (x i)) f) (.refl _)
  have h₂ := derives_vec (I := I) (a := fun j => rep (x (f j))) (b := fun j => rep (y j))
    (fun j => rep_isMap _) (fun j => rep_isMap _)
  constructor
  · rintro rfl
    exact (h₂.2 fun i => .refl _).trans h₁.2
  · intro h
    funext j
    exact (rep_equiv_iff.1 (h₂.1 (h.trans h₁.1) j)).symm

theorem Holds.of_equation {c d : Diagram S n m} (h : Equation c d) (hd : Holds I d) :
    Holds I c := fun x y => by
  rw [h.sound (henkin I) x y, hd x y]
  exact ⟨fun h' => h'.trans (close_le (fun _ => .refl _) (Equiv.equation h).2 fun _ => .refl _),
    fun h' => h'.trans (close_le (fun _ => .refl _) (Equiv.equation h).1 fun _ => .refl _)⟩

theorem Holds.comp (hW : Witnessed I) {c : Diagram S n k} {d : Diagram S k m} (hc : Holds I c)
    (hd : Holds I d) : Holds I (c ⨾ d) := fun x y => by
  constructor
  · rintro ⟨z, h₁, h₂⟩
    have h := derives_seq.2 ⟨(hc x z).1 h₁, (hd z y).1 h₂⟩
    refine h.trans (.trans ?_ (close_comp _ c d _).2)
    exact (Le.seq .white (.refl _) (seq_assoc _ _ _).1).trans
      (seq_mid (vec_isMap fun i => rep_isMap (z i)).dagger_seq)
  · intro h
    have h' := (h.trans (close_comp _ c d _).1).trans (bend _ _)
    obtain ⟨t, ht, h''⟩ := hW k _ (h'.trans (seq_assoc _ _ _).1)
    have h₃ := h''.trans (((seq_assoc _ _ _).symm.trans
      (.seq .white (vec_copy ht) (.refl _))).trans (interchange _ _ _ _)).1
    obtain ⟨h₄, h₅⟩ := derives_prod.1 h₃
    have h₄' := h₄.dagger
    rw [dagger_seq, dagger_dagger] at h₄'
    let z : Fin k → Henkin I := fun i => Quotient.mk (constants I) ⟨t i, ht i⟩
    have hz : ∀ i, t i ≈[I] rep (z i) := fun i => (rep_mk ⟨t i, ht i⟩).symm
    refine ⟨z, (hc x z).2 ?_, (hd z y).2 ?_⟩
    · exact h₄'.trans (close_le (fun _ => .refl _) (.refl c) fun i => (hz i).1)
    · exact (h₅.trans (seq_assoc _ _ _).2).trans
        (close_le (fun i => (hz i).1) (.refl d) fun _ => .refl _)

theorem Holds.tensor {c : Diagram S n m} {d : Diagram S n' m'} (hc : Holds I c) (hd : Holds I d) :
    Holds I (c ⊗ d) := fun x y => by
  have h := close_tensor (I := I) (fun i => rep (x i)) c d fun j => rep (y j)
  rw [sem_tensor, hc, hd, ← derives_prod]
  exact ⟨fun h' => h'.trans h.2, fun h' => h'.trans h.1⟩

/-- Proposition 8.5. -/
theorem holds (hnc : ¬ ⊢[I] empty .black) (hsc : ∀ c : Diagram S 0 0, (⊢[I] c) ∨ ⊢[I] c.cut)
    (hW : Witnessed I) (c : Diagram S n m) : Holds I c := by
  induction c with
  | gen r g =>
    have hw : Holds I (gen .white g) := by
      cases g with
      | box R => exact fun x y => Iff.rfl
      | cobox R => exact Holds.dagger (c := box R) fun x y => Iff.rfl
      | copy => exact .of_equation .copy_select (holds_select _)
      | discard => exact .of_equation .discard_select (holds_select _)
      | merge => exact Holds.dagger (c := cp .white) (.of_equation .copy_select (holds_select _))
      | start => exact Holds.dagger (c := dc .white) (.of_equation .discard_select (holds_select _))
      | empty => exact .of_equation .empty_select (holds_select _)
      | wire => exact .of_equation .wire_select (holds_select _)
      | swap => exact .of_equation .swap_select (holds_select _)
    cases r with
    | white => exact hw
    | black => exact hw.cut hnc hsc
  | seq r c d ihc ihd =>
    cases r with
    | white => exact ihc.comp hW ihd
    | black =>
      have h := ((ihc.cut hnc hsc).comp hW (ihd.cut hnc hsc)).cut hnc hsc
      simpa [Region.negative] using h
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    cases r with
    | white => exact ihc.tensor ihd
    | black =>
      have h := ((ihc.cut hnc hsc).tensor (ihd.cut hnc hsc)).cut hnc hsc
      simpa [Region.negative] using h

/-! ## PENDING from PR 1 (Lemma 6.6), PR 2 and PR 3 -/

axiom implication (c d : Diagram S n m) : Diagram S 0 0
axiom le_iff_implication {c d : Diagram S n m} :
    (c ≲[I] d) ↔ ⊢[I] implication c d
/-- Corollary 7.8 and Proposition G.4, with PR 2's names. Until PR 1 proves
`c ≲[I] c.dagger` for a closed `c` (Proposition 6.2 at type `0 → 0`), PR 2
states both with that hypothesis; they are taken here as they will be. -/
axiom _root_.DisCoLean.Peirce.Beta.Theory.le_iff_contradictory {c : Diagram S 0 0} :
    (⊢[I] c) ↔ (I.adjoin (Diagram.empty .white) c.cut).Contradictory
axiom _root_.DisCoLean.Peirce.Beta.Theory.exists_syntacticallyComplete (h : ¬ I.Contradictory) :
    ∃ J : Theory S, I ≤ J ∧ ¬ J.Contradictory ∧ J.SyntacticallyComplete
def HasWitnesses (I : Theory S) : Prop :=
  ∀ c : Diagram S 1 0, ∃ k : Diagram S 0 1, IsMap I k ∧ (st .white ⨾ c ≲[I] k ⨾ c)
axiom henkin_extension (h : ¬ I.Trivial) :
    ∃ (S' : Signature) (ι : S.Hom S') (J : Theory S'),
      I.map ι ≤ J ∧ HasWitnesses J ∧ J.SyntacticallyComplete ∧ ¬ J.Contradictory

/-! ## Mine -/

/-- Theorem 8.6. -/
theorem henkin_satisfies (hnc : ¬ I.Contradictory) (hsc : I.SyntacticallyComplete)
    (hW : Witnessed I) : (henkin I).Satisfies I := fun _ _ c d h x y hc =>
  (holds hnc hsc hW d x y).2 (((holds hnc hsc hW c x y).1 hc).trans
    (close_le (fun _ => .refl _) (.of_mem h) fun _ => .refl _))

/-- A diagram out of nothing beside one that starts from nothing is that one
after the other, beside the wires. -/
theorem tensor_eq_seq_right {a b : ℕ} (u : Diagram S n a) (v : Diagram S 0 b) :
    u ⊗ v ≈[I] u ⨾ (id .white a ⊗ v) :=
  ((Equiv.prod .white rfl rfl (seq_id u) (empty_seq v)).symm.trans (interchange _ _ _ _).symm).trans
    (.seq .white (Equiv.equation (.prod_empty u)) (.refl _))

theorem tensor_eq_seq_left {a : ℕ} (u : Diagram S 0 a) (v : Diagram S 0 1) :
    prod .white u v rfl rfl ≈[I] v ⨾ (u ⊗ wire .white) :=
  ((Equiv.prod .white rfl rfl (empty_seq u) (seq_wire v)).symm.trans
    (interchange (Diagram.empty .white) v u (wire .white)).symm).trans
    (.seq .white (Equiv.equation (.empty_prod v rfl rfl)) (.refl _))

/-- Lemma G.8: Henkin witnesses give witnesses of every arity. -/
theorem exists_vec_of_hasWitnesses (h : HasWitnesses I) :
    ∀ (o : ℕ) (e : Diagram S o 0), ∃ t : Fin o → Diagram S 0 1,
      (∀ i, IsMap I (t i)) ∧ (start .white o ⨾ e ≲[I] vec t ⨾ e) := by
  intro o
  induction o with
  | zero => exact fun e => ⟨Fin.elim0, fun i => i.elim0, .refl _⟩
  | succ o ih =>
    intro e
    obtain ⟨k, hk, h₁⟩ := h ((start .white o ⊗ wire .white) ⨾ e)
    obtain ⟨t, ht, h₂⟩ := ih ((id .white o ⊗ k) ⨾ e)
    refine ⟨Fin.snoc t k, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hk
      · simpa using ht j
    · have hv : vec (Fin.snoc t k : Fin (o + 1) → Diagram S 0 1) = prod .white (vec t) k rfl rfl := by
        show prod .white (vec ((Fin.snoc t k : Fin (o + 1) → Diagram S 0 1) ∘ Fin.castSucc))
          ((Fin.snoc t k : Fin (o + 1) → Diagram S 0 1) (Fin.last o)) rfl rfl = _
        have h₀ : (Fin.snoc t k : Fin (o + 1) → Diagram S 0 1) ∘ Fin.castSucc = t :=
          funext fun j => by simp
        rw [h₀, Fin.snoc_last]
      calc start .white (o + 1) ⨾ e
          ≲[I] (st .white ⨾ (start .white o ⊗ wire .white)) ⨾ e :=
            .seq .white (tensor_eq_seq_left _ _).1 (.refl e)
        _ ≲[I] st .white ⨾ ((start .white o ⊗ wire .white) ⨾ e) := (seq_assoc _ _ _).1
        _ ≲[I] k ⨾ ((start .white o ⊗ wire .white) ⨾ e) := h₁
        _ ≲[I] (k ⨾ (start .white o ⊗ wire .white)) ⨾ e := (seq_assoc _ _ _).2
        _ ≲[I] (start .white o ⊗ k) ⨾ e := .seq .white (tensor_eq_seq_left _ _).2 (.refl e)
        _ ≲[I] (start .white o ⨾ (id .white o ⊗ k)) ⨾ e :=
            .seq .white (tensor_eq_seq_right _ _).1 (.refl e)
        _ ≲[I] start .white o ⨾ ((id .white o ⊗ k) ⨾ e) := (seq_assoc _ _ _).1
        _ ≲[I] vec t ⨾ ((id .white o ⊗ k) ⨾ e) := h₂
        _ ≲[I] (vec t ⨾ (id .white o ⊗ k)) ⨾ e := (seq_assoc _ _ _).2
        _ ≲[I] (vec t ⊗ k) ⨾ e := .seq .white (tensor_eq_seq_right _ _).2 (.refl e)
        _ ≲[I] vec (Fin.snoc t k) ⨾ e := .seq .white (.of_eq hv.symm) (.refl e)

theorem witnessed_of_hasWitnesses (h : HasWitnesses I) : Witnessed I := fun o e he =>
  let ⟨t, ht, h'⟩ := exists_vec_of_hasWitnesses h o e
  ⟨t, ht, he.trans h'⟩

/-- Nothing starts in a black region and is discarded in a white one. -/
theorem black_start_discard : st .black ⨾ dc .white ≲[I] (Diagram.empty .black : Diagram S 0 0) := by
  have h₁ : st .black ≈[I] start .black 1 :=
    (Equiv.equation (.empty_prod (st .white) rfl rfl)).cut.symm
  have h₂ : dc .white ≈[I] discard .white 1 :=
    (Equiv.equation (.empty_prod (dc .white) rfl rfl)).symm
  have h₃ : start .black 1 ⨾ discard .white 1 ≲[I] (Diagram.empty .black : Diagram S 0 0) := by
    simpa [Region.negative] using (Le.inequation (I := I) (.start_adjoint 1)).cut
  exact (Le.seq .white h₁.1 h₂.1).trans h₃

/-- The trivial case, Lemmas G.9 and G.10: a trivial theory that is not
contradictory derives nothing of a wire, so it has witnesses of every arity
for want of anything to witness. -/
theorem witnessed_of_trivial (ht : I.Trivial) (hnc : ¬ I.Contradictory) : Witnessed I := by
  intro o e he
  cases o with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, he⟩
  | succ o =>
    refine (hnc (he.trans ?_)).elim
    have h₁ : e ≲[I] discard .white (o + 1) :=
      (seq_empty e).2.trans (.inequation (.discard_natural e))
    calc start .white (o + 1) ⨾ e
        ≲[I] (start .white o ⊗ st .black) ⨾ (discard .white o ⊗ dc .white) :=
          .seq .white (.prod .white rfl rfl (.refl _) ht) h₁
      _ ≲[I] (start .white o ⨾ discard .white o) ⊗ (st .black ⨾ dc .white) :=
          (interchange _ _ _ _).1
      _ ≲[I] prod .white (Diagram.empty .white) (Diagram.empty .black) rfl rfl :=
          .prod .white rfl rfl (.inequation (.start_discard o)) black_start_discard
      _ ≲[I] Diagram.empty .black := (Equiv.equation (.empty_prod _ rfl rfl)).1

/-- (General): a theory that is not contradictory has a model. -/
theorem exists_model (hnc : ¬ I.Contradictory) : ∃ (X : Type) (M : Model S X), M.Satisfies I := by
  by_cases ht : I.Trivial
  · obtain ⟨J, hIJ, hJ, hsc⟩ := Theory.exists_syntacticallyComplete hnc
    exact ⟨Henkin J, henkin J, fun _ _ c d h =>
      henkin_satisfies hJ hsc (witnessed_of_trivial (ht.of_le hIJ) hJ) (hIJ _ _ _ _ h)⟩
  · obtain ⟨S', ι, J, hIJ, hH, hsc, hJ⟩ := henkin_extension ht
    refine ⟨Henkin J, (henkin J).reduct ι, (Model.satisfies_map ι _ I).1 ?_⟩
    exact fun _ _ c d h =>
      henkin_satisfies hJ hsc (witnessed_of_hasWitnesses hH) (hIJ _ _ _ _ h)

/-- Theorem 3.2. -/
theorem complete {c d : Diagram S n m}
    (h : ∀ (X : Type) (M : Model S X) (x : Fin n → X) (y : Fin m → X),
      sem M c x y → sem M d x y) : c ≲[Theory.empty] d := by
  rw [le_iff_implication]
  by_contra hs
  obtain ⟨X, M, hM⟩ := exists_model fun hc => hs (Theory.le_iff_contradictory.2 hc)
  have h₁ : sem M (implication c d).cut Fin.elim0 Fin.elim0 := hM Theory.adjoin.new _ _ trivial
  have hJ : M.Satisfies (Theory.empty.adjoin c d) := by
    rintro _ _ _ _ (h' | _)
    exacts [h'.elim, h X M]
  have h₂ : sem M (implication c d) Fin.elim0 Fin.elim0 :=
    (le_iff_implication.1 (Le.of_mem (I := Theory.empty.adjoin c d) Theory.adjoin.new)).sound M hJ _ _ trivial
  exact (sem_cut M _ _ _).1 h₁ h₂

open FirstOrder FirstOrder.Language in
/-- The corollary through Mathlib. -/
theorem complete_bounded {n : ℕ} (φ ψ : (language S).BoundedFormula Empty n)
    (h : ∀ (X : Type) [(language S).Structure X] (x : Fin n → X),
      φ.Realize Empty.elim x → ψ.Realize Empty.elim x) :
    toDiagram (Formula.ofBounded φ) ≲[Theory.empty] toDiagram (Formula.ofBounded ψ) :=
  complete fun X M x y hc => by
    have key : ∀ χ : (language S).BoundedFormula Empty n,
        sem M (toDiagram (Formula.ofBounded χ)) x y
          ↔ @BoundedFormula.Realize _ _ M.structure _ _ χ Empty.elim x := fun χ => by
      have h' := @Formula.realize_ofBounded S X M.structure n χ x
      rw [Model.ofStructure_structure] at h'
      rw [sem_toDiagram, h']
    exact (key ψ).2 (@h X M.structure x ((key φ).1 hc))

end Diagram

end DisCoLean.Peirce.Beta

open DisCoLean.Peirce.Beta in
#print axioms Diagram.complete_bounded
