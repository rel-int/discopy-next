import DisCoLean.Peirce.Beta.Wiring
import Mathlib.Tactic.Tauto

/-!
# The calculus of neo-Peircean relations

The axioms of NPR, Fig. 9 of Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055), and its syntactic inclusion `≲`, relative to a `Theory`:
`Le I` is the precongruence that the axioms and the theory `I` generate, the
relation `≲_T` of the paper, and `Le Theory.empty` is `≲`. An equation of the
paper is two inclusions.

The axioms are stated in white, and so are those of a theory: `Closure` adds
their mirror images and their photographic negatives, the paper's remark that
the laws are closed under both. The black half of Fig. 9 is the photographic
negative of the white one, and the laws of `merge` and `start` are the mirror
images of those of `copy` and `discard`.

- `Equation` holds the structural congruence of Table 1, with the naturality
  of the symmetry of `n` wires and one, the wirings `select` of functions,
  which compose and tensor as functions do and give the comonoid of `copy` and
  `discard` and the symmetry, the special Frobenius algebra, the two linear
  Frobenius laws, and one law the paper derives (its Lemmas E.5 and E.6, with
  the mirror image defined by bending): `slide`, a diagram slides along a cup
  as its mirror image, which says that `dagger` is the bent diagram, with the
  `snake` equation of the cup and the cap of `n` wires
- `Inequation` holds the lax naturality of `copy` and `discard`, their
  adjunctions with `merge` and `start`, linear distributivity, the linear
  strength, and `adjoint`: each generator has its linear adjoint, the mirror
  image of its photographic negative, on its right

`Le.sound` is Proposition 7.2: an inclusion derived in a theory holds in every
model of it, and in every model when the theory is empty (Proposition 6.7).
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

/-- A theory: a relation on the diagrams of each type, its axioms. -/
abbrev Theory (S : Signature) : Type :=
  ∀ ⦃n m : ℕ⦄, Diagram S n m → Diagram S n m → Prop

/-- The theory with no axiom. -/
def Theory.empty : Theory S := fun _ _ _ _ => False

@[inherit_doc] scoped infixl:60 " ⨾ " => Diagram.comp
@[inherit_doc] scoped infixl:60 " ⨾• " => Diagram.rs
@[inherit_doc] scoped infixl:70 " ⊗ " => Diagram.tensor
@[inherit_doc] scoped infixl:70 " ⊗• " => Diagram.par

namespace Diagram

/-- The generators in a region, by name. -/
abbrev cp (r : Region) : Diagram S 1 2 := gen r .copy
abbrev dc (r : Region) : Diagram S 1 0 := gen r .discard
abbrev mg (r : Region) : Diagram S 2 1 := gen r .merge
abbrev st (r : Region) : Diagram S 0 1 := gen r .start
abbrev empty (r : Region) : Diagram S 0 0 := gen r .empty
abbrev wire (r : Region) : Diagram S 1 1 := gen r .wire
abbrev sw (r : Region) : Diagram S 2 2 := gen r .swap

/-- `x @ c`, a white wire on the left of a diagram of literal type. -/
abbrev xl {n m N M' : ℕ} (c : Diagram S n m) (hn : N = 1 + n := by rfl)
    (hm : M' = 1 + m := by rfl) : Diagram S N M' := prod .white (wire .white) c hn hm

/-- `c @ x`, a white wire on the right of a diagram of literal type. -/
abbrev xr {n m N M' : ℕ} (c : Diagram S n m) (hn : N = n + 1 := by rfl)
    (hm : M' = m + 1 := by rfl) : Diagram S N M' := prod .white c (wire .white) hn hm

/-- The equations of the calculus, in white. -/
inductive Equation : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | seq_assoc {n k l m : ℕ} (a : Diagram S n k) (b : Diagram S k l) (c : Diagram S l m) :
      Equation (a ⨾ b ⨾ c) (a ⨾ (b ⨾ c))
  | id_seq {n m : ℕ} (c : Diagram S n m) : Equation (id .white n ⨾ c) c
  | prod_assoc {n₁ m₁ n₂ m₂ n₃ m₃ N M' : ℕ} (a : Diagram S n₁ m₁) (b : Diagram S n₂ m₂)
      (c : Diagram S n₃ m₃) (hn : N = n₁ + n₂ + n₃) (hm : M' = m₁ + m₂ + m₃)
      (hn' : N = n₁ + (n₂ + n₃)) (hm' : M' = m₁ + (m₂ + m₃)) :
      Equation (prod .white (a ⊗ b) c hn hm) (prod .white a (b ⊗ c) hn' hm')
  | empty_prod {n m : ℕ} (c : Diagram S n m) (hn : n = 0 + n) (hm : m = 0 + m) :
      Equation (prod .white (empty .white) c hn hm) c
  | prod_empty {n m : ℕ} (c : Diagram S n m) : Equation (c ⊗ empty .white) c
  | interchange {n k m n' k' m' : ℕ} (a : Diagram S n k) (b : Diagram S n' k') (c : Diagram S k m)
      (d : Diagram S k' m') : Equation ((a ⊗ b) ⨾ (c ⊗ d)) ((a ⨾ c) ⊗ (b ⨾ d))
  | swapOne_natural {n m : ℕ} (c : Diagram S n m) (hn : n + 1 = 1 + n) (hm : m + 1 = 1 + m) :
      Equation ((c ⊗ wire .white) ⨾ swapOne .white m)
        (swapOne .white n ⨾ prod .white (wire .white) c hn hm)
  | select_seq {n k m : ℕ} (f : Fin k → Fin n) (g : Fin m → Fin k) :
      Equation (select f ⨾ select g) (select (f ∘ g))
  | select_prod {n m n' m' : ℕ} (f : Fin m → Fin n) (g : Fin m' → Fin n') :
      Equation (select f ⊗ select g)
        (select (Fin.append (Fin.castAdd n' ∘ f) (Fin.natAdd n ∘ g)))
  | copy_select : Equation (cp .white) (select fun _ => 0)
  | discard_select : Equation (dc .white) (select Fin.elim0)
  | empty_select : Equation (empty .white) (select Fin.elim0)
  | wire_select : Equation (wire .white) (select _root_.id)
  | swap_select : Equation (sw .white) (select Fin.rev)
  | frobenius : Equation
      (xr (cp .white) ⨾ xl (mg .white)) (xl (cp .white) ⨾ xr (mg .white))
  | special (n : ℕ) : Equation (copy .white n ⨾ merge .white n) (id .white n)
  | linear_frobenius_black_white : Equation
      (xr (cp .black) ⨾ xl (mg .white)) (xl (cp .white) ⨾ xr (mg .black))
  | linear_frobenius_white_black : Equation
      (xr (cp .white) ⨾ xl (mg .black)) (xl (cp .black) ⨾ xr (mg .white))
  | snake {n K : ℕ} (h : K = n + (n + n)) (h' : K = n + n + n) (h₀ : n = 0 + n) : Equation
      (prod .white (id .white n) (cap .white n) rfl h
        ⨾ prod .white (cup .white n) (id .white n) h' h₀)
      (id .white n)
  | slide {n m N : ℕ} (c : Diagram S n m) (hn : N = n + m) : Equation
      (prod .white c (id .white m) hn rfl ⨾ cup .white m)
      (prod .white (id .white n) c.dagger hn rfl ⨾ cup .white n)

/-- The inequations of the calculus, in white. -/
inductive Inequation : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | copy_natural {n m : ℕ} (c : Diagram S n m) :
      Inequation (c ⨾ copy .white m) (copy .white n ⨾ (c ⊗ c))
  | discard_natural {n m : ℕ} (c : Diagram S n m) : Inequation (c ⨾ discard .white m) (discard .white n)
  | start_discard (n : ℕ) : Inequation (start .white n ⨾ discard .white n) (empty .white)
  | discard_start (n : ℕ) : Inequation (id .white n) (discard .white n ⨾ start .white n)
  | merge_copy (n : ℕ) : Inequation (merge .white n ⨾ copy .white n) (id .white (n + n))
  | linear_distributivity {n k l m : ℕ} (a : Diagram S n k) (b : Diagram S k l) (c : Diagram S l m) :
      Inequation (a ⨾ (b ⨾• c)) (a ⨾ b ⨾• c)
  | linear_strength {n k m n' k' m' : ℕ} (a : Diagram S n k) (b : Diagram S k m) (c : Diagram S n' k')
      (d : Diagram S k' m') : Inequation ((a ⨾• b) ⊗ (c ⨾• d)) ((a ⊗ c) ⨾• (b ⊗• d))
  | id_par (n m : ℕ) : Inequation (id .white (n + m)) (id .white n ⊗• id .white m)
  | adjoint (g : Generator S) : Inequation (id .white g.dom) (gen .white g ⨾• ladj (gen .white g))

/-- The axioms of the calculus, in white: an equation is two inclusions. -/
def Axiom : Theory S := fun _ _ c d => Inequation c d ∨ Equation c d ∨ Equation d c

/-- A theory with the mirror image and the photographic negative of each of
its axioms. -/
inductive Closure (I : Theory S) : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | base {n m : ℕ} {c d : Diagram S n m} : I c d → Closure I c d
  | dagger {n m : ℕ} {c d : Diagram S n m} : I c d → Closure I (dagger c) (dagger d)
  | cut {n m : ℕ} {c d : Diagram S n m} : I c d → Closure I (cut d) (cut c)
  | ladj {n m : ℕ} {c d : Diagram S n m} : I c d → Closure I (ladj d) (ladj c)

/-- Syntactic inclusion in a theory, `≲_T`: the precongruence that the axioms
of the calculus and those of the theory generate. -/
inductive Le (I : Theory S) : {n m : ℕ} → Diagram S n m → Diagram S n m → Prop
  | refl {n m : ℕ} (c : Diagram S n m) : Le I c c
  | trans {n m : ℕ} {c d e : Diagram S n m} : Le I c d → Le I d e → Le I c e
  | seq (r : Region) {n k m : ℕ} {c c' : Diagram S n k} {d d' : Diagram S k m} :
      Le I c c' → Le I d d' → Le I (seq r c d) (seq r c' d')
  | prod (r : Region) {n m n' m' N M' : ℕ} {c c' : Diagram S n m} {d d' : Diagram S n' m'} (hn : N = n + n')
      (hm : M' = m + m') : Le I c c' → Le I d d' → Le I (prod r c d hn hm) (prod r c' d' hn hm)
  | ax {n m : ℕ} {c d : Diagram S n m} : Closure Axiom c d → Le I c d
  | hyp {n m : ℕ} {c d : Diagram S n m} : Closure I c d → Le I c d

@[inherit_doc] scoped notation:50 c " ≲[" I "] " d => Le I c d

/-- Syntactic equivalence in a theory: inclusion both ways. -/
def Equiv (I : Theory S) {n m : ℕ} (c d : Diagram S n m) : Prop := (c ≲[I] d) ∧ (d ≲[I] c)

@[inherit_doc] scoped notation:50 c " ≈[" I "] " d => Equiv I c d

variable {I : Theory S} {n m : ℕ}

namespace Closure

theorem dagger' {c d : Diagram S n m} (h : Closure I c d) :
    Closure I (Diagram.dagger c) (Diagram.dagger d) := by
  cases h with
  | base h => exact .dagger h
  | dagger h => simpa using Closure.base h
  | cut h => simpa [dagger_cut, Diagram.ladj] using Closure.ladj h
  | ladj h => simpa [dagger_ladj] using Closure.cut h

theorem cut' {c d : Diagram S n m} (h : Closure I c d) :
    Closure I (Diagram.cut d) (Diagram.cut c) := by
  cases h with
  | base h => exact .cut h
  | dagger h => simpa [dagger_cut, Diagram.ladj] using Closure.ladj h
  | cut h => simpa using Closure.base h
  | ladj h => simpa [cut_ladj] using Closure.dagger h

end Closure

namespace Le

theorem of_eq {c d : Diagram S n m} (h : c = d) : c ≲[I] d := h ▸ refl c

/-- An inequation of the calculus holds in every theory. -/
theorem inequation {c d : Diagram S n m} (h : Inequation c d) : c ≲[I] d :=
  ax (.base (Or.inl h))

/-- The mirror image of a derivation: `(·)†` is monotone. -/
theorem dagger {c d : Diagram S n m} (h : c ≲[I] d) : c.dagger ≲[I] d.dagger := by
  induction h with
  | refl c => exact refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq r _ _ ihc ihd => exact seq r ihd ihc
  | prod r hn hm _ _ ihc ihd => exact prod r hm hn ihc ihd
  | ax h => exact ax h.dagger'
  | hyp h => exact hyp h.dagger'

/-- The photographic negative of a derivation: a cut is antitone. -/
theorem cut {c d : Diagram S n m} (h : c ≲[I] d) : d.cut ≲[I] c.cut := by
  induction h with
  | refl c => exact refl _
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | seq r _ _ ihc ihd => exact seq _ ihc ihd
  | prod r hn hm _ _ ihc ihd => exact prod _ hn hm ihc ihd
  | ax h => exact ax h.cut'
  | hyp h => exact hyp h.cut'

/-- The linear adjoint is antitone. -/
theorem ladj {c d : Diagram S n m} (h : c ≲[I] d) : d.ladj ≲[I] c.ladj := h.dagger.cut

/-- A derivation in a theory holds in every theory that derives its axioms. -/
theorem mono {J : Theory S} (hIJ : ∀ ⦃n m : ℕ⦄ ⦃c d : Diagram S n m⦄, I c d → c ≲[J] d)
    {c d : Diagram S n m} (h : c ≲[I] d) : c ≲[J] d := by
  induction h with
  | refl c => exact refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq r _ _ ihc ihd => exact seq r ihc ihd
  | prod r hn hm _ _ ihc ihd => exact prod r hn hm ihc ihd
  | ax h => exact ax h
  | hyp h =>
    cases h with
    | base h => exact hIJ h
    | dagger h => exact (hIJ h).dagger
    | cut h => exact (hIJ h).cut
    | ladj h => exact (hIJ h).ladj

/-- What the calculus derives, every theory does. -/
theorem of_empty {c d : Diagram S n m} (h : c ≲[Theory.empty] d) : c ≲[I] d :=
  h.mono fun _ _ _ _ h => h.elim

instance : Trans (Le I (n := n) (m := m)) (Le I) (Le I) := ⟨trans⟩

end Le

namespace Equiv

theorem refl (c : Diagram S n m) : c ≈[I] c := ⟨.refl c, .refl c⟩

theorem symm {c d : Diagram S n m} (h : c ≈[I] d) : d ≈[I] c := ⟨h.2, h.1⟩

theorem trans {c d e : Diagram S n m} (h₁ : c ≈[I] d) (h₂ : d ≈[I] e) : c ≈[I] e :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem le {c d : Diagram S n m} (h : c ≈[I] d) : c ≲[I] d := h.1

theorem ge {c d : Diagram S n m} (h : c ≈[I] d) : d ≲[I] c := h.2

theorem of_eq {c d : Diagram S n m} (h : c = d) : c ≈[I] d := h ▸ refl c

/-- An equation of the calculus holds in every theory. -/
theorem equation {c d : Diagram S n m} (h : Equation c d) : c ≈[I] d :=
  ⟨.ax (.base (Or.inr (Or.inl h))), .ax (.base (Or.inr (Or.inr h)))⟩

theorem seq (r : Region) {k : ℕ} {c c' : Diagram S n k} {d d' : Diagram S k m}
    (hc : c ≈[I] c') (hd : d ≈[I] d') : Diagram.seq r c d ≈[I] Diagram.seq r c' d' :=
  ⟨.seq r hc.1 hd.1, .seq r hc.2 hd.2⟩

theorem prod (r : Region) {n' m' N M' : ℕ} {c c' : Diagram S n m} {d d' : Diagram S n' m'}
    (hn : N = n + n') (hm : M' = m + m') (hc : c ≈[I] c') (hd : d ≈[I] d') :
    Diagram.prod r c d hn hm ≈[I] Diagram.prod r c' d' hn hm :=
  ⟨.prod r hn hm hc.1 hd.1, .prod r hn hm hc.2 hd.2⟩

theorem dagger {c d : Diagram S n m} (h : c ≈[I] d) : c.dagger ≈[I] d.dagger :=
  ⟨h.1.dagger, h.2.dagger⟩

theorem cut {c d : Diagram S n m} (h : c ≈[I] d) : c.cut ≈[I] d.cut := ⟨h.2.cut, h.1.cut⟩

theorem ladj {c d : Diagram S n m} (h : c ≈[I] d) : c.ladj ≈[I] d.ladj := ⟨h.2.ladj, h.1.ladj⟩

theorem of_empty {c d : Diagram S n m} (h : c ≈[Theory.empty] d) : c ≈[I] d :=
  ⟨h.1.of_empty, h.2.of_empty⟩

instance : Trans (Equiv I (n := n) (m := m)) (Equiv I) (Equiv I) := ⟨trans⟩
instance : Trans (Equiv I (n := n) (m := m)) (Le I) (Le I) := ⟨fun h₁ h₂ => h₁.1.trans h₂⟩
instance : Trans (Le I (n := n) (m := m)) (Equiv I) (Le I) := ⟨fun h₁ h₂ => h₁.trans h₂.1⟩

end Equiv

/-! ## Soundness -/

variable {X : Type*} (M : Model S X)

theorem cons_comp_natAdd_one {α : Sort*} {k : ℕ} (a : α) (u : Fin k → α) (h : 1 + k = k + 1) :
    (Fin.cons a u : Fin (k + 1) → α) ∘ Fin.cast h ∘ Fin.natAdd 1 = u := by
  funext i
  exact (congrArg (Fin.cons a u : Fin (k + 1) → α) (show _ = i.succ by fin_eq)).trans
    (Fin.cons_succ _ _ _)

/-- A fact on the value of an index. -/
macro "fin_val" : tactic => `(tactic| first | (simp; done) | (simp; omega) | omega)

theorem append_three {α : Sort*} {k : ℕ} (x : Fin k → α) (j : Fin (k + (k + k))) (i : Fin k)
    (h : j.val = i.val ∨ j.val = k + i.val ∨ j.val = k + k + i.val) :
    Fin.append x (Fin.append x x) j = x i := by
  rcases h with h | h | h
  · rw [append_of_lt _ _ _ (by omega)]; exact congrArg x (Fin.ext h)
  · rw [append_of_ge _ _ _ (by omega), append_of_lt _ _ _ (by simp; omega)]
    exact congrArg x (Fin.ext (by simp; omega))
  · rw [append_of_ge _ _ _ (by omega), append_of_ge _ _ _ (by simp; omega)]
    exact congrArg x (Fin.ext (by simp; omega))

theorem cons_cast_zero {α : Sort*} {k : ℕ} (a : α) (u : Fin k → α) (h : 1 + k = k + 1) :
    (Fin.cons a u : Fin (k + 1) → α) (Fin.cast h (Fin.castAdd k 0)) = a :=
  (congrArg (Fin.cons a u : Fin (k + 1) → α) (show _ = (0 : Fin (k + 1)) by fin_eq)).trans
    (Fin.cons_zero _ _)

theorem Equation.sound {c d : Diagram S n m} (h : Equation c d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y ↔ sem M d x y := by
  cases h with
  | seq_assoc a b c =>
    exact ⟨fun ⟨z, ⟨w, h₁, h₂⟩, h₃⟩ => ⟨w, h₁, z, h₂, h₃⟩,
      fun ⟨w, h₁, z, h₂, h₃⟩ => ⟨z, ⟨w, h₁, h₂⟩, h₃⟩⟩
  | id_seq c => simp only [sem_comp, sem_id, exists_eq_left]
  | prod_assoc a b c hn hm hn' hm' =>
    subst hn hm
    simp only [sem_prod_white, and_assoc]
    refine and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_) (iff_of_eq ?_)) <;>
      (congr 1 <;> (funext i; simp only [Function.comp_apply]; congr 1; fin_eq))
  | empty_prod c hn hm =>
    simp only [sem_prod_white, sem_gen, Region.read_white, Generator.sem, true_and]
    refine iff_of_eq ?_
    congr 1 <;> (funext i; simp only [Function.comp_apply]; congr 1; fin_eq)
  | prod_empty c =>
    simp only [sem_tensor, sem_gen, Region.read_white, Generator.sem, and_true]; rfl
  | interchange a b c d =>
    simp only [sem_comp, sem_tensor]
    constructor
    · rintro ⟨z, ⟨ha, hb⟩, hc, hd⟩; exact ⟨⟨_, ha, hc⟩, _, hb, hd⟩
    · rintro ⟨⟨z, ha, hc⟩, w, hb, hd⟩
      refine ⟨Fin.append z w, ?_, ?_⟩ <;> rw [append_comp_castAdd, append_comp_natAdd]
      exacts [⟨ha, hb⟩, ⟨hc, hd⟩]
  | swapOne_natural c hn hm =>
    simp only [sem_comp, sem_tensor, sem_swapOne, sem_prod_white, sem_gen, Region.read_white,
      Generator.sem, exists_eq_left, Function.comp_apply, natAdd_zero_eq_last]
    constructor
    · rintro ⟨z, ⟨hc, hl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [cons_cast_zero, cons_cast_zero]; exact hl
      · rw [cons_comp_natAdd_one, cons_comp_natAdd_one]; exact hc
    · rintro ⟨h0, hc⟩
      rw [cons_comp_natAdd_one] at hc
      rw [cons_cast_zero] at h0
      refine ⟨Fin.snoc (y ∘ Fin.cast hm.symm ∘ Fin.natAdd 1) (x (Fin.last _)), ⟨?_, ?_⟩, ?_⟩
      · rw [show (Fin.snoc (y ∘ Fin.cast hm.symm ∘ Fin.natAdd 1) (x (Fin.last _)) :
          Fin (_ + 1) → X) ∘ Fin.castAdd 1 = y ∘ Fin.cast hm.symm ∘ Fin.natAdd 1 from
          funext fun i => by simp]
        exact hc
      · simp
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cons_zero, Fin.snoc_last]
          exact (congrArg y (by fin_eq)).trans h0
        · rw [Fin.cons_succ]
          simp only [Fin.init, Fin.snoc_castSucc, Function.comp_apply]
          exact congrArg y (by fin_eq)
  | select_seq f g => simp only [sem_comp, sem_select, exists_eq_left]; rfl
  | select_prod f g =>
    simp only [sem_tensor, sem_select, comp_append, eq_append_iff]; rfl
  | copy_select =>
    simp only [sem_gen, sem_select, Region.read_white, Generator.sem, funext_iff,
      Fin.forall_fin_two, Function.comp_apply]
  | discard_select =>
    simp only [sem_gen, sem_select, Region.read_white, Generator.sem, true_iff]
    exact fun_zero _ _
  | empty_select =>
    simp only [sem_gen, sem_select, Region.read_white, Generator.sem, true_iff]
    exact fun_zero _ _
  | wire_select =>
    simp only [sem_gen, sem_select, Region.read_white, Generator.sem, funext_iff,
      Fin.forall_fin_one, Function.comp_apply, _root_.id]
  | swap_select =>
    simp only [sem_gen, sem_select, Region.read_white, Generator.sem, funext_iff,
      Fin.forall_fin_two, Function.comp_apply]
    rfl
  | frobenius =>
    simp only [sem_comp, sem_prod_white, sem_gen, Region.read_white, Generator.sem]
    show (∃ z : Fin 3 → X, ((z 0 = x 0 ∧ z 1 = x 0) ∧ z 2 = x 1) ∧ y 0 = z 0 ∧ z 1 = y 1 ∧ z 2 = y 1)
      ↔ ∃ z : Fin 3 → X, (z 0 = x 0 ∧ z 1 = x 1 ∧ z 2 = x 1) ∧ (z 0 = y 0 ∧ z 1 = y 0) ∧ y 1 = z 2
    constructor
    · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4, h5, h6⟩
      refine ⟨Fin.cons (x 0) (Fin.cons (x 1) fun _ => x 1), ⟨rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
      · show x 0 = y 0; rw [h4, h1]
      · show x 1 = y 0; rw [h4, h1, ← h2, h5, ← h6, h3]
      · show y 1 = x 1; rw [← h6, h3]
    · rintro ⟨z, ⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
      refine ⟨Fin.cons (x 0) (Fin.cons (x 0) fun _ => x 1), ⟨⟨rfl, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
      · show y 0 = x 0; rw [← h4, h1]
      · show x 0 = y 1; rw [h6, h3, ← h2, h5, ← h4, h1]
      · show x 1 = y 1; rw [h6, h3]
  | special n =>
    simp only [sem_comp, sem_copy, sem_merge, sem_id, exists_eq_left, append_inj, and_self]
    exact eq_comm
  | linear_frobenius_black_white =>
    simp only [sem_comp, sem_prod_white, sem_gen, Region.read_white, Region.read_black,
      Generator.sem]
    show (∃ z : Fin 3 → X, (¬(z 0 = x 0 ∧ z 1 = x 0) ∧ z 2 = x 1) ∧ y 0 = z 0 ∧ z 1 = y 1
        ∧ z 2 = y 1)
      ↔ ∃ z : Fin 3 → X, (z 0 = x 0 ∧ z 1 = x 1 ∧ z 2 = x 1) ∧ ¬(z 0 = y 0 ∧ z 1 = y 0)
        ∧ y 1 = z 2
    constructor
    · rintro ⟨z, ⟨h1, h3⟩, h4, h5, h6⟩
      refine ⟨Fin.cons (x 0) (Fin.cons (x 1) fun _ => x 1), ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
      · rintro ⟨a, b⟩
        have a : x 0 = y 0 := a
        have b : x 1 = y 0 := b
        exact h1 ⟨by rw [← h4, a], by rw [h5, ← h6, h3, b, a]⟩
      · show y 1 = x 1; rw [← h6, h3]
    · rintro ⟨z, ⟨h1, h2, h3⟩, h4, h6⟩
      refine ⟨Fin.cons (y 0) (Fin.cons (y 1) fun _ => y 1), ⟨?_, ?_⟩, rfl, rfl, rfl⟩
      · rintro ⟨a, b⟩
        have a : y 0 = x 0 := a
        have b : y 1 = x 0 := b
        exact h4 ⟨by rw [h1, a], by rw [h2, ← h3, ← h6, b, a]⟩
      · show y 1 = x 1; rw [h6, h3]
  | linear_frobenius_white_black =>
    simp only [sem_comp, sem_prod_white, sem_gen, Region.read_white, Region.read_black,
      Generator.sem]
    show (∃ z : Fin 3 → X, ((z 0 = x 0 ∧ z 1 = x 0) ∧ z 2 = x 1) ∧ y 0 = z 0
        ∧ ¬(z 1 = y 1 ∧ z 2 = y 1))
      ↔ ∃ z : Fin 3 → X, (z 0 = x 0 ∧ ¬(z 1 = x 1 ∧ z 2 = x 1)) ∧ (z 0 = y 0 ∧ z 1 = y 0)
        ∧ y 1 = z 2
    constructor
    · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      refine ⟨Fin.cons (y 0) (Fin.cons (y 0) fun _ => y 1), ⟨?_, ?_⟩, ⟨rfl, rfl⟩, rfl⟩
      · show y 0 = x 0; rw [h4, h1]
      · rintro ⟨a, b⟩
        have a : y 0 = x 1 := a
        have b : y 1 = x 1 := b
        exact h5 ⟨by rw [h2, ← h1, ← h4, a, b], by rw [h3, b]⟩
    · rintro ⟨z, ⟨h1, h2⟩, ⟨h4, h5⟩, h6⟩
      refine ⟨Fin.cons (x 0) (Fin.cons (x 0) fun _ => x 1), ⟨⟨rfl, rfl⟩, rfl⟩, ?_, ?_⟩
      · show y 0 = x 0; rw [← h4, h1]
      · rintro ⟨a, b⟩
        have a : x 0 = y 1 := a
        have b : x 1 = y 1 := b
        exact h2 ⟨by rw [h5, ← h4, h1, a, b], by rw [← h6, b]⟩
  | snake h h' h₀ =>
    subst h
    refine Iff.trans ?_ (sem_id M _ x y).symm
    simp only [sem_comp, sem_prod_white, sem_id, sem_cap, sem_cup]
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, h3, h4⟩
      funext i
      have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      have e3 := congrFun h3 i
      have e4 := congrFun h4 i
      simp only [Function.comp_apply] at e1 e2 e3 e4
      exact (congrArg y (by fin_eq)).trans (e4.trans ((congrArg z (by fin_eq)).trans
        (e2.symm.trans ((congrArg z (by fin_eq)).trans (e3.symm.trans
          ((congrArg z (by fin_eq)).trans (e1.trans (congrArg x (by fin_eq)))))))))
    · rintro rfl
      refine ⟨Fin.append y (Fin.append y y), ⟨?_, ?_⟩, ?_, ?_⟩ <;> funext i <;>
        simp only [Function.comp_apply]
      · exact (append_three y _ i (Or.inl (by fin_val))).trans (congrArg y (by fin_eq))
      · exact (append_three y _ i (Or.inr (Or.inl (by fin_val)))).trans
          (append_three y _ i (Or.inr (Or.inr (by fin_val)))).symm
      · exact (append_three y _ i (Or.inl (by fin_val))).trans
          (append_three y _ i (Or.inr (Or.inl (by fin_val)))).symm
      · exact (congrArg y (by fin_eq)).trans
          (append_three y _ i (Or.inr (Or.inr (by fin_val)))).symm
  | slide c hn =>
    subst hn
    simp only [sem_comp, sem_tensor, sem_cup, sem_id, sem_dagger]
    constructor
    · rintro ⟨z, ⟨hR, hz⟩, hc⟩
      refine ⟨Fin.append (x ∘ Fin.castAdd _) (x ∘ Fin.castAdd _), ?_, ?_⟩ <;>
        rw [append_comp_castAdd, append_comp_natAdd]
      exact ⟨rfl, by rwa [hc, hz] at hR⟩
    · rintro ⟨z, ⟨hz, hR⟩, hc⟩
      refine ⟨Fin.append (x ∘ Fin.natAdd _) (x ∘ Fin.natAdd _), ?_, ?_⟩ <;>
        rw [append_comp_castAdd, append_comp_natAdd]
      exact ⟨by rwa [← hc, hz] at hR, rfl⟩

theorem Inequation.sound {c d : Diagram S n m} (h : Inequation c d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y → sem M d x y := by
  cases h with
  | copy_natural c =>
    simp only [sem_comp, sem_copy, sem_tensor, exists_eq_left, append_comp_castAdd,
      append_comp_natAdd]
    rintro ⟨z, hc, rfl⟩
    rw [append_comp_castAdd, append_comp_natAdd]
    exact ⟨hc, hc⟩
  | discard_natural c => exact fun _ => sem_discard M _ _ _
  | start_discard n => exact fun _ => trivial
  | discard_start n => exact fun _ => ⟨Fin.elim0, sem_discard M _ _ _, sem_start M _ _ _⟩
  | merge_copy n =>
    simp only [sem_comp, sem_copy, sem_merge, sem_id]
    rintro ⟨z, rfl, rfl⟩; rfl
  | linear_distributivity a b c =>
    rintro ⟨z, ha, h⟩ w
    exact (h w).imp (fun hb => ⟨z, ha, hb⟩) _root_.id
  | linear_strength a b c d =>
    rintro ⟨h₁, h₂⟩ v
    rcases h₁ (v ∘ Fin.castAdd _) with h | h
    · rcases h₂ (v ∘ Fin.natAdd _) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h)
  | id_par n m =>
    simp only [sem_id, sem_par]
    rintro rfl; exact Or.inl rfl
  | adjoint g =>
    simp only [sem_id, sem_rs]
    rintro rfl z
    exact (em _).imp_right (sem_ladj M _ _ _).2

/-- A model satisfies a theory when it satisfies each of its axioms. -/
def _root_.DisCoLean.Peirce.Beta.Model.Satisfies (M : Model S X) (I : Theory S) : Prop :=
  ∀ ⦃n m : ℕ⦄ ⦃c d : Diagram S n m⦄, I c d → ∀ x y, sem M c x y → sem M d x y

theorem Closure.sound (hM : M.Satisfies I) {c d : Diagram S n m} (h : Closure I c d)
    (x : Fin n → X) (y : Fin m → X) : sem M c x y → sem M d x y := by
  cases h with
  | base h => exact hM h x y
  | dagger h => rw [sem_dagger, sem_dagger]; exact hM h y x
  | cut h => rw [sem_cut, sem_cut]; exact mt (hM h x y)
  | ladj h => rw [sem_ladj, sem_ladj]; exact mt (hM h y x)

theorem axiom_sound : M.Satisfies (Axiom : Theory S) := by
  rintro n m c d (h | h | h) x y
  · exact h.sound M x y
  · exact (h.sound M x y).1
  · exact (h.sound M x y).2

/-- Syntactic inclusion in a theory is sound, Proposition 7.2: what the theory
derives holds in each of its models. -/
theorem Le.sound (hM : M.Satisfies I) {c d : Diagram S n m} (h : c ≲[I] d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y → sem M d x y := by
  induction h with
  | refl => exact _root_.id
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ _ _ (ih₁ _ _ h)
  | seq r _ _ ihc ihd =>
    cases r
    · exact fun ⟨z, h₁, h₂⟩ => ⟨z, ihc _ _ h₁, ihd _ _ h₂⟩
    · exact fun h z => (h z).imp (ihc _ _) (ihd _ _)
  | prod r hn hm _ _ ihc ihd =>
    subst hn hm
    cases r
    · exact fun ⟨h₁, h₂⟩ => ⟨ihc _ _ h₁, ihd _ _ h₂⟩
    · exact fun h => h.imp (ihc _ _) (ihd _ _)
  | ax h => exact Closure.sound M (axiom_sound M) h x y
  | hyp h => exact Closure.sound M hM h x y

/-- Syntactic inclusion is sound, Proposition 6.7: what the calculus derives
holds in every model. -/
theorem Le.sound_empty {c d : Diagram S n m} (h : c ≲[Theory.empty] d) (x : Fin n → X)
    (y : Fin m → X) : sem M c x y → sem M d x y :=
  h.sound M (fun _ _ _ _ h => h.elim) x y

end Diagram

end DisCoLean.Peirce.Beta
