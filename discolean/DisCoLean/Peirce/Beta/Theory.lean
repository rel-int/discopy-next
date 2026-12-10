import DisCoLean.Peirce.Beta.Closed
import Mathlib.Order.Zorn

/-!
# First-order theories

§7 of Bonchi, Di Giorgio, Haydon and Sobociński (arXiv:2401.07055). A theory
on a signature is the set of its axioms, `Theory S`, and `c ≲[I] d` its
deduction relation, both of `DisCoLean.Peirce.Beta.Calculus`. Theories are
ordered by inclusion, `I ≤ J`: `I.adjoin a b` is `I` with the axiom `a ≲ b`
and `Theory.sUnion C` the union of a set of theories.

- `Le.of_le`: a larger theory derives more
- `Le.of_sUnion`: a derivation from the union of a chain uses one theory of
  the chain, since it uses finitely many axioms, which gives Proposition G.3:
  the union of a chain of non-contradictory theories is non-contradictory
  (`Contradictory.of_sUnion`), and the same for non-trivial ones
- `Le.deduction`, the deduction theorem (Theorem 7.7): what a theory derives
  with one more closed axiom `c`, it derives beside `c`, and conversely
  (`Le.of_beside`); `Le.deduction_ladj` is the statement of the paper
- a theory is `Contradictory` when it derives false from true, `Trivial` when
  it derives that nothing exists, and `SyntacticallyComplete` when it decides
  every closed diagram; a contradictory theory is trivial
  (`Contradictory.trivial`, Lemma 7.5)
- `le_iff_contradictory`, Corollary 7.8: a theory derives a closed diagram
  exactly when the negation of the diagram makes it contradictory
- `exists_syntacticallyComplete`, Proposition G.4: a non-contradictory theory
  has a non-contradictory, syntactically complete extension, by Zorn's lemma
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature}

namespace Theory

theorem le_def {I J : Theory S} :
    I ≤ J ↔ ∀ ⦃n m : ℕ⦄ ⦃c d : Diagram S n m⦄, I c d → J c d := Iff.rfl

/-- A theory with one more axiom, `a ≲ b`. -/
inductive adjoin (I : Theory S) {n₀ m₀ : ℕ} (a b : Diagram S n₀ m₀) : Theory S
  | old {n m : ℕ} {c d : Diagram S n m} : I c d → adjoin I a b c d
  | new : adjoin I a b a b

theorem le_adjoin (I : Theory S) {n m : ℕ} (a b : Diagram S n m) : I ≤ I.adjoin a b :=
  fun _ _ _ _ h => .old h

theorem adjoin_le {I J : Theory S} {n m : ℕ} {a b : Diagram S n m} (hIJ : I ≤ J)
    (hab : J a b) : I.adjoin a b ≤ J := by
  rintro _ _ _ _ (h | _)
  exacts [hIJ _ _ _ _ h, hab]

/-- The union of a set of theories. -/
def sUnion (C : Set (Theory S)) : Theory S := fun _ _ c d => ∃ I ∈ C, I c d

theorem le_sUnion {C : Set (Theory S)} {I : Theory S} (hI : I ∈ C) : I ≤ sUnion C :=
  fun _ _ _ _ h => ⟨I, hI, h⟩

end Theory

namespace Diagram

variable {I J : Theory S} {n m : ℕ}

theorem Closure.of_le (hIJ : I ≤ J) {c d : Diagram S n m} (h : Closure I c d) :
    Closure J c d := by
  cases h with
  | base h => exact .base (hIJ _ _ _ _ h)
  | dagger h => exact .dagger (hIJ _ _ _ _ h)
  | cut h => exact .cut (hIJ _ _ _ _ h)
  | ladj h => exact .ladj (hIJ _ _ _ _ h)

/-- An axiom of a theory is derived in it. -/
theorem Le.of_mem {c d : Diagram S n m} (h : I c d) : c ≲[I] d := .hyp (.base h)

/-- A larger theory derives more. -/
theorem Le.of_le (hIJ : I ≤ J) {c d : Diagram S n m} (h : c ≲[I] d) : c ≲[J] d :=
  h.mono fun _ _ _ _ h => .of_mem (hIJ _ _ _ _ h)

theorem Equiv.of_le (hIJ : I ≤ J) {c d : Diagram S n m} (h : c ≈[I] d) : c ≈[J] d :=
  ⟨h.1.of_le hIJ, h.2.of_le hIJ⟩

theorem Closure.of_sUnion {C : Set (Theory S)} {c d : Diagram S n m}
    (h : Closure (Theory.sUnion C) c d) : ∃ I ∈ C, Closure I c d := by
  cases h with
  | base h => exact let ⟨I, hI, h⟩ := h; ⟨I, hI, .base h⟩
  | dagger h => exact let ⟨I, hI, h⟩ := h; ⟨I, hI, .dagger h⟩
  | cut h => exact let ⟨I, hI, h⟩ := h; ⟨I, hI, .cut h⟩
  | ladj h => exact let ⟨I, hI, h⟩ := h; ⟨I, hI, .ladj h⟩

/-- A derivation from the union of a chain of theories uses one of them. -/
theorem Le.of_sUnion {C : Set (Theory S)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    {c d : Diagram S n m} (h : c ≲[Theory.sUnion C] d) : ∃ I ∈ C, c ≲[I] d := by
  have both : ∀ {n m n' m' : ℕ} {a b : Diagram S n m} {a' b' : Diagram S n' m'},
      (∃ I ∈ C, a ≲[I] b) → (∃ I ∈ C, a' ≲[I] b') → ∃ I ∈ C, (a ≲[I] b) ∧ (a' ≲[I] b') := by
    rintro _ _ _ _ _ _ _ _ ⟨I₁, h₁, d₁⟩ ⟨I₂, h₂, d₂⟩
    obtain ⟨I, hI, l₁, l₂⟩ := hC.directedOn I₁ h₁ I₂ h₂
    exact ⟨I, hI, d₁.of_le l₁, d₂.of_le l₂⟩
  induction h with
  | refl c => exact let ⟨I, hI⟩ := hne; ⟨I, hI, .refl c⟩
  | trans _ _ ih₁ ih₂ => exact let ⟨I, hI, d₁, d₂⟩ := both ih₁ ih₂; ⟨I, hI, d₁.trans d₂⟩
  | seq r _ _ ih₁ ih₂ => exact let ⟨I, hI, d₁, d₂⟩ := both ih₁ ih₂; ⟨I, hI, .seq r d₁ d₂⟩
  | prod r hn hm _ _ ih₁ ih₂ =>
    exact let ⟨I, hI, d₁, d₂⟩ := both ih₁ ih₂; ⟨I, hI, .prod r hn hm d₁ d₂⟩
  | ax h => exact let ⟨I, hI⟩ := hne; ⟨I, hI, .ax h⟩
  | hyp h => exact let ⟨I, hI, h⟩ := h.of_sUnion; ⟨I, hI, .hyp h⟩

/-! ## The deduction theorem -/

/-- The deduction theorem, Theorem 7.7: what a theory derives with one more
closed axiom `c`, it derives beside `c`. -/
theorem Le.deduction {c : Diagram S 0 0} {a b : Diagram S n m}
    (h : a ≲[I.adjoin (empty .white) c] b) : a.beside c ≲[I] b := by
  induction h with
  | refl a => exact Le.beside_le a c
  | trans _ _ ih₁ ih₂ => exact (Le.le_beside_beside _ c).trans ((Le.beside ih₁ (.refl c)).trans ih₂)
  | seq r _ _ ih₁ ih₂ =>
    cases r
    · exact (Le.beside_seq_white _ _ c).trans (.seq .white ih₁ ih₂)
    · exact (Le.beside_seq_black _ _ c).trans (.seq .black ih₁ ih₂)
  | prod r hn hm _ _ ih₁ ih₂ =>
    subst hn hm
    cases r
    · exact (Le.beside_prod_white _ _ c).trans (.prod .white rfl rfl ih₁ ih₂)
    · exact (Le.beside_prod_black _ _ c).trans (.prod .black rfl rfl ih₁ ih₂)
  | ax h => exact (Le.beside_le _ c).trans (.ax h)
  | hyp h =>
    cases h with
    | base h =>
      cases h with
      | old h => exact (Le.beside_le _ c).trans (.of_mem h)
      | new => exact (Equiv.empty_beside c).le
    | dagger h =>
      cases h with
      | old h => exact (Le.beside_le _ c).trans (.hyp (.dagger h))
      | new => exact (Equiv.empty_beside c).le.trans (Equiv.dagger_closed c).le
    | cut h =>
      cases h with
      | old h => exact (Le.beside_le _ c).trans (.hyp (.cut h))
      | new =>
        have h := Le.counit (I := I) c.dagger
        rw [Diagram.ladj, dagger_dagger] at h
        exact (Equiv.closed_seq c.cut c).ge.trans ((Le.seq .white (.refl _) (Equiv.dagger_closed c).le).trans h)
    | ladj h =>
      cases h with
      | old h => exact (Le.beside_le _ c).trans (.hyp (.ladj h))
      | new => exact (Equiv.closed_seq c.ladj c).ge.trans (Le.counit c)

/-- The converse of the deduction theorem, modus ponens. -/
theorem Le.of_beside {c : Diagram S 0 0} {a b : Diagram S n m} (h : a.beside c ≲[I] b) :
    a ≲[I.adjoin (empty .white) c] b :=
  ((Equiv.beside_empty a).ge.trans (Le.beside (.refl a) (.of_mem .new))).trans
    (h.of_le (I.le_adjoin _ _))

/-- The deduction theorem as the paper states it. -/
theorem Le.deduction_ladj {c : Diagram S 0 0} {a b : Diagram S n m}
    (h : a ≲[I.adjoin (empty .white) c] b) : (id .white n).beside c ≲[I] (b ⨾• a.ladj) :=
  Le.seq_le_iff.1 ((Equiv.beside_left a c).le.trans h.deduction)

end Diagram

open Diagram

namespace Theory

variable {I J : Theory S}

/-- A theory is contradictory when it derives false from true: it has no
model, not even an empty one. -/
def Contradictory (I : Theory S) : Prop := Diagram.empty .white ≲[I] Diagram.empty .black

/-- A theory is trivial when it derives that nothing exists: its models are
empty. -/
def Trivial (I : Theory S) : Prop := st .white ≲[I] st .black

/-- A theory is syntactically complete when it decides every closed
diagram. -/
def SyntacticallyComplete (I : Theory S) : Prop :=
  ∀ c : Diagram S 0 0, (Diagram.empty .white ≲[I] c) ∨ (Diagram.empty .white ≲[I] c.cut)

theorem Contradictory.of_le (hIJ : I ≤ J) (h : I.Contradictory) : J.Contradictory :=
  Le.of_le hIJ h

theorem Trivial.of_le (hIJ : I ≤ J) (h : I.Trivial) : J.Trivial := Le.of_le hIJ h

/-- Proposition G.3 (1): the union of a chain of non-contradictory theories is
non-contradictory. -/
theorem Contradictory.of_sUnion {C : Set (Theory S)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (h : (sUnion C).Contradictory) : ∃ I ∈ C, I.Contradictory :=
  Le.of_sUnion hC hne h

/-- Proposition G.3 (2): the union of a chain of non-trivial theories is
non-trivial. -/
theorem Trivial.of_sUnion {C : Set (Theory S)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (h : (sUnion C).Trivial) : ∃ I ∈ C, I.Trivial :=
  Le.of_sUnion hC hne h

/-- A contradictory theory has no model. -/
theorem Contradictory.not_satisfies {X : Type*} (M : Model S X) (h : I.Contradictory) :
    ¬ M.Satisfies I := fun hM =>
  h.sound M hM Fin.elim0 Fin.elim0 trivial trivial

/-- The models of a trivial theory are empty. -/
theorem Trivial.isEmpty {X : Type*} (M : Model S X) (h : I.Trivial) (hM : M.Satisfies I) :
    IsEmpty X :=
  ⟨fun x => h.sound M hM Fin.elim0 (fun _ => x) trivial trivial⟩

/-- A contradictory theory is trivial, Lemma 7.5. -/
theorem Contradictory.trivial (h : I.Contradictory) : I.Trivial :=
  (Equiv.id_seq .white (st .white)).ge.trans ((Le.seq .white h (.refl _)).trans
    (Le.seq_le_iff.2 (Le.empty_le_closed _)))

/-- Corollary 7.8: a theory derives a closed diagram when its negation makes
the theory contradictory. -/
theorem le_iff_contradictory {c : Diagram S 0 0} :
    (Diagram.empty .white ≲[I] c) ↔ (I.adjoin (Diagram.empty .white) c.cut).Contradictory := by
  constructor
  · intro h
    have h₁ : Diagram.empty .white ≲[I.adjoin (Diagram.empty .white) c.cut] c.ladj := by
      have h₀ : (Diagram.empty .white).dagger ≲[I.adjoin (Diagram.empty .white) c.cut]
          c.cut.dagger := .hyp (.dagger .new)
      rw [dagger_cut] at h₀
      exact h₀
    exact (Equiv.id_seq .white (Diagram.empty .white)).ge.trans
      ((Le.seq .white (h.of_le (I.le_adjoin _ _)) h₁).trans (Le.counit_left c))
  · intro h
    have h' : c.cut ≲[I] Diagram.empty .black :=
      (Equiv.empty_beside c.cut).ge.trans (Le.deduction h)
    simpa [Region.negative] using h'.cut

/-- Proposition G.4: a non-contradictory theory has a non-contradictory,
syntactically complete extension, by Zorn's lemma. -/
theorem exists_syntacticallyComplete (h : ¬ I.Contradictory) :
    ∃ J : Theory S, I ≤ J ∧ ¬ J.Contradictory ∧ J.SyntacticallyComplete := by
  obtain ⟨J, hIJ, hmax⟩ := zorn_le_nonempty₀ {J : Theory S | ¬ J.Contradictory}
    (fun C hCS hC J hJ => ⟨sUnion C,
      fun h => let ⟨J, hJ, h'⟩ := Contradictory.of_sUnion hC ⟨J, hJ⟩ h; hCS hJ h',
      fun _ hJ => le_sUnion hJ⟩) I h
  refine ⟨J, hIJ, hmax.prop, fun c => ?_⟩
  by_cases hc : (J.adjoin (Diagram.empty .white) c).Contradictory
  · right
    exact le_iff_contradictory.2 (by simpa using hc)
  · left
    exact .of_mem (hmax.le_of_ge hc (J.le_adjoin _ _) _ _ _ _ .new)

end Theory

end DisCoLean.Peirce.Beta
