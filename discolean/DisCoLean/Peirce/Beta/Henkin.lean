import DisCoLean.Peirce.Beta.Constant
import DisCoLean.Peirce.Beta.Theory
import Mathlib.Data.Finset.Basic

/-!
# Witness constants

The constants of a Henkin theory, Theorem 8.3 of Bonchi, Di Giorgio, Haydon
and Sobociński (arXiv:2401.07055). The paper enumerates the diagrams `1 → 0`
and adds a witness for each, ω times. Here the constants are indexed by the
diagrams themselves, so that there is nothing to enumerate and no hypothesis
on the signature: a constant of level `n` is a diagram `1 → 0` on the
constants of the levels below, `Henkin.Below S n`, and it is the witness of
that diagram. `Henkin.sig S` adds all of them to `S`, and `exists_const` says
that they are enough: a diagram has finitely many boxes, so every diagram
`1 → 0` of `Henkin.sig S` is one of some level and has its constant.

`Henkin.theory I A` is a theory `I` with the axioms of the witnesses in a set
`A`: a witness `κ` of `c` is a map, total and single valued, and `c` holds of
it if it holds of anything, `st ⨾ c ≲ κ ⨾ c`. A derivation uses finitely many
axioms, hence the witnesses of a finite set, `Le.finite`.
-/

namespace DisCoLean.Peirce.Beta

theorem Signature.Hom.ext {S S' : Signature} {ι ι' : S.Hom S'} (h : ι.rel = ι'.rel) :
    ι = ι' := by
  cases ι; cases ι'; cases h; rfl

/-- The inclusion of a signature in its extension by constants. -/
def Signature.incl (S : Signature) (K : Type) : S.Hom (S.addConst K) :=
  ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩

/-- A function between constants, as a morphism of signatures. -/
def Signature.mapConst (S : Signature) {K K' : Type} (f : K → K') :
    (S.addConst K).Hom (S.addConst K') :=
  ⟨Sum.map _root_.id f, by rintro (R | k) <;> rfl, by rintro (R | k) <;> rfl⟩

variable {S S' S'' : Signature}

namespace Diagram

@[simp] theorem map_cast (ι : S.Hom S') {n m n' m' : ℕ} (h : n = n') (h' : m = m')
    (c : Diagram S n m) : (c.cast h h').map ι = (c.map ι).cast h h' := by
  subst h h'; rfl

@[simp] theorem cast_cast {n m n' m' n'' m'' : ℕ} (h₁ : n = n') (h₁' : m = m')
    (h₂ : n' = n'') (h₂' : m' = m'') (c : Diagram S n m) :
    (c.cast h₁ h₁').cast h₂ h₂' = c.cast (h₁.trans h₂) (h₁'.trans h₂') := by
  subst h₁ h₁' h₂ h₂'; rfl

/-- Renaming twice is renaming along the composition. -/
theorem map_map (ι : S.Hom S') (ι' : S'.Hom S'') {n m : ℕ} (c : Diagram S n m) :
    (c.map ι).map ι' = c.map (ι.comp ι') := by
  induction c with
  | gen r g => cases g <;> simp [map, Signature.Hom.comp]
  | seq r c d ihc ihd => simp [ihc, ihd]
  | prod r c d hn hm ihc ihd => simp [ihc, ihd]

end Diagram

namespace Henkin

/-- The constants of the levels below `n`: a constant of level `n` is a
diagram `1 → 0` on them. -/
def Below (S : Signature) : ℕ → Type
  | 0 => Empty
  | n + 1 => Below S n ⊕ Diagram (S.addConst (Below S n)) 1 0

/-- The witness constants: one for each diagram `1 → 0` of each level. -/
def Const (S : Signature) : Type := Σ n, Diagram (S.addConst (Below S n)) 1 0

/-- The level of a witness constant. -/
def Const.level (κ : Const S) : ℕ := κ.1

/-- A constant of a level below `n`, as a witness constant. -/
def embed (S : Signature) : (n : ℕ) → Below S n → Const S
  | _ + 1, .inl κ => embed S _ κ
  | n + 1, .inr c => ⟨n, c⟩

/-- A constant below a level is of a lower level. -/
theorem level_embed : ∀ (n : ℕ) (κ : Below S n), (embed S n κ).level < n
  | n + 1, .inl κ => Nat.lt_succ_of_lt (level_embed n κ)
  | n + 1, .inr _ => Nat.lt_succ_self n

/-- The signature with every witness constant. -/
abbrev sig (S : Signature) : Signature := S.addConst (Const S)

/-- A diagram of a level, on every witness constant. -/
def up (n : ℕ) {a b : ℕ} (c : Diagram (S.addConst (Below S n)) a b) : Diagram (sig S) a b :=
  c.map (S.mapConst (embed S n))

/-- The diagram that a constant is the witness of. -/
def Const.diagram (κ : Const S) : Diagram (sig S) 1 0 := up κ.1 κ.2

/-- A diagram of a level, one level up. -/
def raise {n a b : ℕ} (c : Diagram (S.addConst (Below S n)) a b) :
    Diagram (S.addConst (Below S (n + 1))) a b :=
  c.map (S.mapConst Sum.inl)

theorem up_raise {n a b : ℕ} (c : Diagram (S.addConst (Below S n)) a b) :
    up (n + 1) (raise c) = up n c :=
  (Diagram.map_map _ _ c).trans (congrArg (fun ι => c.map ι)
    (Signature.Hom.ext (funext fun R => by rcases R with R | κ <;> rfl)))

/-- Every diagram on the witness constants is one of some level, and of
every level above. -/
theorem exists_up {a b : ℕ} (d : Diagram (sig S) a b) :
    ∃ n, ∀ n', n ≤ n' → ∃ c : Diagram (S.addConst (Below S n')) a b, up n' c = d := by
  have step {a b : ℕ} {d : Diagram (sig S) a b} {n : ℕ}
      (h : ∃ c : Diagram (S.addConst (Below S n)) a b, up n c = d) :
      ∀ n', n ≤ n' → ∃ c : Diagram (S.addConst (Below S n')) a b, up n' c = d := by
    intro n' hn
    induction n', hn using Nat.le_induction with
    | base => exact h
    | succ n' _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨raise c, by rw [up_raise, hc]⟩
  induction d with
  | gen r g =>
    rcases g with (R | ⟨i, c⟩) | (R | ⟨i, c⟩) | _ | _ | _ | _ | _ | _ | _
    · exact ⟨0, step ⟨@Diagram.gen (S.addConst (Below S 0)) r (.box (Sum.inl R)), rfl⟩⟩
    · exact ⟨i + 1, step
        ⟨@Diagram.gen (S.addConst (Below S (i + 1))) r (.box (Sum.inr (Sum.inr c))), rfl⟩⟩
    · exact ⟨0, step ⟨@Diagram.gen (S.addConst (Below S 0)) r (.cobox (Sum.inl R)), rfl⟩⟩
    · exact ⟨i + 1, step
        ⟨@Diagram.gen (S.addConst (Below S (i + 1))) r (.cobox (Sum.inr (Sum.inr c))), rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .copy, rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .discard, rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .merge, rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .start, rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .empty, rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .wire, rfl⟩⟩
    · exact ⟨0, step ⟨.gen r .swap, rfl⟩⟩
  | seq r c d ihc ihd =>
    obtain ⟨n₁, h₁⟩ := ihc
    obtain ⟨n₂, h₂⟩ := ihd
    refine ⟨max n₁ n₂, fun n' hn => ?_⟩
    obtain ⟨c', rfl⟩ := h₁ n' (le_trans (le_max_left _ _) hn)
    obtain ⟨d', rfl⟩ := h₂ n' (le_trans (le_max_right _ _) hn)
    exact ⟨.seq r c' d', rfl⟩
  | prod r c d hn hm ihc ihd =>
    obtain ⟨n₁, h₁⟩ := ihc
    obtain ⟨n₂, h₂⟩ := ihd
    refine ⟨max n₁ n₂, fun n' hn' => ?_⟩
    obtain ⟨c', rfl⟩ := h₁ n' (le_trans (le_max_left _ _) hn')
    obtain ⟨d', rfl⟩ := h₂ n' (le_trans (le_max_right _ _) hn')
    exact ⟨.prod r c' d' hn hm, rfl⟩

/-- Every diagram `1 → 0` on the witness constants has its witness constant. -/
theorem exists_const (d : Diagram (sig S) 1 0) : ∃ κ : Const S, κ.diagram = d := by
  obtain ⟨n, h⟩ := exists_up d
  obtain ⟨c, hc⟩ := h n le_rfl
  exact ⟨⟨n, c⟩, hc⟩

/-- A witness constant, as a diagram. -/
abbrev Const.box (κ : Const S) : Diagram (sig S) 0 1 := Diagram.box (S := sig S) (Sum.inr κ)

/-- The axioms of a witness constant `κ` of a diagram `c`: it is a map, i.e.
total and single valued, and `c` holds of it if it holds of anything. -/
inductive Axioms (κ : Const S) : Theory (sig S)
  | total : Axioms κ (Diagram.empty .white) (κ.box ⨾ κ.box.dagger)
  | single : Axioms κ (κ.box.dagger ⨾ κ.box) (Diagram.id .white 1)
  | witness : Axioms κ (Diagram.st .white ⨾ κ.diagram) (κ.box ⨾ κ.diagram)

/-- A theory with the axioms of the witnesses in a set `A`. -/
def theory (I : Theory S) (A : Set (Const S)) : Theory (sig S) :=
  fun _ _ c d => I.map (S.incl (Const S)) c d ∨ ∃ κ ∈ A, Axioms κ c d

theorem theory_mono (I : Theory S) {A B : Set (Const S)} (h : A ⊆ B) :
    theory I A ≤ theory I B :=
  fun _ _ _ _ hc => hc.imp_right fun ⟨κ, hκ, hc⟩ => ⟨κ, h hκ, hc⟩

open Diagram in
/-- A derivation uses the witnesses of a finite set. -/
theorem Le.finite {I : Theory S} {A : Set (Const S)} {n m : ℕ} {c d : Diagram (sig S) n m}
    (h : c ≲[theory I A] d) :
    ∃ F : Finset (Const S), ↑F ⊆ A ∧ (c ≲[theory I (↑F : Set (Const S))] d) := by
  classical
  have both (F₁ F₂ : Finset (Const S)) (h₁ : (↑F₁ : Set (Const S)) ⊆ A)
      (h₂ : (↑F₂ : Set (Const S)) ⊆ A) :
      (↑(F₁ ∪ F₂) : Set (Const S)) ⊆ A
        ∧ theory I (↑F₁ : Set (Const S)) ≤ theory I (↑(F₁ ∪ F₂) : Set (Const S))
        ∧ theory I (↑F₂ : Set (Const S)) ≤ theory I (↑(F₁ ∪ F₂) : Set (Const S)) := by
    refine ⟨?_, theory_mono I ?_, theory_mono I ?_⟩
    · intro κ hκ
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hκ) with hκ | hκ
      exacts [h₁ (Finset.mem_coe.2 hκ), h₂ (Finset.mem_coe.2 hκ)]
    · exact fun κ hκ => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hκ))
    · exact fun κ hκ => Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hκ))
  have one {n m : ℕ} {c d : Diagram (sig S) n m} (h : theory I A c d) :
      ∃ F : Finset (Const S), ↑F ⊆ A ∧ theory I (↑F : Set (Const S)) c d := by
    rcases h with h | ⟨κ, hκ, h⟩
    · exact ⟨∅, by simp, Or.inl h⟩
    · exact ⟨{κ}, by simpa using hκ, Or.inr ⟨κ, by simp, h⟩⟩
  induction h with
  | refl c => exact ⟨∅, by simp, .refl c⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨F₁, h₁, d₁⟩ := ih₁
    obtain ⟨F₂, h₂, d₂⟩ := ih₂
    obtain ⟨hA, l₁, l₂⟩ := both F₁ F₂ h₁ h₂
    exact ⟨F₁ ∪ F₂, hA, (d₁.of_le l₁).trans (d₂.of_le l₂)⟩
  | seq r _ _ ih₁ ih₂ =>
    obtain ⟨F₁, h₁, d₁⟩ := ih₁
    obtain ⟨F₂, h₂, d₂⟩ := ih₂
    obtain ⟨hA, l₁, l₂⟩ := both F₁ F₂ h₁ h₂
    exact ⟨F₁ ∪ F₂, hA, .seq r (d₁.of_le l₁) (d₂.of_le l₂)⟩
  | prod r hn hm _ _ ih₁ ih₂ =>
    obtain ⟨F₁, h₁, d₁⟩ := ih₁
    obtain ⟨F₂, h₂, d₂⟩ := ih₂
    obtain ⟨hA, l₁, l₂⟩ := both F₁ F₂ h₁ h₂
    exact ⟨F₁ ∪ F₂, hA, .prod r hn hm (d₁.of_le l₁) (d₂.of_le l₂)⟩
  | ax h => exact ⟨∅, by simp, .ax h⟩
  | hyp h =>
    cases h with
    | base h => obtain ⟨F, hF, h⟩ := one h; exact ⟨F, hF, .hyp (.base h)⟩
    | dagger h => obtain ⟨F, hF, h⟩ := one h; exact ⟨F, hF, .hyp (.dagger h)⟩
    | cut h => obtain ⟨F, hF, h⟩ := one h; exact ⟨F, hF, .hyp (.cut h)⟩
    | ladj h => obtain ⟨F, hF, h⟩ := one h; exact ⟨F, hF, .hyp (.ladj h)⟩

end Henkin

end DisCoLean.Peirce.Beta
