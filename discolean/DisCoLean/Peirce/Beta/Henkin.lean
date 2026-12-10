import DisCoLean.Peirce.Beta.Constant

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

end Henkin

end DisCoLean.Peirce.Beta
