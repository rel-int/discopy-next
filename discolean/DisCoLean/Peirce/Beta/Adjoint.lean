import DisCoLean.Peirce.Beta.Structure

/-!
# Linear adjoints and residuation

Every diagram `c : n → m` has its linear adjoint `c.ladj : m → n`, the mirror
image of its photographic negative, on both sides: Lemmas E.15 and E.18 of
Bonchi, Di Giorgio, Haydon and Sobociński (arXiv:2401.07055), by induction on
the diagram with the proof of their Proposition 5.6. A composition then moves
across an inclusion as a relative sum with the adjoint (`seq_le_iff`), which
gives residuation, Lemma 5.4, and the first three ways to state an inclusion
of Lemma 6.6.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature} {I : Theory S} {n m k : ℕ}

namespace Diagram

namespace Le

/-- The unit of the linear adjunction, Lemma E.15: `id ≲ c ⨾• c⊥`. -/
theorem unit (c : Diagram S n m) : id .white n ≲[I] (c ⨾• c.ladj) := by
  induction c with
  | gen r g =>
    cases r
    · exact inequation (.adjoint g)
    · have h := (inequation (I := I) (.adjoint g)).dagger
      simpa [Diagram.ladj, dagger_cut, cut_genDagger, Region.negative, Diagram.dagger] using h
  | seq r c d ihc ihd =>
    cases r
    · show id .white _ ≲[I] ((c ⨾ d) ⨾• (d.ladj ⨾• c.ladj))
      calc id .white _ ≲[I] (c ⨾• c.ladj) := ihc
        _ ≲[I] ((c ⨾ id .white _) ⨾• c.ladj) := .seq _ (Equiv.seq_id .white c).ge (.refl _)
        _ ≲[I] ((c ⨾ (d ⨾• d.ladj)) ⨾• c.ladj) := .seq _ (.seq _ (.refl _) ihd) (.refl _)
        _ ≲[I] (((c ⨾ d) ⨾• d.ladj) ⨾• c.ladj) :=
          .seq _ (linear_distributivity c d d.ladj) (.refl _)
        _ ≲[I] ((c ⨾ d) ⨾• (d.ladj ⨾• c.ladj)) := (Equiv.seq_assoc .black _ _ _).le
    · show id .white _ ≲[I] ((c ⨾• d) ⨾• (d.ladj ⨾ c.ladj))
      calc id .white _ ≲[I] (c ⨾• c.ladj) := ihc
        _ ≲[I] (c ⨾• (id .white _ ⨾ c.ladj)) := .seq _ (.refl _) (Equiv.id_seq .white _).ge
        _ ≲[I] (c ⨾• ((d ⨾• d.ladj) ⨾ c.ladj)) := .seq _ (.refl _) (.seq _ ihd (.refl _))
        _ ≲[I] (c ⨾• (d ⨾• (d.ladj ⨾ c.ladj))) :=
          .seq _ (.refl _) (linear_distributivity_right d d.ladj c.ladj)
        _ ≲[I] ((c ⨾• d) ⨾• (d.ladj ⨾ c.ladj)) := (Equiv.seq_assoc .black _ _ _).ge
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    cases r
    · show id .white _ ≲[I] ((c ⊗ d) ⨾• (c.ladj ⊗• d.ladj))
      calc id .white _ ≲[I] (id .white _ ⊗ id .white _) := (Equiv.id_prod .white _ _).ge
        _ ≲[I] ((c ⨾• c.ladj) ⊗ (d ⨾• d.ladj)) := .prod _ rfl rfl ihc ihd
        _ ≲[I] ((c ⊗ d) ⨾• (c.ladj ⊗• d.ladj)) := linear_strength c c.ladj d d.ladj
    · show id .white _ ≲[I] ((c ⊗• d) ⨾• (c.ladj ⊗ d.ladj))
      calc id .white _ ≲[I] (id .white _ ⊗ id .white _) := (Equiv.id_prod .white _ _).ge
        _ ≲[I] ((c ⨾• c.ladj) ⊗ (d ⨾• d.ladj)) := .prod _ rfl rfl ihc ihd
        _ ≲[I] ((c ⊗• d) ⨾• (c.ladj ⊗ d.ladj)) := linear_strength_left c c.ladj d d.ladj

/-- The counit of the linear adjunction, Lemma E.15: `c⊥ ⨾ c ≲ id•`. -/
theorem counit (c : Diagram S n m) : (c.ladj ⨾ c) ≲[I] id .black m := by
  have h := (unit (I := I) c.dagger).cut
  simpa [Diagram.ladj, dagger_cut, Region.negative] using h

/-- The linear adjoint is on the left too, Lemma E.18: `id ≲ c⊥ ⨾• c`. -/
theorem unit_left (c : Diagram S n m) : id .white m ≲[I] (c.ladj ⨾• c) := by
  simpa using unit (I := I) c.ladj

/-- The linear adjoint is on the left too, Lemma E.18: `c ⨾ c⊥ ≲ id•`. -/
theorem counit_left (c : Diagram S n m) : (c ⨾ c.ladj) ≲[I] id .black n := by
  simpa using counit (I := I) c.ladj

/-- The linear adjunctions of the diagrams on `n` wires, the axioms `τ` of
Fig. 9: their `γ` are `counit`. -/
theorem copy_adjoint (n : ℕ) :
    id .white n ≲[I] (copy .white n ⨾• merge .black n : Diagram S n n) := by
  have h := unit (I := I) (copy .white n : Diagram S _ _)
  simp only [Diagram.ladj, dagger_copy, cut_merge, Region.negative] at h
  exact h

theorem merge_adjoint (n : ℕ) :
    id .white (n + n) ≲[I] (merge .white n ⨾• copy .black n : Diagram S _ _) := by
  have h := unit (I := I) (merge .white n : Diagram S _ _)
  simp only [Diagram.ladj, dagger_merge, cut_copy, Region.negative] at h
  exact h

theorem discard_adjoint (n : ℕ) :
    id .white n ≲[I] (discard .white n ⨾• start .black n : Diagram S n n) := by
  have h := unit (I := I) (discard .white n : Diagram S _ _)
  simp only [Diagram.ladj, dagger_discard, cut_start, Region.negative] at h
  exact h

theorem start_adjoint (n : ℕ) :
    empty .white ≲[I] (start .white n ⨾• discard .black n : Diagram S 0 0) := by
  have h := unit (I := I) (start .white n : Diagram S _ _)
  simp only [Diagram.ladj, dagger_start, cut_discard, Region.negative] at h
  exact h

theorem dagger_iff {c d : Diagram S n m} : (c.dagger ≲[I] d.dagger) ↔ (c ≲[I] d) :=
  ⟨fun h => by simpa using h.dagger, fun h => h.dagger⟩

theorem cut_iff {c d : Diagram S n m} : (d.cut ≲[I] c.cut) ↔ (c ≲[I] d) :=
  ⟨fun h => by simpa using h.cut, fun h => h.cut⟩

theorem ladj_iff {c d : Diagram S n m} : (d.ladj ≲[I] c.ladj) ↔ (c ≲[I] d) :=
  ⟨fun h => by simpa using h.ladj, fun h => h.ladj⟩

/-- A composition on the right of an inclusion is a relative sum with the
adjoint on its other side. -/
theorem seq_le_iff {a : Diagram S n k} {b : Diagram S k m} {c : Diagram S n m} :
    ((a ⨾ b) ≲[I] c) ↔ (a ≲[I] (c ⨾• b.ladj)) := by
  constructor
  · intro h
    calc a ≲[I] (a ⨾ id .white k) := (Equiv.seq_id .white a).ge
      _ ≲[I] (a ⨾ (b ⨾• b.ladj)) := .seq _ (.refl _) (unit b)
      _ ≲[I] ((a ⨾ b) ⨾• b.ladj) := linear_distributivity a b b.ladj
      _ ≲[I] (c ⨾• b.ladj) := .seq _ h (.refl _)
  · intro h
    calc (a ⨾ b) ≲[I] ((c ⨾• b.ladj) ⨾ b) := .seq _ h (.refl _)
      _ ≲[I] (c ⨾• (b.ladj ⨾ b)) := linear_distributivity_right c b.ladj b
      _ ≲[I] (c ⨾• id .black m) := .seq _ (.refl _) (counit b)
      _ ≲[I] c := (Equiv.seq_id .black c).le

/-- A composition on the left of an inclusion is a relative sum with the
adjoint on its other side. -/
theorem seq_le_iff_left {a : Diagram S n k} {b : Diagram S k m} {c : Diagram S n m} :
    ((a ⨾ b) ≲[I] c) ↔ (b ≲[I] (a.ladj ⨾• c)) := by
  constructor
  · intro h
    calc b ≲[I] (id .white k ⨾ b) := (Equiv.id_seq .white b).ge
      _ ≲[I] ((a.ladj ⨾• a) ⨾ b) := .seq _ (unit_left a) (.refl _)
      _ ≲[I] (a.ladj ⨾• (a ⨾ b)) := linear_distributivity_right a.ladj a b
      _ ≲[I] (a.ladj ⨾• c) := .seq _ (.refl _) h
  · intro h
    calc (a ⨾ b) ≲[I] (a ⨾ (a.ladj ⨾• c)) := .seq _ (.refl _) h
      _ ≲[I] ((a ⨾ a.ladj) ⨾• c) := linear_distributivity a a.ladj c
      _ ≲[I] (id .black n ⨾• c) := .seq _ (counit_left a) (.refl _)
      _ ≲[I] c := (Equiv.id_seq .black c).le

/-- Residuation, Lemma 5.4 and Lemma 6.6 (2): `c ≲ d` when `id ≲ d ⨾• c⊥`. -/
theorem residuation {c d : Diagram S n m} : (c ≲[I] d) ↔ (id .white n ≲[I] (d ⨾• c.ladj)) :=
  ⟨fun h => (unit c).trans (.seq _ h (.refl _)),
    fun h => (Equiv.id_seq .white c).ge.trans (seq_le_iff.2 h)⟩

/-- Right residuation, Lemma 6.6 (3): `c ≲ d` when `id ≲ c⊥ ⨾• d`. -/
theorem residuation_right {c d : Diagram S n m} :
    (c ≲[I] d) ↔ (id .white m ≲[I] (c.ladj ⨾• d)) :=
  ⟨fun h => (unit_left c).trans (.seq _ (.refl _) h),
    fun h => (Equiv.seq_id .white c).ge.trans (seq_le_iff_left.2 h)⟩

/-- Residuation in black: `c ≲ d` when `c ⨾ d⊥ ≲ id•`. -/
theorem coresiduation {c d : Diagram S n m} : (c ≲[I] d) ↔ ((c ⨾ d.ladj) ≲[I] id .black n) :=
  ⟨fun h => (Le.seq _ h (.refl _)).trans (counit_left d),
    fun h => (seq_le_iff.1 h).trans (by simpa using (Equiv.id_seq (I := I) .black d).le)⟩

/-- Right residuation in black: `c ≲ d` when `d⊥ ⨾ c ≲ id•`. -/
theorem coresiduation_right {c d : Diagram S n m} :
    (c ≲[I] d) ↔ ((d.ladj ⨾ c) ≲[I] id .black m) :=
  ⟨fun h => (Le.seq _ (.refl _) h).trans (counit d),
    fun h => (seq_le_iff_left.1 h).trans (by simpa using (Equiv.seq_id (I := I) .black d).le)⟩

end Le

end Diagram

end DisCoLean.Peirce.Beta
