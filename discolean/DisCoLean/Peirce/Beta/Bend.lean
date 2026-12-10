import DisCoLean.Peirce.Beta.Map

/-!
# The mirror image is the bent diagram

`Equation.slide` lets a diagram slide along a cup as its mirror image. A
diagram with no wire is then its own mirror image, `Equiv.dagger_closed`, a
state `p : 0 → o` is its mirror image bent by a cap, `Equiv.cap_state`, and a
state against an effect is the cap of both, `Equiv.state_seq`: the wires in
the middle of `p ⨾ q` become the outputs of one diagram.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature} {I : Theory S} {n m k o : ℕ}

namespace Diagram

namespace Equiv

/-- The interchange of compositions and tensors along the equations of their
numbers of wires. -/
theorem interchange' (r : Region) {n' k' m' N K M' : ℕ} (a : Diagram S n k)
    (b : Diagram S n' k') (c : Diagram S k m) (d : Diagram S k' m') (hn : N = n + n')
    (hk : K = k + k') (hm : M' = m + m') :
    Diagram.seq r (Diagram.prod r a b hn hk) (Diagram.prod r c d hk hm)
      ≈[I] Diagram.prod r (Diagram.seq r a c) (Diagram.seq r b d) hn hm := by
  subst hn hk hm
  exact interchange r a b c d

theorem cup_zero : (cup .white 0 : Diagram S _ 0) ≈[I] empty .white :=
  id_seq .white (empty .white)

/-- A diagram with no wire is its own mirror image. -/
theorem dagger_closed (c : Diagram S 0 0) : c ≈[I] c.dagger :=
  calc c ≈[I] (c ⨾ empty .white) := (seq_id .white c).symm
    _ ≈[I] ((c ⊗ empty .white) ⨾ cup .white 0) := (seq .white (prod_empty .white c) cup_zero).symm
    _ ≈[I] (Diagram.prod .white (empty .white) c.dagger rfl rfl ⨾ cup .white 0) :=
      equation (.slide c rfl)
    _ ≈[I] (c.dagger ⨾ empty .white) := seq .white (empty_prod .white c.dagger rfl rfl) cup_zero
    _ ≈[I] c.dagger := seq_id .white c.dagger

/-- A state against a cup is its mirror image. -/
theorem state_cup (p : Diagram S 0 o) (h : o = 0 + o) :
    (Diagram.prod .white p (id .white o) h rfl ⨾ cup .white o) ≈[I] p.dagger :=
  calc (Diagram.prod .white p (id .white o) h rfl ⨾ cup .white o)
      ≈[I] (Diagram.prod .white (empty .white) p.dagger h rfl ⨾ cup .white 0) :=
        equation (.slide p h)
    _ ≈[I] (p.dagger ⨾ empty .white) := seq .white (empty_prod .white p.dagger h rfl) cup_zero
    _ ≈[I] p.dagger := seq_id .white p.dagger

/-- A state is its mirror image bent by a cap. -/
theorem cap_state (p : Diagram S 0 o) (h : o = 0 + o) :
    (cap .white o ⨾ Diagram.prod .white p.dagger (id .white o) rfl h) ≈[I] p := by
  simpa using (state_cup (I := I) p h).dagger

/-- A state against an effect is the cap of the mirror image of the state
beside the effect. -/
theorem state_seq (p : Diagram S 0 o) (q : Diagram S o 0) :
    (p ⨾ q) ≈[I] (cap .white o ⨾ (p.dagger ⊗ q)) := by
  have h : o = 0 + o := (Nat.zero_add o).symm
  calc (p ⨾ q) ≈[I] ((cap .white o ⨾ Diagram.prod .white p.dagger (id .white o) rfl h)
        ⨾ Diagram.prod .white (empty .white) q h rfl) :=
        (seq .white (cap_state p h) (empty_prod .white q h rfl)).symm
    _ ≈[I] (cap .white o ⨾ (Diagram.prod .white p.dagger (id .white o) rfl h
        ⨾ Diagram.prod .white (empty .white) q h rfl)) := seq_assoc .white _ _ _
    _ ≈[I] (cap .white o ⨾ ((p.dagger ⨾ empty .white) ⊗ (id .white o ⨾ q))) :=
        seq .white (refl _) (interchange' .white _ _ _ _ rfl h rfl)
    _ ≈[I] (cap .white o ⨾ (p.dagger ⊗ q)) :=
        seq .white (refl _) (prod .white rfl rfl (seq_id .white p.dagger) (id_seq .white q))

end Equiv

/-! ## The name of a diagram and the closed form of an inclusion -/

/-- The name of a diagram: its inputs bent to outputs by a cap. -/
def name (c : Diagram S n m) : Diagram S 0 (n + m) := cap .white n ⨾ (id .white n ⊗ c)

/-- A diagram is its name bent back by a cup. -/
theorem Equiv.yank (c : Diagram S n m) (h : n + n + m = n + (n + m)) (h₀ : m = 0 + m) :
    (Diagram.prod .white (id .white n) (name c) rfl h
      ⨾ Diagram.prod .white (cup .white n) (id .white m) rfl h₀) ≈[I] c := by
  have h₁ : n + n + n = n + (n + n) := Nat.add_assoc n n n
  have hn : n = 0 + n := (Nat.zero_add n).symm
  have e₁ : Diagram.prod .white (id .white n) (name c) rfl h
      ≈[I] (Diagram.prod .white (id .white n) (cap .white n) rfl h₁
        ⨾ (id .white (n + n) ⊗ c)) :=
    calc Diagram.prod .white (id .white n) (name c) rfl h
        ≈[I] Diagram.prod .white (id .white n ⨾ id .white n) (name c) rfl h :=
          prod .white rfl h (id_seq .white _).symm (refl _)
      _ ≈[I] (Diagram.prod .white (id .white n) (cap .white n) rfl h₁
          ⨾ Diagram.prod .white (id .white n) (id .white n ⊗ c) h₁ h) :=
          (interchange' .white _ _ _ _ rfl h₁ h).symm
      _ ≈[I] (Diagram.prod .white (id .white n) (cap .white n) rfl h₁
          ⨾ ((id .white n ⊗ id .white n) ⊗ c)) :=
          seq .white (refl _) (prod_assoc .white _ _ _ rfl rfl h₁ h).symm
      _ ≈[I] (Diagram.prod .white (id .white n) (cap .white n) rfl h₁
          ⨾ (id .white (n + n) ⊗ c)) :=
          seq .white (refl _) (prod .white rfl rfl (id_prod .white n n) (refl _))
  have e₂ : ((id .white (n + n) ⊗ c) ⨾ Diagram.prod .white (cup .white n) (id .white m) rfl h₀)
      ≈[I] (Diagram.prod .white (cup .white n) (id .white n) rfl hn ⨾ c) :=
    calc ((id .white (n + n) ⊗ c) ⨾ Diagram.prod .white (cup .white n) (id .white m) rfl h₀)
        ≈[I] Diagram.prod .white (id .white (n + n) ⨾ cup .white n) (c ⨾ id .white m) rfl h₀ :=
          interchange' .white _ _ _ _ rfl rfl h₀
      _ ≈[I] Diagram.prod .white (cup .white n ⨾ empty .white) (id .white n ⨾ c) rfl h₀ :=
          prod .white rfl h₀ ((id_seq .white _).trans (seq_id .white _).symm)
            ((seq_id .white _).trans (id_seq .white _).symm)
      _ ≈[I] (Diagram.prod .white (cup .white n) (id .white n) rfl hn
          ⨾ Diagram.prod .white (empty .white) c hn h₀) :=
          (interchange' .white _ _ _ _ rfl hn h₀).symm
      _ ≈[I] (Diagram.prod .white (cup .white n) (id .white n) rfl hn ⨾ c) :=
          seq .white (refl _) (empty_prod .white c hn h₀)
  calc (Diagram.prod .white (id .white n) (name c) rfl h
        ⨾ Diagram.prod .white (cup .white n) (id .white m) rfl h₀)
      ≈[I] ((Diagram.prod .white (id .white n) (cap .white n) rfl h₁ ⨾ (id .white (n + n) ⊗ c))
        ⨾ Diagram.prod .white (cup .white n) (id .white m) rfl h₀) := seq .white e₁ (refl _)
    _ ≈[I] (Diagram.prod .white (id .white n) (cap .white n) rfl h₁
        ⨾ ((id .white (n + n) ⊗ c) ⨾ Diagram.prod .white (cup .white n) (id .white m) rfl h₀)) :=
        seq_assoc .white _ _ _
    _ ≈[I] (Diagram.prod .white (id .white n) (cap .white n) rfl h₁
        ⨾ (Diagram.prod .white (cup .white n) (id .white n) rfl hn ⨾ c)) :=
        seq .white (refl _) e₂
    _ ≈[I] ((Diagram.prod .white (id .white n) (cap .white n) rfl h₁
        ⨾ Diagram.prod .white (cup .white n) (id .white n) rfl hn) ⨾ c) :=
        (seq_assoc .white _ _ _).symm
    _ ≈[I] (id .white n ⨾ c) := seq .white (equation (.snake h₁ rfl hn)) (refl _)
    _ ≈[I] c := id_seq .white c

/-- An inclusion of diagrams is the inclusion of their names. -/
theorem Le.name_iff {c d : Diagram S n m} : (name c ≲[I] name d) ↔ (c ≲[I] d) := by
  constructor
  · intro h
    have h₁ : n + n + m = n + (n + m) := Nat.add_assoc n n m
    have h₀ : m = 0 + m := (Nat.zero_add m).symm
    exact (Equiv.yank c h₁ h₀).ge.trans
      ((Le.seq _ (Le.prod _ rfl h₁ (.refl _) h) (.refl _)).trans (Equiv.yank d h₁ h₀).le)
  · intro h
    exact Le.seq _ (.refl _) (Le.prod _ rfl rfl (.refl _) h)

/-- The closed diagram of an inclusion, Lemma 6.6 (5): it holds when the
first diagram is included in the second. -/
def closed (c d : Diagram S n m) : Diagram S 0 0 := name d ⨾• (name c).ladj

/-- Lemma 6.6 (5): an inclusion holds exactly when its closed diagram does. -/
theorem Le.closed_iff {c d : Diagram S n m} : (c ≲[I] d) ↔ (empty .white ≲[I] closed c d) :=
  Le.name_iff.symm.trans Le.residuation

end Diagram

end DisCoLean.Peirce.Beta
