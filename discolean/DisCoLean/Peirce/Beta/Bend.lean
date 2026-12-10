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

end Diagram

end DisCoLean.Peirce.Beta
