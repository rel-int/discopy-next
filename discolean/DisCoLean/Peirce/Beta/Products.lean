import DisCoLean.Peirce.Beta.Tuples

/-!
# The product of `n` wires and `m` wires

`fst n m` and `snd n m` are the first `n` and the last `m` of `n + m` wires:
an identity beside a discard. `snd` lands in `0 + m` wires, so it carries the
one cast of this file.

`copies_snd` is the left counit law of `n` wires, `copy_counitality_left` on
one: copying, then discarding the first copy, is the identity. It is a map
into `n` wires, so it is checked on its two parts, `IsMap.ext_succ`, with no
swap to move, unlike the right counit `copies_discards`.

With both counits the conjunction of two relations is below each of them,
`conj_le_left` and `conj_le_right`: with `le_conj` it is their meet.

`copies_fst_snd`: `n + m` wires are the product of `n` wires and `m`
(Proposition 4.4 of Bonchi, Di Giorgio, Haydon and Sobociński,
arXiv:2401.07055), by induction on `m` from `copies_init_last`.
-/

namespace DisCoLean.Peirce.Beta

open Diagram

variable {S : Signature}

/-! ## Casts -/

theorem Diagram.cast_cast {n m n' m' n'' m''} (h : n = n') (h' : m = m') (k : n' = n'')
    (k' : m' = m'') (d : Diagram S n m) :
    (d.cast h h').cast k k' = d.cast (h.trans k) (h'.trans k') := by
  subst h; subst h'; subst k; subst k'; rfl

theorem Diagram.comp_cast {n m k k'} (h : k = k') (x : Diagram S n m) (y : Diagram S m k) :
    x ⨾ y.cast rfl h = (x ⨾ y).cast rfl h := by
  subst h; rfl

namespace Diagram

/-- The first `n` of `n + m` wires. -/
def fst (n m : ℕ) : Diagram S (n + m) n := ids .white n ⊗ discards .white m

/-- The last `m` of `n + m` wires. -/
def snd (n m : ℕ) : Diagram S (n + m) m :=
  (discards .white n ⊗ ids .white m).cast rfl (Nat.zero_add m)

end Diagram

namespace IsMap

theorem fst (n m : ℕ) : IsMap (Diagram.fst n m : Diagram S (n + m) n) :=
  (ids n).tensor (discards m)

theorem snd (n m : ℕ) : IsMap (Diagram.snd n m : Diagram S (n + m) m) :=
  ((discards n).tensor (ids m)).cast rfl (Nat.zero_add m)

/-- Copying, then discarding the first copy before a map into one wire, is
the map. -/
theorem copies_discards_left {k} {g : Diagram S k 1} (hg : IsMap g) :
    Diagram.copies .white k ⨾ (Diagram.discards .white k ⊗ g) ≋ g :=
  (Eqv.of_equation (.id_right
    (Diagram.copies .white k ⨾ (Diagram.discards .white k ⊗ g)))).symm.trans
    (pair_last (discards k) hg)

/-- Copying, then discarding the first copy before a map, is the map after
the same on its wires. -/
theorem copies_discards_comp {j k} {g : Diagram S j k} (hg : IsMap g) :
    Diagram.copies .white j ⨾ (Diagram.discards .white j ⊗ g)
      ≋ g ⨾ (Diagram.copies .white k ⨾ (Diagram.discards .white k ⊗ Diagram.ids .white k)) :=
  (Eqv.comp .white (.refl (Diagram.copies .white j)) <|
    (Eqv.tensor .white hg.comp_discards.symm (Eqv.of_equation (.id_right g)).symm).trans
    (Eqv.of_equation (.interchange g g (Diagram.discards .white k)
      (Diagram.ids .white k))).symm).trans <|
  (Eqv.of_equation (.comp_assoc (Diagram.copies .white j) (g ⊗ g)
    (Diagram.discards .white k ⊗ Diagram.ids .white k))).symm.trans <|
  (Eqv.comp .white hg.comp_copies.symm (.refl _)).trans
    (Eqv.of_equation (.comp_assoc g (Diagram.copies .white k)
      (Diagram.discards .white k ⊗ Diagram.ids .white k)))

end IsMap

/-- The last `m` wires, then a relation: the relation beside a discard. -/
theorem snd_comp {n m j} (e : Diagram S m j) :
    snd n m ⨾ e ≋ (discards .white n ⊗ e).cast rfl (Nat.zero_add j) := by
  have h1 : (snd n m ⨾ e : Diagram S (n + m) j)
      = ((discards .white n ⊗ ids .white m)
          ⨾ e.cast (Nat.zero_add m).symm (Nat.zero_add j).symm).cast rfl (Nat.zero_add j) := by
    rw [snd, Diagram.cast_comp, ← Diagram.comp_cast, Diagram.cast_cast]
  rw [h1]
  exact Eqv.cast rfl _
    (((Eqv.comp .white (.refl _) (Eqv.of_equation (.tensor_unit_left e)).symm).trans
      (Eqv.of_equation (.interchange (discards .white n) (ids .white m)
        (Diagram.unit .white) e))).trans
      (.tensor .white (Eqv.of_equation (.id_right _)) (Eqv.of_equation (.id_left e))))

/-! ## The left counit of `n` wires -/

/-- Copying `n` wires then discarding the first copy is the identity:
`copy_counitality_left` on `n` wires. -/
theorem copies_snd : ∀ k : ℕ, copies .white k ⨾ snd k k ≋ (ids .white k : Diagram S k k)
  | 0 => ((IsMap.copies 0).comp (IsMap.snd 0 0)).eqv_discards
  | k + 1 => by
    have ih : copies .white k ⨾ snd k k ≋ (ids .white k : Diagram S k k) := copies_snd k
    refine ((IsMap.copies (k + 1)).comp (IsMap.snd (k + 1) (k + 1))).ext_succ
      (IsMap.ids (k + 1)) ?_ ?_
    · -- all but the last wire
      have h1 : (copies .white (k + 1)
            ⨾ (discards .white (k + 1) ⊗ init k).cast rfl (Nat.zero_add k) : Diagram S (k + 1) k)
          ≋ init k ⨾ (copies .white k ⨾ snd k k) := by
        rw [snd, Diagram.comp_cast, Diagram.comp_cast, Diagram.comp_cast]
        exact Eqv.cast rfl _ (IsMap.init k).copies_discards_comp
      exact (((Eqv.of_equation (.comp_assoc ..)).trans
        (Eqv.comp .white (.refl _) (snd_comp (init k)))).trans h1).trans
        (((Eqv.comp .white (.refl _) ih).trans (Eqv.of_equation (.id_right _))).trans
          (Eqv.of_equation (.id_left _)).symm)
    · -- the last wire
      exact (((Eqv.of_equation (.comp_assoc ..)).trans
        (Eqv.comp .white (.refl _) (snd_comp (last k)))).trans
        (IsMap.last k).copies_discards_left).trans (Eqv.of_equation (.id_left _)).symm

/-! ## The conjunction is a meet -/

/-- A tensor, then its first wires: at most the first relation. -/
theorem tensor_fst_le {n m n' m'} (a : Diagram S n m) (b : Diagram S n' m') :
    (a ⊗ b) ⨾ fst m m' ≲ fst n n' ⨾ a :=
  calc (a ⊗ b) ⨾ fst m m' ≲ (a ⨾ ids .white m) ⊗ (b ⨾ discards .white m') :=
        .equation (.interchange a b (ids .white m) (discards .white m'))
    _ ≲ (ids .white n ⨾ a) ⊗ (discards .white n' ⨾ Diagram.unit .white) :=
      .tensor .white ((Eqv.of_equation (.id_right a)).trans (Eqv.of_equation (.id_left a)).symm).1
        ((Derives.inequation (.discard_naturality b)).trans
          (.equation_symm (.id_right (discards .white n'))))
    _ ≲ fst n n' ⨾ (a ⊗ Diagram.unit .white) :=
      .equation_symm (.interchange (ids .white n) (discards .white n') a (Diagram.unit .white))
    _ ≲ fst n n' ⨾ a := .comp_right .white _ (.equation (.tensor_unit_right a))

/-- A tensor, then its last wires: at most the second relation. -/
theorem tensor_snd_le {n m n' m'} (a : Diagram S n m) (b : Diagram S n' m') :
    (a ⊗ b) ⨾ snd m m' ≲ snd n n' ⨾ b := by
  have h1 : ((a ⊗ b) ⨾ snd m m' : Diagram S (n + n') m')
      = ((a ⊗ b) ⨾ (discards .white m ⊗ ids .white m')).cast rfl (Nat.zero_add m') := by
    rw [snd, Diagram.comp_cast]
  rw [h1]
  exact (Derives.cast rfl _
    ((Derives.equation (.interchange a b (discards .white m) (ids .white m'))).trans
      (.tensor .white (.inequation (.discard_naturality a)) (.equation (.id_right b))))).trans
    (snd_comp b).2

/-- The conjunction of two relations is in the first. -/
theorem conj_le_left {n m} (a b : Diagram S n m) : conj a b ≲ a :=
  calc conj a b ≲ (copies .white n ⨾ (a ⊗ b)) ⨾ fst m m :=
        .comp_right .white _ ((Derives.equation_symm (.id_right _)).trans
          ((IsMap.copies m).le_comp_iff.1 (copies_discards m).2))
    _ ≲ copies .white n ⨾ ((a ⊗ b) ⨾ fst m m) := .equation (.comp_assoc ..)
    _ ≲ copies .white n ⨾ (fst n n ⨾ a) := .comp_right .white _ (tensor_fst_le a b)
    _ ≲ (copies .white n ⨾ fst n n) ⨾ a := .equation_symm (.comp_assoc ..)
    _ ≲ ids .white n ⨾ a := .comp_left .white (copies_discards n).1 a
    _ ≲ a := .equation (.id_left a)

/-- The conjunction of two relations is in the second. -/
theorem conj_le_right {n m} (a b : Diagram S n m) : conj a b ≲ b :=
  calc conj a b ≲ (copies .white n ⨾ (a ⊗ b)) ⨾ snd m m :=
        .comp_right .white _ ((Derives.equation_symm (.id_right _)).trans
          ((IsMap.copies m).le_comp_iff.1 (copies_snd m).2))
    _ ≲ copies .white n ⨾ ((a ⊗ b) ⨾ snd m m) := .equation (.comp_assoc ..)
    _ ≲ copies .white n ⨾ (snd n n ⨾ b) := .comp_right .white _ (tensor_snd_le a b)
    _ ≲ (copies .white n ⨾ snd n n) ⨾ b := .equation_symm (.comp_assoc ..)
    _ ≲ ids .white n ⨾ b := .comp_left .white (copies_snd n).1 b
    _ ≲ b := .equation (.id_left b)

end DisCoLean.Peirce.Beta
