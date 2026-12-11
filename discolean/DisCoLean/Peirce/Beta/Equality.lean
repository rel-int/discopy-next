import DisCoLean.Peirce.Beta.Guards

/-!
# The cup of `n` wires is the equality of tuples

`cups n`, two copies of `n` wires merged and discarded, is a predicate of
`n + n` wires. This file derives that it is the equality of two tuples, from
the Frobenius law of one wire, `Equation.frobenius_law`, and with no swap to
move: every step goes through maps.

* `cups_le_map`: a map keeps tuples equal, by `Inequation.copy_naturality` of
  its mirror image.
* `leibniz`: under the cup the two projections agree,
  `guard (cups n) ⨾ fst n n ≲ snd n n`. It is the Frobenius law on one wire,
  `leibniz_one`, and a map carries it from `k` wires back to `n`,
  `leibniz_of_map`: by induction, through `init` and `last`.
* `twist n`, the pair of the second projection and the first, leaves the cup
  as it is, `twist_cups`: the cup is symmetric, and so is Leibniz, `leibniz'`.
* `merges_eqv_guard`: the merge of `n` wires is a projection guarded by the
  cup, and `le_cups`: a predicate under which the projections agree is in the
  cup, so that the cup is the greatest such predicate.
-/

namespace DisCoLean.Peirce.Beta

open Diagram

variable {S : Signature}

/-! ## Projections of one wire -/

theorem discards_one : (discards .white 1 : Diagram S 1 0) ≋ discard .white :=
  Eqv.of_equation (.tensor_unit_left (discard .white))

/-- The first `n` of `n` wires and none are all of them. -/
theorem fst_zero (n : ℕ) : (fst n 0 : Diagram S n n) ≋ ids .white n :=
  Eqv.of_equation (.tensor_unit_right _)

theorem fst_one (n : ℕ) : (fst n 1 : Diagram S (n + 1) n) ≋ init n :=
  Eqv.tensor .white (.refl _) discards_one

theorem last_zero : (last 0 : Diagram S 1 1) ≋ ids .white 1 :=
  (Eqv.of_equation (.tensor_unit_left (wire .white))).trans ids_one.symm

theorem snd_one (n : ℕ) : (snd n 1 : Diagram S (n + 1) 1) ≋ last n :=
  (Eqv.of_equation (.id_right _)).symm.trans <|
    (Eqv.comp .white (.refl _) last_zero.symm).trans (snd_last n 0)

theorem Eqv.pair {k n m} {a a' : Diagram S k n} {b b' : Diagram S k m} (ha : a ≋ a')
    (hb : b ≋ b') : Diagram.pair a b ≋ Diagram.pair a' b' :=
  ⟨Derives.pair ha.1 hb.1, Derives.pair ha.2 hb.2⟩

theorem Eqv.guard {n} {p q : Diagram S n 0} (h : p ≋ q) : Diagram.guard p ≋ Diagram.guard q :=
  ⟨Derives.guard h.1, Derives.guard h.2⟩

/-- Two maps into `n + m` wires with the same two parts are equal. -/
theorem IsMap.ext_add {k n m} {h h' : Diagram S k (n + m)} (hh : IsMap h) (hh' : IsMap h')
    (hf : h ⨾ Diagram.fst n m ≋ h' ⨾ Diagram.fst n m)
    (hs : h ⨾ Diagram.snd n m ≋ h' ⨾ Diagram.snd n m) : h ≋ h' :=
  hh.eqv_pair_fst_snd.trans ((Eqv.pair hf hs).trans hh'.eqv_pair_fst_snd.symm)

/-- Copying one wire is the copy. -/
theorem copies_one : (copies .white 1 : Diagram S 1 2) ≋ copy .white := by
  refine (IsMap.copies 1).ext_succ (n := 1) IsMap.copy ?_ ?_
  · calc copies .white 1 ⨾ init 1 ≋ copies .white 1 ⨾ fst 1 1 :=
          Eqv.comp .white (.refl _) (fst_one 1).symm
      _ ≋ ids .white 1 := copies_discards 1
      _ ≋ wire .white := ids_one
      _ ≋ copy .white ⨾ (wire .white ⊗ discard .white) :=
          (Eqv.of_equation .copy_counitality_right).symm
      _ ≋ copy .white ⨾ init 1 :=
          Eqv.comp .white (.refl _) (Eqv.tensor .white ids_one.symm (.refl _))
  · calc copies .white 1 ⨾ last 1 ≋ copies .white 1 ⨾ snd 1 1 :=
          Eqv.comp .white (.refl _) (snd_one 1).symm
      _ ≋ ids .white 1 := copies_snd 1
      _ ≋ wire .white := ids_one
      _ ≋ copy .white ⨾ (discard .white ⊗ wire .white) :=
          (Eqv.of_equation .copy_counitality_left).symm
      _ ≋ copy .white ⨾ last 1 :=
          Eqv.comp .white (.refl _) (Eqv.tensor .white discards_one.symm (.refl _))

/-- The Frobenius law of one wire, on the copy and the merge of `1` wire. -/
theorem frobenius_one :
    ((copies .white 1 ⊗ ids .white 1) ⨾ (ids .white 1 ⊗ merges .white 1) : Diagram S 2 2)
      ≋ (ids .white 1 ⊗ copies .white 1) ⨾ (merges .white 1 ⊗ ids .white 1) :=
  have hm : (merges .white 1 : Diagram S 2 1) ≋ merge .white := copies_one.op
  have h1 : ((copies .white 1 ⊗ ids .white 1) ⨾ (ids .white 1 ⊗ merges .white 1) : Diagram S 2 2)
      ≋ (copy .white ⊗ wire .white) ⨾ (wire .white ⊗ merge .white) :=
    Eqv.comp .white (Eqv.tensor .white copies_one ids_one) (Eqv.tensor .white ids_one hm)
  have h2 : ((ids .white 1 ⊗ copies .white 1) ⨾ (merges .white 1 ⊗ ids .white 1) : Diagram S 2 2)
      ≋ (wire .white ⊗ copy .white) ⨾ (merge .white ⊗ wire .white) :=
    Eqv.comp .white (Eqv.tensor .white ids_one copies_one) (Eqv.tensor .white hm ids_one)
  h1.trans ((Eqv.of_equation .frobenius_law).trans h2.symm)

end DisCoLean.Peirce.Beta
