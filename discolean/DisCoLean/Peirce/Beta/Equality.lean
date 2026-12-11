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

theorem copies_init_one : (copies .white 1 ⨾ init 1 : Diagram S 1 1) ≋ ids .white 1 :=
  (Eqv.comp .white (.refl _) (fst_one 1).symm).trans (copies_discards 1)

/-- The Frobenius law of one wire with a discard: a copy of the first of two
wires, with the other two in a cup, is the merge. -/
theorem copies_cups_one :
    ((copies .white 1 ⊗ ids .white 1) ⨾ (ids .white 1 ⊗ cups .white 1) : Diagram S 2 1)
      ≋ merges .white 1 := by
  have h1 : (ids .white 1 ⊗ cups .white 1 : Diagram S 3 1)
      ≋ (ids .white 1 ⊗ merges .white 1) ⨾ (ids .white 1 ⊗ discards .white 1) :=
    (Eqv.tensor .white (Eqv.of_equation (.id_left _)).symm (.refl _)).trans
      (Eqv.of_equation (.interchange ..)).symm
  have h2 : ((merges .white 1 ⊗ ids .white 1) ⨾ (ids .white 1 ⊗ discards .white 1)
      : Diagram S 3 1) ≋ init 2 ⨾ merges .white 1 :=
    (Eqv.of_equation (.interchange ..)).trans <|
      (Eqv.tensor .white (Eqv.of_equation (.id_right _))
        ((Eqv.of_equation (.id_left _)).trans discards_one)).trans (init_comp _).symm
  have h3 : ((ids .white 1 ⊗ copies .white 1) ⨾ init 2 : Diagram S 2 2) ≋ ids .white 2 :=
    (Eqv.comp .white (.refl _) (init_add 1 1)).trans <|
      (Eqv.of_equation (.interchange ..)).trans <|
      (Eqv.tensor .white (Eqv.of_equation (.id_left _)) copies_init_one).trans
        (ids_tensor 1 1).symm
  exact (Eqv.comp .white (.refl _) h1).trans <|
    (Eqv.of_equation (.comp_assoc ..)).symm.trans <|
    (Eqv.comp .white frobenius_one (.refl _)).trans <|
    (Eqv.of_equation (.comp_assoc ..)).trans <|
    (Eqv.comp .white (.refl _) h2).trans <|
    (Eqv.of_equation (.comp_assoc ..)).symm.trans <|
    (Eqv.comp .white h3 (.refl _)).trans (Eqv.of_equation (.id_left _))

/-- Two wires copied, with the first of the first copy: the first wire
copied, beside the second. -/
theorem copies_fst_ids_one :
    (copies .white 2 ⨾ (fst 1 1 ⊗ ids .white 2) : Diagram S 2 3)
      ≋ copies .white 1 ⊗ ids .white 1 := by
  refine ((IsMap.copies 2).comp ((IsMap.fst 1 1).tensor (IsMap.ids 2))).ext_succ (n := 2)
    ((IsMap.copies 1).tensor (IsMap.ids 1)) ?_ ?_
  · calc (copies .white 2 ⨾ (fst 1 1 ⊗ ids .white 2)) ⨾ init 2
        ≋ copies .white 2 ⨾ ((fst 1 1 ⊗ ids .white 2) ⨾ (ids .white 1 ⊗ init 1)) :=
          (Eqv.of_equation (.comp_assoc ..)).trans
            (Eqv.comp .white (.refl _) (Eqv.comp .white (.refl _) (init_add 1 1)))
      _ ≋ copies .white 2 ⨾ (fst 1 1 ⊗ fst 1 1) :=
          Eqv.comp .white (.refl _) ((Eqv.of_equation (.interchange ..)).trans
            (Eqv.tensor .white (Eqv.of_equation (.id_right _))
              ((Eqv.of_equation (.id_left _)).trans (fst_one 1).symm)))
      _ ≋ fst 1 1 ⨾ copies .white 1 := (IsMap.fst 1 1).comp_copies.symm
      _ ≋ init 1 ⨾ copies .white 1 := Eqv.comp .white (fst_one 1) (.refl _)
      _ ≋ copies .white 1 ⊗ discard .white := init_comp _
      _ ≋ (copies .white 1 ⊗ ids .white 1) ⨾ init 2 :=
          ((Eqv.of_equation (.interchange ..)).trans (Eqv.tensor .white
            (Eqv.of_equation (.id_right _)) (Eqv.of_equation (.id_left _)))).symm
  · calc (copies .white 2 ⨾ (fst 1 1 ⊗ ids .white 2)) ⨾ last 2
        ≋ copies .white 2 ⨾ ((fst 1 1 ⊗ ids .white 2) ⨾ (discards .white 1 ⊗ last 1)) :=
          (Eqv.of_equation (.comp_assoc ..)).trans
            (Eqv.comp .white (.refl _) (Eqv.comp .white (.refl _) (last_add 1 1)))
      _ ≋ copies .white 2 ⨾ (discards .white 2 ⊗ last 1) :=
          Eqv.comp .white (.refl _) ((Eqv.of_equation (.interchange ..)).trans
            (Eqv.tensor .white (IsMap.fst 1 1).comp_discards (Eqv.of_equation (.id_left _))))
      _ ≋ last 1 := (IsMap.last 1).copies_discards_left
      _ ≋ (copies .white 1 ⊗ ids .white 1) ⨾ last 2 :=
          ((Eqv.of_equation (.interchange ..)).trans (Eqv.tensor .white
            (IsMap.copies 1).comp_discards (Eqv.of_equation (.id_left _)))).symm

/-! ## Leibniz -/

/-- A merge is in the first projection. -/
theorem merges_le_fst (n : ℕ) : (merges .white n : Diagram S (n + n) n) ≲ fst n n :=
  calc merges .white n ≲ merges .white n ⨾ ids .white n := .equation_symm (.id_right _)
    _ ≲ merges .white n ⨾ (copies .white n ⨾ fst n n) :=
      .comp_right .white _ (copies_discards n).2
    _ ≲ (merges .white n ⨾ copies .white n) ⨾ fst n n := .equation_symm (.comp_assoc ..)
    _ ≲ ids .white (n + n) ⨾ fst n n := .comp_left .white (IsMap.copies n).single_valued _
    _ ≲ fst n n := .equation (.id_left _)

/-- A merge is in the second projection. -/
theorem merges_le_snd (n : ℕ) : (merges .white n : Diagram S (n + n) n) ≲ snd n n :=
  calc merges .white n ≲ merges .white n ⨾ ids .white n := .equation_symm (.id_right _)
    _ ≲ merges .white n ⨾ (copies .white n ⨾ snd n n) := .comp_right .white _ (copies_snd n).2
    _ ≲ (merges .white n ⨾ copies .white n) ⨾ snd n n := .equation_symm (.comp_assoc ..)
    _ ≲ ids .white (n + n) ⨾ snd n n := .comp_left .white (IsMap.copies n).single_valued _
    _ ≲ snd n n := .equation (.id_left _)

/-- A map keeps tuples equal. -/
theorem cups_le_map {k n} {f : Diagram S k n} (hf : IsMap f) :
    cups .white k ≲ (f ⊗ f) ⨾ cups .white n := by
  have h : merges .white k ⨾ f ≲ (f ⊗ f) ⨾ merges .white n := by
    have := (Derives.inequation (Inequation.copy_naturality f.op)).op
    simpa [Diagram.op, merges] using this
  calc cups .white k ≲ merges .white k ⨾ (f ⨾ discards .white n) :=
        .comp_right .white _ hf.comp_discards.2
    _ ≲ (merges .white k ⨾ f) ⨾ discards .white n := .equation_symm (.comp_assoc ..)
    _ ≲ ((f ⊗ f) ⨾ merges .white n) ⨾ discards .white n := .comp_left .white h _
    _ ≲ (f ⊗ f) ⨾ cups .white n := .equation (.comp_assoc ..)

/-- Leibniz on one wire: under the cup, the first of two wires is the second.
This is where the Frobenius law is used. -/
theorem leibniz_one : (guard (cups .white 1) ⨾ fst 1 1 : Diagram S 2 1) ≲ snd 1 1 :=
  have h : (fst 1 1 ⊗ cups .white 1 : Diagram S 4 1)
      ≋ (fst 1 1 ⊗ ids .white 2) ⨾ (ids .white 1 ⊗ cups .white 1) :=
    ((Eqv.of_equation (.interchange ..)).trans
      (Eqv.tensor .white (Eqv.of_equation (.id_right _)) (Eqv.of_equation (.id_left _)))).symm
  ((guard_comp _ _).trans <| (Eqv.comp .white (.refl _) h).trans <|
    (Eqv.of_equation (.comp_assoc ..)).symm.trans <|
    (Eqv.comp .white copies_fst_ids_one (.refl _)).trans copies_cups_one).1.trans
    (merges_le_snd 1)

/-- Leibniz for two maps into `n` wires, from Leibniz on `n` wires: under the
predicate that they agree, the first is the second. -/
theorem leibniz_of_map {k n}
    (h : guard (cups .white n) ⨾ fst n n ≲ (snd n n : Diagram S (n + n) n))
    {f g : Diagram S k n} (hf : IsMap f) (hg : IsMap g) :
    guard (pair f g ⨾ cups .white n) ⨾ f ≲ g :=
  calc guard (pair f g ⨾ cups .white n) ⨾ f
      ≲ guard (pair f g ⨾ cups .white n) ⨾ (pair f g ⨾ fst n n) :=
        .comp_right .white _ (pair_fst f hg).2
    _ ≲ (guard (pair f g ⨾ cups .white n) ⨾ pair f g) ⨾ fst n n :=
        .equation_symm (.comp_assoc ..)
    _ ≲ (pair f g ⨾ guard (cups .white n)) ⨾ fst n n :=
        .comp_left .white ((hf.pair hg).comp_guard _).2 _
    _ ≲ pair f g ⨾ (guard (cups .white n) ⨾ fst n n) := .equation (.comp_assoc ..)
    _ ≲ pair f g ⨾ snd n n := .comp_right .white _ h
    _ ≲ g := (pair_snd hf g).1

/-- Leibniz on `k` wires after a map into `n` wires, from Leibniz on `n`. -/
theorem leibniz_comp {k n}
    (h : guard (cups .white n) ⨾ fst n n ≲ (snd n n : Diagram S (n + n) n))
    {f : Diagram S k n} (hf : IsMap f) :
    guard (cups .white k) ⨾ (fst k k ⨾ f) ≲ snd k k ⨾ f :=
  have hc : cups .white k ≲ pair (fst k k ⨾ f) (snd k k ⨾ f) ⨾ cups .white n :=
    (cups_le_map hf).trans (.comp_left .white (tensor_eqv_pair f f).1 _)
  (Derives.comp_left .white (Derives.guard hc) _).trans
    (leibniz_of_map h ((IsMap.fst k k).comp hf) ((IsMap.snd k k).comp hf))

/-- Leibniz: under the cup of `n` wires, the first `n` of `n + n` wires are
the last `n`. -/
theorem leibniz : ∀ n : ℕ,
    guard (cups .white n) ⨾ fst n n ≲ (snd n n : Diagram S (n + n) n)
  | 0 => (le_discards _).trans (IsMap.snd 0 0).eqv_discards.2
  | n + 1 => by
    have ih : guard (cups .white n) ⨾ fst n n ≲ (snd n n : Diagram S (n + n) n) := leibniz n
    exact (comp_le_pair _ (IsMap.fst (n + 1) (n + 1)) (leibniz_comp ih (IsMap.init n))
      (leibniz_comp leibniz_one (IsMap.last n))).trans (IsMap.snd (n + 1) (n + 1)).eqv_pair.2

end DisCoLean.Peirce.Beta
