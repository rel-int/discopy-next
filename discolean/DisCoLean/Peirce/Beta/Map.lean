import DisCoLean.Peirce.Beta.Adjoint

/-!
# Maps

A map is a diagram with its mirror image as right adjoint: it is total and
single valued, which Proposition C.3 of Bonchi, Di Giorgio, Haydon and
Sobociński (arXiv:2401.07055) shows equivalent to their Definition 4.2, a
homomorphism of comonoids. `IsMap.seq_copy` and `IsMap.seq_discard` are that
half of it: a map commutes with `copy` and `discard`.

`IsMap.seq_equiv_rs` is Proposition 6.4: a map composes in white as its
photographic negative does in black. With `copy` and `discard` as maps it
gives the four exchanges of colour of the proposition. A diagram with no wire
is below the empty one, `Le.scalar`.
-/

namespace DisCoLean.Peirce.Beta

variable {S : Signature} {I : Theory S} {n m k l : ℕ}

namespace Diagram

/-- A diagram with no wire is included in the empty diagram, the truth. -/
theorem Le.scalar (b : Diagram S 0 0) : b ≲[I] empty .white :=
  (Equiv.seq_id .white b).ge.trans (Le.inequation (.discard_natural b))

/-- A map in a theory: total, `id ≲ f ⨾ f†`, and single valued,
`f† ⨾ f ≲ id`. -/
structure IsMap (I : Theory S) (f : Diagram S n m) : Prop where
  total : id .white n ≲[I] (f ⨾ f.dagger)
  single : (f.dagger ⨾ f) ≲[I] id .white m

theorem isMap_id (n : ℕ) : IsMap I (id .white n : Diagram S n n) :=
  ⟨by simpa using (Equiv.seq_id (I := I) .white (id .white n)).ge,
    by simpa using (Equiv.seq_id (I := I) .white (id .white n)).le⟩

theorem isMap_empty : IsMap I (empty .white : Diagram S 0 0) := isMap_id 0

theorem isMap_copy (n : ℕ) : IsMap I (copy .white n : Diagram S _ _) :=
  ⟨(Equiv.equation (.special n)).ge, Le.inequation (.merge_copy n)⟩

theorem isMap_discard (n : ℕ) : IsMap I (discard .white n : Diagram S _ _) :=
  ⟨Le.inequation (.discard_start n), Le.inequation (.start_discard n)⟩

namespace IsMap

variable {f : Diagram S n m}

/-- A map is left adjoint to its mirror image. -/
theorem dagger_seq_le_iff (hf : IsMap I f) {a : Diagram S n l} {b : Diagram S m l} :
    ((f.dagger ⨾ a) ≲[I] b) ↔ (a ≲[I] (f ⨾ b)) := by
  constructor
  · intro h
    calc a ≲[I] (id .white n ⨾ a) := (Equiv.id_seq .white a).ge
      _ ≲[I] ((f ⨾ f.dagger) ⨾ a) := .seq _ hf.total (.refl _)
      _ ≲[I] (f ⨾ (f.dagger ⨾ a)) := (Equiv.seq_assoc .white _ _ _).le
      _ ≲[I] (f ⨾ b) := .seq _ (.refl _) h
  · intro h
    calc (f.dagger ⨾ a) ≲[I] (f.dagger ⨾ (f ⨾ b)) := .seq _ (.refl _) h
      _ ≲[I] ((f.dagger ⨾ f) ⨾ b) := (Equiv.seq_assoc .white _ _ _).ge
      _ ≲[I] (id .white m ⨾ b) := .seq _ hf.single (.refl _)
      _ ≲[I] b := (Equiv.id_seq .white b).le

/-- A map is left adjoint to its mirror image, on the other side. -/
theorem seq_le_iff (hf : IsMap I f) {a : Diagram S l n} {b : Diagram S l m} :
    ((a ⨾ f) ≲[I] b) ↔ (a ≲[I] (b ⨾ f.dagger)) := by
  constructor
  · intro h
    calc a ≲[I] (a ⨾ id .white n) := (Equiv.seq_id .white a).ge
      _ ≲[I] (a ⨾ (f ⨾ f.dagger)) := .seq _ (.refl _) hf.total
      _ ≲[I] ((a ⨾ f) ⨾ f.dagger) := (Equiv.seq_assoc .white _ _ _).ge
      _ ≲[I] (b ⨾ f.dagger) := .seq _ h (.refl _)
  · intro h
    calc (a ⨾ f) ≲[I] ((b ⨾ f.dagger) ⨾ f) := .seq _ h (.refl _)
      _ ≲[I] (b ⨾ (f.dagger ⨾ f)) := (Equiv.seq_assoc .white _ _ _).le
      _ ≲[I] (b ⨾ id .white m) := .seq _ (.refl _) hf.single
      _ ≲[I] b := (Equiv.seq_id .white b).le

/-- Maps compose. -/
theorem comp (hf : IsMap I f) {g : Diagram S m k} (hg : IsMap I g) : IsMap I (f ⨾ g) := by
  constructor
  · show id .white n ≲[I] ((f ⨾ g) ⨾ (g.dagger ⨾ f.dagger))
    calc id .white n ≲[I] (f ⨾ f.dagger) := hf.total
      _ ≲[I] ((f ⨾ id .white m) ⨾ f.dagger) := .seq _ (Equiv.seq_id .white f).ge (.refl _)
      _ ≲[I] ((f ⨾ (g ⨾ g.dagger)) ⨾ f.dagger) := .seq _ (.seq _ (.refl _) hg.total) (.refl _)
      _ ≲[I] (((f ⨾ g) ⨾ g.dagger) ⨾ f.dagger) :=
        .seq _ (Equiv.seq_assoc .white _ _ _).ge (.refl _)
      _ ≲[I] ((f ⨾ g) ⨾ (g.dagger ⨾ f.dagger)) := (Equiv.seq_assoc .white _ _ _).le
  · show ((g.dagger ⨾ f.dagger) ⨾ (f ⨾ g)) ≲[I] id .white k
    calc ((g.dagger ⨾ f.dagger) ⨾ (f ⨾ g)) ≲[I] (g.dagger ⨾ (f.dagger ⨾ (f ⨾ g))) :=
        (Equiv.seq_assoc .white _ _ _).le
      _ ≲[I] (g.dagger ⨾ ((f.dagger ⨾ f) ⨾ g)) :=
        .seq _ (.refl _) (Equiv.seq_assoc .white _ _ _).ge
      _ ≲[I] (g.dagger ⨾ (id .white m ⨾ g)) := .seq _ (.refl _) (.seq _ hf.single (.refl _))
      _ ≲[I] (g.dagger ⨾ g) := .seq _ (.refl _) (Equiv.id_seq .white g).le
      _ ≲[I] id .white k := hg.single

/-- Maps tensor. -/
theorem prod (hf : IsMap I f) {n' m' N M' : ℕ} {g : Diagram S n' m'} (hg : IsMap I g)
    (hn : N = n + n') (hm : M' = m + m') : IsMap I (Diagram.prod .white f g hn hm) := by
  subst hn hm
  constructor
  · show id .white (n + n') ≲[I] ((f ⊗ g) ⨾ (f.dagger ⊗ g.dagger))
    calc id .white (n + n') ≲[I] (id .white n ⊗ id .white n') := (Equiv.id_prod .white n n').ge
      _ ≲[I] ((f ⨾ f.dagger) ⊗ (g ⨾ g.dagger)) := .prod _ rfl rfl hf.total hg.total
      _ ≲[I] ((f ⊗ g) ⨾ (f.dagger ⊗ g.dagger)) := (Equiv.interchange .white _ _ _ _).ge
  · show ((f.dagger ⊗ g.dagger) ⨾ (f ⊗ g)) ≲[I] id .white (m + m')
    calc ((f.dagger ⊗ g.dagger) ⨾ (f ⊗ g)) ≲[I] ((f.dagger ⨾ f) ⊗ (g.dagger ⨾ g)) :=
        (Equiv.interchange .white _ _ _ _).le
      _ ≲[I] (id .white m ⊗ id .white m') := .prod _ rfl rfl hf.single hg.single
      _ ≲[I] id .white (m + m') := (Equiv.id_prod .white m m').le

/-- A map is single valued: it copies what it gives. -/
theorem copy_le (hf : IsMap I f) : (copy .white n ⨾ (f ⊗ f)) ≲[I] (f ⨾ copy .white m) := by
  refine hf.dagger_seq_le_iff.1 ?_
  calc (f.dagger ⨾ (copy .white n ⨾ (f ⊗ f))) ≲[I] ((f.dagger ⨾ copy .white n) ⨾ (f ⊗ f)) :=
      (Equiv.seq_assoc .white _ _ _).ge
    _ ≲[I] ((copy .white m ⨾ (f.dagger ⊗ f.dagger)) ⨾ (f ⊗ f)) :=
      .seq _ (Le.inequation (.copy_natural f.dagger)) (.refl _)
    _ ≲[I] (copy .white m ⨾ ((f.dagger ⊗ f.dagger) ⨾ (f ⊗ f))) :=
      (Equiv.seq_assoc .white _ _ _).le
    _ ≲[I] (copy .white m ⨾ id .white (m + m)) := .seq _ (.refl _) (hf.prod hf rfl rfl).single
    _ ≲[I] copy .white m := (Equiv.seq_id .white _).le

/-- A map is total: it gives something. -/
theorem discard_le (hf : IsMap I f) : discard .white n ≲[I] (f ⨾ discard .white m) :=
  hf.dagger_seq_le_iff.1 (Le.inequation (.discard_natural f.dagger))

/-- A map is a homomorphism of comonoids, Definition 4.2: it commutes with
`copy`. -/
theorem seq_copy (hf : IsMap I f) : (f ⨾ copy .white m) ≈[I] (copy .white n ⨾ (f ⊗ f)) :=
  ⟨Le.inequation (.copy_natural f), hf.copy_le⟩

/-- A map is a homomorphism of comonoids, Definition 4.2: it commutes with
`discard`. -/
theorem seq_discard (hf : IsMap I f) : (f ⨾ discard .white m) ≈[I] discard .white n :=
  ⟨Le.inequation (.discard_natural f), hf.discard_le⟩

/-- Proposition 6.4: a map composes in white as its photographic negative
does in black, `f ⨾ c ≈ (f†)⊥ ⨾• c`. -/
theorem seq_equiv_rs (hf : IsMap I f) (c : Diagram S m l) : (f ⨾ c) ≈[I] (f.cut ⨾• c) := by
  constructor
  · refine Le.seq_le_iff_left.2 ?_
    have h : id .black m ≲[I] (f.ladj ⨾• f.cut) := by
      simpa [Diagram.ladj, Region.negative] using hf.single.cut
    calc c ≲[I] (id .black m ⨾• c) := (Equiv.id_seq .black c).ge
      _ ≲[I] ((f.ladj ⨾• f.cut) ⨾• c) := .seq _ h (.refl _)
      _ ≲[I] (f.ladj ⨾• (f.cut ⨾• c)) := (Equiv.seq_assoc .black _ _ _).le
  · refine hf.dagger_seq_le_iff.1 ?_
    have h : (f.dagger ⨾ f.cut) ≲[I] id .black m := by
      simpa [Diagram.ladj] using Le.counit_left (I := I) f.dagger
    calc (f.dagger ⨾ (f.cut ⨾• c)) ≲[I] ((f.dagger ⨾ f.cut) ⨾• c) :=
        Le.linear_distributivity _ _ _
      _ ≲[I] (id .black m ⨾• c) := .seq _ h (.refl _)
      _ ≲[I] c := (Equiv.id_seq .black c).le

/-- Proposition 6.4 for a cut: a map goes through a negation. -/
theorem seq_cut (hf : IsMap I f) (c : Diagram S m l) : (f ⨾ c.cut) ≈[I] (f ⨾ c).cut :=
  hf.seq_equiv_rs c.cut

end IsMap

/-! ## The exchanges of colour of Proposition 6.4 -/

theorem Equiv.copy_seq (c : Diagram S (n + n) m) :
    (copy .white n ⨾ c) ≈[I] (copy .black n ⨾• c) := by
  simpa [Region.negative] using (isMap_copy (I := I) n).seq_equiv_rs c

theorem Equiv.discard_seq (c : Diagram S 0 m) :
    (discard .white n ⨾ c) ≈[I] (discard .black n ⨾• c) := by
  simpa [Region.negative] using (isMap_discard (I := I) n).seq_equiv_rs c

theorem Equiv.seq_merge (c : Diagram S m (n + n)) :
    (c ⨾ merge .white n) ≈[I] (c ⨾• merge .black n) := by
  simpa [Region.negative] using (Equiv.copy_seq (I := I) c.dagger).dagger

theorem Equiv.seq_start (c : Diagram S m 0) :
    (c ⨾ start .white n) ≈[I] (c ⨾• start .black n) := by
  simpa [Region.negative] using (Equiv.discard_seq (I := I) (n := n) c.dagger).dagger

end Diagram

end DisCoLean.Peirce.Beta
