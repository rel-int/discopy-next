import DisCoLean.Peirce.Beta.Calculus

/-!
# Morphisms of signatures

A morphism of signatures `ι : S.Hom S'` sends each relation symbol of `S` to
one of `S'` with the same numbers of wires, e.g. the inclusion of a signature
in one with more constants. `Diagram.map ι` renames the boxes of a diagram,
`Theory.map ι` the axioms of a theory, and `Le.map` the derivations: this is
Lemma 7.12 of Bonchi, Di Giorgio, Haydon and Sobociński (arXiv:2401.07055),
what a theory derives, a larger one derives on a larger signature.

On the side of the models, `Model.reduct ι` forgets the symbols `ι` does not
reach, and a diagram of `S` denotes in the reduct what its image denotes in
the model, `sem_map`: a model of a larger theory is one of the smaller.
-/

namespace DisCoLean.Peirce.Beta

/-- A morphism of signatures: a relation symbol for each relation symbol, with
the same numbers of wires in and out. -/
structure Signature.Hom (S S' : Signature) where
  rel : S.Rel → S'.Rel
  dom : ∀ R, S'.dom (rel R) = S.dom R
  cod : ∀ R, S'.cod (rel R) = S.cod R

/-- The identity morphism of a signature. -/
def Signature.Hom.id (S : Signature) : S.Hom S := ⟨fun R => R, fun _ => rfl, fun _ => rfl⟩

/-- The composition of two morphisms of signatures. -/
def Signature.Hom.comp {S S' S'' : Signature} (ι : S.Hom S') (κ : S'.Hom S'') : S.Hom S'' :=
  ⟨fun R => κ.rel (ι.rel R), fun R => (κ.dom _).trans (ι.dom R),
    fun R => (κ.cod _).trans (ι.cod R)⟩

variable {S S' : Signature} (ι : S.Hom S')

namespace Diagram

variable {n m k n' m' N M' : ℕ}

theorem cut_cast {a b : ℕ} (h : n = a) (h' : m = b) (c : Diagram S n m) :
    cut (c.cast h h') = (cut c).cast h h' := by
  subst h h'; rfl

theorem dagger_cast {a b : ℕ} (h : n = a) (h' : m = b) (c : Diagram S n m) :
    dagger (c.cast h h') = (dagger c).cast h' h := by
  subst h h'; rfl

/-- The diagram of the larger signature, each box renamed. -/
def map : {n m : ℕ} → Diagram S n m → Diagram S' n m
  | _, _, gen r (.box R) => (gen r (.box (ι.rel R))).cast (ι.dom R) (ι.cod R)
  | _, _, gen r (.cobox R) => (gen r (.cobox (ι.rel R))).cast (ι.cod R) (ι.dom R)
  | _, _, gen r .copy => gen r .copy
  | _, _, gen r .discard => gen r .discard
  | _, _, gen r .merge => gen r .merge
  | _, _, gen r .start => gen r .start
  | _, _, gen r .empty => gen r .empty
  | _, _, gen r .wire => gen r .wire
  | _, _, gen r .swap => gen r .swap
  | _, _, seq r c d => seq r (map c) (map d)
  | _, _, prod r c d hn hm => prod r (map c) (map d) hn hm

@[simp] theorem map_seq (r : Region) (c : Diagram S n k) (d : Diagram S k m) :
    map ι (seq r c d) = seq r (map ι c) (map ι d) := rfl

@[simp] theorem map_prod (r : Region) (c : Diagram S n m) (d : Diagram S n' m')
    (hn : N = n + n') (hm : M' = m + m') :
    map ι (prod r c d hn hm) = prod r (map ι c) (map ι d) hn hm := rfl

@[simp] theorem map_cp (r : Region) : map ι (cp r) = cp r := rfl
@[simp] theorem map_dc (r : Region) : map ι (dc r) = dc r := rfl
@[simp] theorem map_mg (r : Region) : map ι (mg r) = mg r := rfl
@[simp] theorem map_st (r : Region) : map ι (st r) = st r := rfl
@[simp] theorem map_empty (r : Region) : map ι (empty r) = empty r := rfl
@[simp] theorem map_wire (r : Region) : map ι (wire r) = wire r := rfl
@[simp] theorem map_sw (r : Region) : map ι (sw r) = sw r := rfl

theorem map_box (r : Region) (R : S.Rel) :
    map ι (gen r (.box R)) = (gen r (.box (ι.rel R))).cast (ι.dom R) (ι.cod R) := rfl

theorem map_cobox (r : Region) (R : S.Rel) :
    map ι (gen r (.cobox R)) = (gen r (.cobox (ι.rel R))).cast (ι.cod R) (ι.dom R) := rfl

@[simp] theorem map_cut (c : Diagram S n m) : map ι (cut c) = cut (map ι c) := by
  induction c with
  | gen r g => cases g <;> first | rfl | simp [map, cut_cast]
  | seq r c d ihc ihd => simp [ihc, ihd]
  | prod r c d hn hm ihc ihd => simp [ihc, ihd]

@[simp] theorem map_dagger (c : Diagram S n m) : map ι (dagger c) = dagger (map ι c) := by
  induction c with
  | gen r g => cases g <;> first | rfl | simp [map, dagger, genDagger, dagger_cast]
  | seq r c d ihc ihd => simp [ihc, ihd]
  | prod r c d hn hm ihc ihd => simp [ihc, ihd]

@[simp] theorem map_ladj (c : Diagram S n m) : map ι (ladj c) = ladj (map ι c) := by
  simp [ladj]

@[simp] theorem map_id (r : Region) (n : ℕ) : map ι (id r n) = id r n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [id, ih]

@[simp] theorem map_swapOne (r : Region) (n : ℕ) : map ι (swapOne r n) = swapOne r n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [swapOne, ih]

@[simp] theorem map_copy (r : Region) (n : ℕ) : map ι (copy r n) = copy r n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copy, ih]

@[simp] theorem map_discard (r : Region) (n : ℕ) : map ι (discard r n) = discard r n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [discard, ih]

@[simp] theorem map_merge (r : Region) (n : ℕ) : map ι (merge r n) = merge r n := by
  rw [merge, map_dagger, map_copy]; rfl

@[simp] theorem map_start (r : Region) (n : ℕ) : map ι (start r n) = start r n := by
  rw [start, map_dagger, map_discard]; rfl

@[simp] theorem map_cup (r : Region) (n : ℕ) : map ι (cup r n) = cup r n := by simp [cup]

@[simp] theorem map_cap (r : Region) (n : ℕ) : map ι (cap r n) = cap r n := by simp [cap]

@[simp] theorem map_proj (i : Fin n) : map ι (proj i : Diagram S n 1) = proj i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    unfold proj
    split_ifs <;> simp [ih]

@[simp] theorem map_select (f : Fin m → Fin n) : map ι (select f : Diagram S n m) = select f := by
  induction m with
  | zero => simp [select]
  | succ m ih => simp [select, ih]

/-- The image of an equation of the calculus is one. -/
theorem Equation.map {c d : Diagram S n m} (h : Equation c d) :
    Equation (c.map ι) (d.map ι) := by
  cases h with
  | box_slide R =>
    have key : ∀ {a b : ℕ} (ha : S'.dom (ι.rel R) = a) (hb : S'.cod (ι.rel R) = b),
        Equation ((((box (ι.rel R)).cast ha hb) ⊗ id .white b) ⨾ cup .white b)
          ((id .white a ⊗ (gen .white (.cobox (ι.rel R))).cast hb ha) ⨾ cup .white a) := by
      intro a b ha hb; subst ha hb; exact .box_slide _
    simpa [map_box, map_cobox] using key (ι.dom R) (ι.cod R)
  | _ => simp only [map_seq, map_prod, map_id, map_swapOne, map_copy, map_merge, map_select,
      map_cp, map_dc, map_mg, map_empty, map_wire, map_sw]; constructor

/-- The image of an inequation of the calculus is one. -/
theorem Inequation.map {c d : Diagram S n m} (h : Inequation c d) :
    Inequation (c.map ι) (d.map ι) := by
  cases h with
  | box_adjoint R =>
    have key : ∀ {a b : ℕ} (ha : S'.dom (ι.rel R) = a) (hb : S'.cod (ι.rel R) = b),
        Inequation (id .white a)
          (((box (ι.rel R)).cast ha hb) ⨾• (gen .black (.cobox (ι.rel R))).cast hb ha) := by
      intro a b ha hb; subst ha hb; exact .box_adjoint _
    simpa [map_box, map_cobox] using key (ι.dom R) (ι.cod R)
  | cobox_adjoint R =>
    have key : ∀ {a b : ℕ} (ha : S'.dom (ι.rel R) = a) (hb : S'.cod (ι.rel R) = b),
        Inequation (id .white b)
          ((gen .black (.cobox (ι.rel R))).cast hb ha ⨾• ((box (ι.rel R)).cast ha hb)) := by
      intro a b ha hb; subst ha hb; exact .cobox_adjoint _
    simpa [map_box, map_cobox] using key (ι.dom R) (ι.cod R)
  | start_discard n =>
    simp only [map_seq, map_discard, map_start, map_empty]; exact .start_discard n
  | _ => simp only [map_seq, map_prod, map_id, map_copy, map_discard, map_merge, map_start,
      map_empty, map_sw]; constructor

end Diagram

/-- The image of a theory: the images of its axioms. -/
inductive Theory.map (I : Theory S) : ∀ ⦃n m : ℕ⦄, Diagram S' n m → Diagram S' n m → Prop
  | intro {n m : ℕ} {c d : Diagram S n m} : I c d → Theory.map I (c.map ι) (d.map ι)

namespace Diagram

variable {I : Theory S} {n m : ℕ}

theorem Axiom.map {c d : Diagram S n m} (h : Axiom c d) : Axiom (c.map ι) (d.map ι) :=
  h.imp (Inequation.map ι) (Or.imp (Equation.map ι) (Equation.map ι))

theorem Closure.map {J : Theory S'} (hIJ : ∀ ⦃n m : ℕ⦄ ⦃c d : Diagram S n m⦄,
    I c d → J (c.map ι) (d.map ι)) {c d : Diagram S n m} (h : Closure I c d) :
    Closure J (c.map ι) (d.map ι) := by
  cases h with
  | base h => exact .base (hIJ h)
  | dagger h => simpa using Closure.dagger (hIJ h)
  | cut h => simpa using Closure.cut (hIJ h)
  | ladj h => simpa using Closure.ladj (hIJ h)

/-- Lemma 7.12, the map on derivations: what a theory derives, its image
derives on the larger signature. -/
theorem Le.map {c d : Diagram S n m} (h : c ≲[I] d) : c.map ι ≲[I.map ι] d.map ι := by
  induction h with
  | refl c => exact .refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq r _ _ ihc ihd => exact .seq r ihc ihd
  | prod r hn hm _ _ ihc ihd => exact .prod r hn hm ihc ihd
  | ax h => exact .ax (h.map ι fun _ _ _ _ => Axiom.map ι)
  | hyp h => exact .hyp (h.map ι fun _ _ _ _ => .intro)

theorem Equiv.map {c d : Diagram S n m} (h : c ≈[I] d) : c.map ι ≈[I.map ι] d.map ι :=
  ⟨h.1.map ι, h.2.map ι⟩

end Diagram

/-- The reduct of a model of the larger signature: a symbol denotes what its
image does. -/
def Model.reduct {X : Type*} (M : Model S' X) : Model S X where
  rel R x y := M.rel (ι.rel R) (x ∘ Fin.cast (ι.dom R)) (y ∘ Fin.cast (ι.cod R))

namespace Diagram

variable {X : Type*} (M : Model S' X) {n m : ℕ}

/-- A diagram denotes in the reduct what its image denotes in the model. -/
theorem sem_map (c : Diagram S n m) (x : Fin n → X) (y : Fin m → X) :
    sem M (c.map ι) x y ↔ sem (M.reduct ι) c x y := by
  induction c with
  | gen r g => cases g <;> first | rfl | simp [map, Model.reduct, Generator.sem]
  | seq r c d ihc ihd => cases r <;> simp only [map_seq, sem, ihc, ihd]
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    cases r <;> simp only [map_prod, sem, ihc, ihd]

end Diagram

/-- A model satisfies the image of a theory when its reduct satisfies the
theory. -/
theorem Model.satisfies_map {X : Type*} (M : Model S' X) (I : Theory S) :
    M.Satisfies (I.map ι) ↔ (M.reduct ι).Satisfies I := by
  constructor
  · intro h n m c d hcd x y
    rw [← Diagram.sem_map, ← Diagram.sem_map]
    exact h (.intro hcd) x y
  · rintro h n m _ _ ⟨hcd⟩ x y
    rw [Diagram.sem_map, Diagram.sem_map]
    exact h hcd x y

end DisCoLean.Peirce.Beta
