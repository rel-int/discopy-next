import DisCoLean.Peirce

/-!
# What is proved of Peirce's beta graphs

The diagrams of NPR, the calculus of neo-Peircean relations of Bonchi, Di
Giorgio, Haydon and Sobociński (arXiv:2401.07055), read as relations in
every model, the empty one included, and the derivations of the laws of
`discopy.peirce.beta.NPR` hold in each: `soundness`. The readings are
restated by `rfl`, and `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Peirce

open _root_.DisCoLean.Peirce.Beta _root_.DisCoLean.Peirce.Beta.Diagram

variable {S : Signature} (M : Model S)

/-! ## Definitions -/

/-- The white structure reads as the relations of its names, the black as
their complements. -/
theorem eval_def (c : Colour) (R : S.Box) (xs ys : List M.X) :
    M.eval (wire c) xs ys = c.paint (∃ x, xs = [x] ∧ ys = [x])
    ∧ M.eval (copy c) xs ys = c.paint (∃ x, xs = [x] ∧ ys = [x, x])
    ∧ M.eval (discard c) xs ys = c.paint (∃ x, xs = [x] ∧ ys = [])
    ∧ M.eval (box c R) xs ys = c.paint (M.R R xs ys) := ⟨rfl, rfl, rfl, rfl⟩

/-- The white composition is the relational one, the black one its De
Morgan dual, the relative sum. -/
theorem eval_comp_def {n m k} (d : Diagram S n m) (e : Diagram S m k)
    (xs zs : List M.X) :
    M.eval (d ⨾ e) xs zs = (∃ ys, ys.length = m ∧ M.eval d xs ys ∧ M.eval e ys zs)
    ∧ M.eval (comp .black d e) xs zs
      = ∀ ys, ys.length = m → M.eval d xs ys ∨ M.eval e ys zs := ⟨rfl, rfl⟩

/-- Semantic inclusion: in every model, the empty one included. -/
theorem entails_def {n m} (d e : Diagram S n m) :
    (d ≦ e) = ∀ (M : Model S) (xs ys : List M.X), xs.length = n → ys.length = m →
      M.eval d xs ys → M.eval e xs ys := rfl

/-! ## Theorems -/

/-- A cut reads as the complement. -/
theorem eval_neg {n m} (d : Diagram S n m) (xs ys : List M.X) :
    M.eval d.neg xs ys ↔ ¬ M.eval d xs ys := Model.eval_neg d xs ys

/-- A relation slides through a cup as its mirror image: the converse of a
box is a generator, and this law, with `Equation.converse_cap`, is what ties
it to the box. -/
theorem converse_cup {n m} (d : Diagram S n m) :
    (d ⊗ ids .white m) ⨾ cups .white m ≲ (ids .white n ⊗ d.op) ⨾ cups .white n :=
  .equation (.converse_cup d)

/-- A relation slides through a cap as its mirror image, the mirror image
of `converse_cup`. -/
theorem converse_cap {n m} (d : Diagram S n m) :
    caps .white m ⨾ (d.op ⊗ ids .white m) ≲ caps .white n ⨾ (ids .white n ⊗ d) :=
  .equation (.converse_cap d)

/-- What NPR derives holds in every model. -/
theorem soundness {n m} {d e : Diagram S n m} (h : d ≲ e) : d ≦ e :=
  _root_.DisCoLean.Peirce.Beta.soundness h

/-- Residuation, Lemma 5.7 of arXiv:2505.05306: an inclusion is a unit, the
mirror image inside a cut being the linear adjoint. -/
theorem residuation {n m} {d e : Diagram S n m} :
    d ≲ e ↔ ids .white n ≲ comp .black e d.op.neg :=
  _root_.DisCoLean.Peirce.Beta.residuation

/-- The mirror image is monotone. -/
theorem derives_op {n m} {d e : Diagram S n m} (h : d ≲ e) : d.op ≲ e.op := h.op

/-- A map, a total and single-valued relation, goes through a cut,
Proposition 6.5 of arXiv:2505.05306. -/
theorem map_comp_neg {n m k} {f : Diagram S n m} (total : ids .white n ≲ f ⨾ f.op)
    (single_valued : f.op ⨾ f ≲ ids .white m) (d : Diagram S m k) :
    (f ⨾ d).neg ≲ f ⨾ d.neg ∧ f ⨾ d.neg ≲ (f ⨾ d).neg :=
  IsMap.comp_neg ⟨total, single_valued⟩ d

/-- Copying `n` wires is a map: total and single-valued, its mirror image
merging them. -/
theorem copies_map (n : ℕ) :
    (ids .white n : Diagram S n n) ≲ copies .white n ⨾ merges .white n
      ∧ (merges .white n ⨾ copies .white n : Diagram S (n + n) (n + n)) ≲ ids .white (n + n) :=
  ⟨(IsMap.copies n).total, (IsMap.copies n).single_valued⟩

/-- A map commutes with copying, Proposition 4.4 of arXiv:2505.05306, where
any relation only goes one way, `Inequation.copy_naturality`. -/
theorem map_comp_copies {n m} {f : Diagram S n m} (total : ids .white n ≲ f ⨾ f.op)
    (single_valued : f.op ⨾ f ≲ ids .white m) :
    copies .white n ⨾ (f ⊗ f) ≲ f ⨾ copies .white m :=
  (IsMap.comp_copies ⟨total, single_valued⟩).2

/-- Copying `n` wires then discarding the second copy is the identity, by
induction from the law on one wire. -/
theorem copies_discards (n : ℕ) :
    copies .white n ⨾ (ids .white n ⊗ discards .white n) ≲ (ids .white n : Diagram S n n)
      ∧ (ids .white n : Diagram S n n) ≲ copies .white n ⨾ (ids .white n ⊗ discards .white n) :=
  _root_.DisCoLean.Peirce.Beta.copies_discards n

/-! ## The headline

*Diagrams are a sound and complete axiomatisation of first-order logic*, the
headline of `discopy.peirce.beta`, as Bobcat parses it and
`discopy.montague.Lexicon` reads it, its individuals the calculi on diagrams
and its words defined below. `test/peirce/beta.py` checks that `Headline` is
what the pipeline prints, word for word. -/

/-- A calculus on diagrams: what it derives between diagrams of one type. -/
def Calculus (S : Signature) : Type :=
  ∀ n m : ℕ, Diagram S n m → Diagram S n m → Prop

/-- NPR's derivations, *diagrams*. -/
def Diagrams (c : Calculus S) : Prop := c = fun _ _ d e => d ≲ e

/-- Inclusion in every model, the empty one included: the consequence of
first-order logic on diagrams, *first-order*. -/
def «first-order» (c : Calculus S) : Prop := c = fun _ _ d e => d ≦ e

/-- A logic is a calculus: the word restricts nothing. -/
def logic (_ : Calculus S) : Prop := True

/-- *Of* marks the noun phrase it takes and adds nothing. -/
def «of» (Q : (Calculus S → Prop) → Prop) : (Calculus S → Prop) → Prop := Q

/-- A calculus derives only what holds in every model, *sound*. -/
def sound (c : Calculus S) : Prop :=
  ∀ n m (d e : Diagram S n m), c n m d e → d ≦ e

/-- A calculus derives all that holds in every model, *complete*. -/
def complete (c : Calculus S) : Prop :=
  ∀ n m (d e : Diagram S n m), d ≦ e → c n m d e

/-- An axiomatisation of the logic of a noun phrase derives what it does. -/
def axiomatisation (Q : (Calculus S → Prop) → Prop) (c : Calculus S) : Prop :=
  Q fun l => c = l

/-- Diagrams are a sound and complete axiomatisation of first-order logic. -/
def Headline (S : Signature) : Prop :=
  ∃ y : Calculus S, Diagrams y ∧ (∃ y_ : Calculus S, ((sound y_ ∧
    axiomatisation (of (fun Q : (Calculus S → Prop) => ∃ y : Calculus S,
    («first-order» y ∧ logic y) ∧ Q y)) y_) ∧ complete y_ ∧ axiomatisation (of
    (fun Q : (Calculus S → Prop) => ∃ y : Calculus S, («first-order» y ∧ logic
    y) ∧ Q y)) y_) ∧ y = y_)

/-- The headline says completeness and no more: soundness proves the rest. -/
theorem headline_iff_complete :
    Headline S ↔ ∀ {n m} (d e : Diagram S n m), d ≦ e → d ≲ e := by
  have ax : ∀ c : Calculus S, axiomatisation («of» fun Q => ∃ y : Calculus S,
      («first-order» y ∧ logic y) ∧ Q y) c ↔ c = fun _ _ d e => d ≦ e := by
    intro c
    simp only [axiomatisation, «of», «first-order», logic, and_true]
    exact ⟨fun ⟨_, h, h'⟩ => h' ▸ h, fun h => ⟨_, h, rfl⟩⟩
  simp only [Headline, ax, Diagrams]
  constructor
  · rintro ⟨y, rfl, y', ⟨⟨-, h⟩, -, -⟩, h'⟩ n m d e he
    have := congrFun (congrFun (congrFun (congrFun h' n) m) d) e
    rw [this, h]; exact he
  · intro h
    have eq : (fun _ _ d e => d ≲ e : Calculus S) = fun _ _ d e => d ≦ e := by
      funext n m d e; exact propext ⟨soundness, h d e⟩
    refine ⟨_, rfl, _, ⟨⟨fun _ _ _ _ => soundness, eq⟩,
      fun _ _ d e => h d e, eq⟩, rfl⟩

/-- Half of the headline: NPR's derivations are sound. -/
theorem diagrams_are_sound : sound (S := S) fun _ _ d e => d ≲ e :=
  fun _ _ _ _ => soundness

end DisCoLean.Statements.Peirce
