import DisCoLean.Peirce

/-!
# What is proved of `discopy.peirce`

The alpha graphs of `discopy.peirce.alpha` and propositional formulae, and
the beta diagrams of `discopy.peirce.beta` with one sort and first-order
formulae, after Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055): the translations both ways between graphs, diagrams,
formulae and Mathlib's `FirstOrder.Language.BoundedFormula`, each round trip,
the soundness of the calculus of neo-Peircean relations (Proposition 6.7),
and its first-order theories: the deduction theorem and the syntactically
complete extension of a non-contradictory theory (Theorem 7.7, Proposition
G.4). Its completeness, Theorem 3.2 of the paper, is not proved here.

The model mirrors the Python and no theorem here is about the Python itself.
The definitions are restated by `rfl` and `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Peirce

open _root_.DisCoLean.Peirce _root_.DisCoLean.Peirce.Beta FirstOrder FirstOrder.Language

/-! ## Alpha -/

section Alpha
open _root_.DisCoLean.Peirce.Alpha

variable {P : Type}

/-- A formula compiles as `alpha.Formula.to_diagram`: a conjunction is
juxtaposition, a negation a cut, a disjunction `~(~p & ~q)` and an implication
the scroll `~(p & ~q)`, with no double cut their connectives make. -/
theorem toGraph_def (p : P) (φ ψ : Alpha.Formula P) :
    toGraph (.prop p) = .cons (.box p) .nil
    ∧ toGraph (.top : Alpha.Formula P) = .nil
    ∧ toGraph (.not φ) = .cons (.cut (toGraph φ)) .nil
    ∧ toGraph (.and φ ψ) = (toGraph φ).append (toGraph ψ)
    ∧ toGraph (.or φ ψ)
      = .cons (.cut ((complement (toGraph φ)).append (complement (toGraph ψ)))) .nil
    ∧ toGraph (.implies φ ψ)
      = .cons (.cut ((toGraph φ).append (complement (toGraph ψ)))) .nil :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reading a white graph and compiling its formula gives the same graph:
`Formula.from_diagram(d).to_diagram() == d`. A reading that dropped a cut or
reordered the boxes would break it. -/
theorem graph_round_trip (g : Graph P) : toGraph g.read = g := toGraph_read g

/-- The graph of a formula is true when the formula is. -/
theorem graph_sound (v : P → Prop) (φ : Alpha.Formula P) :
    (toGraph φ).eval v ↔ φ.eval v := eval_toGraph v φ

/-- The formula of a graph in a region is true when the graph is, a black
region being the negation of the white one. -/
theorem formula_sound (v : P → Prop) (r : Alpha.Region) (g : Graph P) :
    (fromGraph r g).eval v ↔ Alpha.eval v r g := eval_fromGraph v r g

end Alpha

/-! ## Beta: diagrams and formulae -/

variable {S : Signature} {X : Type*} (M : Model S X)

/-- A cut swaps the two colours of a diagram, and twice is the identity. -/
theorem cut_def {n k m n' m' : ℕ} (r : Region) (g : Generator S) (c : Diagram S n k)
    (d : Diagram S k m) (e : Diagram S n' m') :
    Diagram.cut (.gen r g) = .gen r.negative g
    ∧ (Diagram.seq r c d).cut = .seq r.negative c.cut d.cut
    ∧ (Diagram.prod r c e rfl rfl).cut = .prod r.negative c.cut e.cut rfl rfl
    ∧ c.cut.cut = c
    ∧ Region.negative .white = .black ∧ Region.negative .black = .white :=
  ⟨rfl, rfl, rfl, Diagram.cut_cut c, rfl, rfl⟩

/-- A cut denotes the complement, a black region the complement of the white
one. -/
theorem sem_cut_def {n m : ℕ} (c : Diagram S n m) (x : Fin n → X) (y : Fin m → X) :
    (Diagram.sem M c.cut x y ↔ ¬ Diagram.sem M c x y)
    ∧ (Diagram.eval M .black c x y = ¬ Diagram.sem M c x y) := ⟨Diagram.sem_cut M c x y, rfl⟩

/-- A composition is the existential of the wires in the middle, a tensor the
conjunction of both sides. -/
theorem sem_comp_def {n k m n' m' : ℕ} (c : Diagram S n k) (d : Diagram S k m)
    (e : Diagram S n' m') (x y) (x' : Fin (n + n') → X) (y' : Fin (k + m') → X) :
    (Diagram.sem M (.comp c d) x y = ∃ z, Diagram.sem M c x z ∧ Diagram.sem M d z y)
    ∧ Diagram.sem M (.tensor c e) x' y'
      = (Diagram.sem M c (x' ∘ Fin.castAdd _) (y' ∘ Fin.castAdd _)
        ∧ Diagram.sem M e (x' ∘ Fin.natAdd _) (y' ∘ Fin.natAdd _)) := ⟨rfl, rfl⟩

/-- A formula compiles as `beta.Formula.relation`: an existential is a line
of identity out of nothing, a universal `~Exists(~…)`, a conjunction copies
the context into both sides. -/
theorem toDiagram_def {n : ℕ} (φ ψ : Beta.Formula S n) (θ : Beta.Formula S (n + 1)) :
    Diagram.toDiagram (.ex θ)
      = .comp (.tensor (.id .white n) (.gen .white .start)) (Diagram.toDiagram θ)
    ∧ Diagram.toDiagram (.all θ) = .cut (.comp (.tensor (.id .white n) (.gen .white .start))
        (Diagram.toDiagram θ).cut)
    ∧ Diagram.toDiagram (.and φ ψ)
      = .comp (Diagram.copy .white n) (.tensor (Diagram.toDiagram φ) (Diagram.toDiagram ψ))
    ∧ Diagram.toDiagram (.not φ) = .cut (Diagram.toDiagram φ) := ⟨rfl, rfl, rfl, rfl⟩

/-- The formula of a diagram is true of the values of its wires exactly when
the diagram relates them. A box read with its inputs and outputs swapped would
break it. -/
theorem toFormula_sound {n m : ℕ} (d : Diagram S n m) (x : Fin n → X) (y : Fin m → X) :
    (Diagram.toFormula d).realize M (Fin.append x y) ↔ Diagram.sem M d x y :=
  Diagram.realize_toFormula M d x y

/-- The diagram of a formula holds of the values of its wires exactly when
the formula is true of them. A universal compiled without its two cuts would
break it. -/
theorem toDiagram_sound {n : ℕ} (φ : Beta.Formula S n) (x : Fin n → X) (y : Fin 0 → X) :
    Diagram.sem M (Diagram.toDiagram φ) x y ↔ φ.realize M x :=
  Diagram.sem_toDiagram M φ x y

/-- The diagram of a formula with its last wires bent to outputs relates
their values exactly when the formula is true of them. -/
theorem ofFormula_sound {n m : ℕ} (φ : Beta.Formula S (n + m)) (x : Fin n → X)
    (y : Fin m → X) : Diagram.sem M (Diagram.ofFormula φ) x y ↔ φ.realize M (Fin.append x y) :=
  Diagram.sem_ofFormula M φ x y

/-- The round trip from a diagram: the diagram of its formula is the same
relation in every model. -/
theorem diagram_round_trip {n m : ℕ} (d : Diagram S n m) (x : Fin n → X) (y : Fin m → X) :
    Diagram.sem M (Diagram.ofFormula (Diagram.toFormula d)) x y ↔ Diagram.sem M d x y :=
  Diagram.sem_ofFormula_toFormula M d x y

/-- The round trip from a formula: the formula of its diagram is equivalent
to it in every model. -/
theorem formula_round_trip {n : ℕ} (φ : Beta.Formula S n) (x : Fin n → X) :
    (Diagram.toFormula (Diagram.toDiagram φ)).realize M (Fin.append x (fun i => i.elim0))
      ↔ φ.realize M x :=
  Diagram.realize_toFormula_toDiagram M φ x

/-! ## Beta: Mathlib's first-order logic -/

/-- A box `R` is a relation symbol of Mathlib of arity `dom R + cod R`, and
there is no function symbol. -/
theorem language_def :
    ((language S).Relations = fun k => {R : S.Rel // S.dom R + S.cod R = k})
    ∧ (language S).Functions = fun _ => Empty := ⟨rfl, rfl⟩

/-- Mathlib to DisCoPy to Mathlib is the identity. A reading that sent `⊥`
to `¬⊤` would break it. -/
theorem mathlib_round_trip {n : ℕ} (ψ : (language S).BoundedFormula Empty n) :
    (Beta.Formula.ofBounded ψ).toBounded = ψ := Beta.Formula.toBounded_ofBounded ψ

/-- The models of a signature are the structures of its language. -/
theorem model_structure : @Model.ofStructure S X M.structure = M :=
  Model.ofStructure_structure M

/-- A formula is true in a model exactly when its formula of Mathlib is true
in the structure of the model. -/
theorem toBounded_sound {n : ℕ} (φ : Beta.Formula S n) (x : Fin n → X) :
    @BoundedFormula.Realize _ _ M.structure _ _ φ.toBounded Empty.elim x ↔ φ.realize M x :=
  Beta.Formula.realize_toBounded M φ x

/-- A formula of Mathlib is true in a structure exactly when the formula it
is read as is true in the model of the structure. -/
theorem ofBounded_sound [(language S).Structure X] {n : ℕ}
    (ψ : (language S).BoundedFormula Empty n) (x : Fin n → X) :
    (Beta.Formula.ofBounded ψ).realize (Model.ofStructure X) x ↔ ψ.Realize Empty.elim x :=
  Beta.Formula.realize_ofBounded ψ x

/-- DisCoPy to Mathlib to DisCoPy keeps the truth of a formula. -/
theorem discopy_round_trip {n : ℕ} (φ : Beta.Formula S n) (x : Fin n → X) :
    (Beta.Formula.ofBounded φ.toBounded).realize M x ↔ φ.realize M x :=
  Beta.Formula.realize_ofBounded_toBounded M φ x

/-! ## Beta: the calculus of neo-Peircean relations -/

/-- The relative sum and the black tensor are the white ones through a cut,
the black identity the cut of the white one. -/
theorem black_def {n k m : ℕ} (c : Diagram S n k) (d : Diagram S k m) :
    Diagram.rs c d = .cut (.comp (.cut c) (.cut d))
    ∧ Diagram.par c d = .cut (.tensor (.cut c) (.cut d))
    ∧ (Diagram.id .black n : Diagram S n n) = .cut (.id .white n) :=
  ⟨by simp [Region.negative], by simp [Region.negative], (Diagram.cut_id .white n).symm⟩

/-- Syntactic inclusion is sound, Proposition 6.7 of the paper: an inclusion
derived from the axioms of Fig. 9 holds in every model. An axiom stated the
wrong way round, e.g. `copy_naturality` as an equation, would break it. -/
theorem npr_sound {n m : ℕ} {c d : Diagram S n m} (h : Diagram.Le Theory.empty c d)
    (x : Fin n → X) (y : Fin m → X) : Diagram.sem M c x y → Diagram.sem M d x y :=
  Diagram.Le.sound_empty M h x y

/-- Syntactic inclusion in a theory is sound, Proposition 7.2 of the paper:
an inclusion derived from the axioms of a theory holds in every model of
them. -/
theorem theory_sound {I : Theory S} (hM : ∀ ⦃n m : ℕ⦄ ⦃c d : Diagram S n m⦄, I c d →
      ∀ x y, Diagram.sem M c x y → Diagram.sem M d x y)
    {n m : ℕ} {c d : Diagram S n m} (h : Diagram.Le I c d) (x : Fin n → X) (y : Fin m → X) :
    Diagram.sem M c x y → Diagram.sem M d x y :=
  Diagram.Le.sound M hM h x y

/-! ## Beta: first-order theories -/

section Theories

variable {I J : Theory S} {S' : Signature}

/-- A theory with one more axiom `a ≲ b` has the axioms of the theory and that
one, and no other. -/
theorem adjoin_def (I : Theory S) {n₀ m₀ n m : ℕ} (a b : Diagram S n₀ m₀)
    (c d : Diagram S n m) :
    I.adjoin a b c d
      ↔ I c d ∨ ∃ (hn : n₀ = n) (hm : m₀ = m), a.cast hn hm = c ∧ b.cast hn hm = d := by
  constructor
  · rintro (h | _)
    exacts [.inl h, .inr ⟨rfl, rfl, rfl, rfl⟩]
  · rintro (h | ⟨rfl, rfl, rfl, rfl⟩)
    exacts [.old h, .new]

/-- A theory is contradictory when it derives false from true, trivial when it
derives that nothing exists, and syntactically complete when it derives each
closed diagram or its negation. -/
theorem theory_def (I : Theory S) :
    (I.Contradictory ↔ Diagram.Le I (Diagram.empty .white) (Diagram.empty .black))
    ∧ (I.Trivial ↔ Diagram.Le I (Diagram.st .white) (Diagram.st .black))
    ∧ (I.SyntacticallyComplete ↔ ∀ c : Diagram S 0 0,
        Diagram.Le I (Diagram.empty .white) c ∨ Diagram.Le I (Diagram.empty .white) c.cut) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- A contradictory theory has no model, not even an empty one, and the models
of a trivial theory are empty. -/
theorem contradictory_trivial_sound :
    (I.Contradictory → ¬ M.Satisfies I) ∧ (I.Trivial → M.Satisfies I → IsEmpty X) :=
  ⟨fun h => h.not_satisfies M, fun h => h.isEmpty M⟩

/-- A contradictory theory is trivial, Lemma 7.5 of the paper. -/
theorem contradictory_trivial (h : I.Contradictory) : I.Trivial := h.trivial

/-- A diagram beside a closed one is their conjunction. -/
theorem beside_sound {n m : ℕ} (a : Diagram S n m) (c : Diagram S 0 0) (x : Fin n → X)
    (y : Fin m → X) :
    a.beside c = .prod .white a c rfl rfl
    ∧ (Diagram.sem M (a.beside c) x y
      ↔ Diagram.sem M a x y ∧ Diagram.sem M c Fin.elim0 Fin.elim0) := by
  refine ⟨rfl, and_congr Iff.rfl ?_⟩
  rw [Diagram.fun_zero (x ∘ Fin.natAdd n) Fin.elim0, Diagram.fun_zero (y ∘ Fin.natAdd m) Fin.elim0]

/-- The deduction theorem, Theorem 7.7 of the paper: a theory with one more
closed axiom `c` derives `a ≲ b` exactly when the theory derives it beside `c`.
A calculus that could not copy or discard a closed diagram would break it. -/
theorem deduction {n m : ℕ} {c : Diagram S 0 0} {a b : Diagram S n m} :
    Diagram.Le (I.adjoin (Diagram.empty .white) c) a b ↔ Diagram.Le I (a.beside c) b :=
  ⟨Diagram.Le.deduction, Diagram.Le.of_beside⟩

/-- The deduction theorem as the paper states it, with the relative sum and the
linear adjoint: `c` on `n` wires is included in the residual of `b` by `a`. -/
theorem deduction_ladj {n m : ℕ} {c : Diagram S 0 0} {a b : Diagram S n m}
    (h : Diagram.Le (I.adjoin (Diagram.empty .white) c) a b) :
    Diagram.Le I ((Diagram.id .white n).beside c) (.rs b a.ladj) := h.deduction_ladj

/-- Corollary 7.8 of the paper: a theory derives a closed diagram exactly when
the negation of the diagram makes it contradictory. -/
theorem le_iff_contradictory {c : Diagram S 0 0} :
    Diagram.Le I (Diagram.empty .white) c
      ↔ (I.adjoin (Diagram.empty .white) c.cut).Contradictory :=
  Theory.le_iff_contradictory

/-- A larger theory derives more, and a derivation from the union of a chain of
theories uses one of them: the union of a chain of non-contradictory theories
is non-contradictory, Proposition G.3 of the paper. -/
theorem chain {C : Set (Theory S)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) {n m : ℕ}
    {c d : Diagram S n m} :
    (I ≤ J → Diagram.Le I c d → Diagram.Le J c d)
    ∧ (Diagram.Le (Theory.sUnion C) c d ↔ ∃ I ∈ C, Diagram.Le I c d) :=
  ⟨fun h => Diagram.Le.of_le h, Diagram.Le.of_sUnion hC hne,
    fun ⟨_, hI, h⟩ => h.of_le (Theory.le_sUnion hI)⟩

/-- Proposition G.4 of the paper: a non-contradictory theory has an extension
on the same signature that is non-contradictory and syntactically complete, by
Zorn's lemma. -/
theorem exists_syntacticallyComplete (h : ¬ I.Contradictory) :
    ∃ J : Theory S, I ≤ J ∧ ¬ J.Contradictory ∧ J.SyntacticallyComplete :=
  Theory.exists_syntacticallyComplete h

/-- Lemma 7.12 of the paper, along a morphism of signatures: what a theory
derives, its image derives on the larger signature, and a diagram denotes in
the reduct of a model what its image denotes in the model, so that the reduct
of a model of the image is a model of the theory. -/
theorem signature_map (ι : S.Hom S') (N : Model S' X) {n m : ℕ} {c d : Diagram S n m}
    (x : Fin n → X) (y : Fin m → X) :
    (Diagram.Le I c d → Diagram.Le (I.map ι) (c.map ι) (d.map ι))
    ∧ (Diagram.sem N (c.map ι) x y ↔ Diagram.sem (N.reduct ι) c x y)
    ∧ (N.Satisfies (I.map ι) ↔ (N.reduct ι).Satisfies I) :=
  ⟨Diagram.Le.map ι, Diagram.sem_map ι N c x y, N.satisfies_map ι I⟩

end Theories

end DisCoLean.Statements.Peirce
