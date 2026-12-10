import DisCoLean.Peirce

/-!
# What is proved of `discopy.peirce`

The alpha graphs of `discopy.peirce.alpha` and propositional formulae, and
the beta diagrams of `discopy.peirce.beta` with one sort and first-order
formulae, after Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055): the translations both ways between graphs, diagrams,
formulae and Mathlib's `FirstOrder.Language.BoundedFormula`, each round trip,
and the soundness of the calculus of neo-Peircean relations (Proposition 6.7),
with what it derives in every theory: the linear adjoint of every diagram,
maps and Proposition 6.4, and the ways to state an inclusion of Lemma 6.6.
Its completeness, Theorem 3.2 of the paper, is not proved here, and neither
are the Boolean algebra of a homset and the enrichments of Proposition 6.5.

The calculus is not Fig. 9 of the paper word for word. Its laws of the wirings
`select`, its `slide` and its `snake` are sound, and the paper derives them
from Fig. 9: here they are axioms.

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

/-! ## Beta: what the calculus derives, in every theory -/

variable {I : Theory S}

/-- The linear adjoint is the mirror image of the photographic negative, and a
cut reverses a derivation where a mirror image keeps it. -/
theorem ladj_def {n m : ℕ} {c d : Diagram S n m} (h : Diagram.Le I c d) :
    c.ladj = c.dagger.cut ∧ Diagram.Le I d.cut c.cut ∧ Diagram.Le I c.dagger d.dagger
    ∧ Diagram.Le I d.ladj c.ladj := ⟨rfl, h.cut, h.dagger, h.ladj⟩

/-- Every diagram has its linear adjoint, on its right and on its left:
Lemmas E.15 and E.18 of the paper. -/
theorem linear_adjoint {n m : ℕ} (c : Diagram S n m) :
    Diagram.Le I (.id .white n) (.rs c c.ladj) ∧ Diagram.Le I (.comp c.ladj c) (.id .black m)
    ∧ Diagram.Le I (.id .white m) (.rs c.ladj c)
    ∧ Diagram.Le I (.comp c c.ladj) (.id .black n) :=
  ⟨Diagram.Le.unit c, Diagram.Le.counit c, Diagram.Le.unit_left c, Diagram.Le.counit_left c⟩

/-- The closed diagram of an inclusion is a relative sum of names, a name the
diagram with its inputs bent to outputs by a cap. -/
theorem closed_def {n m : ℕ} (c d : Diagram S n m) :
    Diagram.closed c d = .rs (Diagram.name d) (Diagram.name c).ladj
    ∧ Diagram.name c = .comp (.cap .white n) (.tensor (.id .white n) c) := ⟨rfl, rfl⟩

/-- Four ways to state an inclusion, Lemma 6.6 of the paper (1), (2), (3) and
(5): derived, by residuation on either side, and as a closed diagram that the
empty one is included in. A residuation with `c` in place of its linear
adjoint would break it. -/
theorem entailment {n m : ℕ} (c d : Diagram S n m) :
    (Diagram.Le I c d ↔ Diagram.Le I (.id .white n) (.rs d c.ladj))
    ∧ (Diagram.Le I c d ↔ Diagram.Le I (.id .white m) (.rs c.ladj d))
    ∧ (Diagram.Le I c d ↔ Diagram.Le I (.gen .white .empty) (Diagram.closed c d)) :=
  ⟨Diagram.Le.residuation, Diagram.Le.residuation_right, Diagram.Le.closed_iff⟩

/-- A map is total and single valued: its mirror image is its right adjoint. -/
theorem isMap_def {n m : ℕ} (f : Diagram S n m) :
    Diagram.IsMap I f ↔ Diagram.Le I (.id .white n) (.comp f f.dagger)
      ∧ Diagram.Le I (.comp f.dagger f) (.id .white m) :=
  ⟨fun h => ⟨h.total, h.single⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A map commutes with `copy` and `discard`, Definition 4.2 of the paper, and
goes through a cut, Proposition 6.4: `f ⨾ ¬c` is `¬(f ⨾ c)`. A diagram that is
not single valued would break the first, one that is not total the last. -/
theorem map_sound {n m l : ℕ} {f : Diagram S n m} (hf : Diagram.IsMap I f)
    (c : Diagram S m l) :
    Diagram.Equiv I (.comp f (.copy .white m)) (.comp (.copy .white n) (.tensor f f))
    ∧ Diagram.Equiv I (.comp f (.discard .white m)) (.discard .white n)
    ∧ Diagram.Equiv I (.comp f c.cut) (Diagram.comp f c).cut :=
  ⟨hf.seq_copy, hf.seq_discard, hf.seq_cut c⟩

/-- The mirror image is the bent diagram: a diagram with no wire is its own
mirror image, and a state against an effect is the cap of the mirror image of
the state beside the effect. A diagram with no wire is included in the empty
one. -/
theorem bent {o : ℕ} (b : Diagram S 0 0) (p : Diagram S 0 o) (q : Diagram S o 0) :
    Diagram.Equiv I b b.dagger
    ∧ Diagram.Equiv I (.comp p q) (.comp (.cap .white o) (.tensor p.dagger q))
    ∧ Diagram.Le I b (.gen .white .empty) :=
  ⟨Diagram.Equiv.dagger_closed b, Diagram.Equiv.state_seq p q, Diagram.Le.scalar b⟩

end DisCoLean.Statements.Peirce
