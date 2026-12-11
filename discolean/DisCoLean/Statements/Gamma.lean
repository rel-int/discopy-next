import DisCoLean.Peirce

/-!
# What is proved of Peirce's gamma graphs

The diagrams of `discopy.peirce.gamma`, those of beta with a bubble of
necessity and one of possibility for each accessibility relation, its agents
input wires of the bubble, read at each world of a Kripke model with a
constant domain. The standard translation
sends them to diagrams of beta on one more wire, the world, and they derive
what NPR derives of their translations: this calculus is sound and complete
for the Kripke models, with no condition on their frames, the modal logic K,
`soundness` and `completeness`. The readings are restated by `rfl`, and
`Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Gamma

open _root_.DisCoLean.Peirce _root_.DisCoLean.Peirce.Gamma
open _root_.DisCoLean.Peirce.Beta (Colour)

variable {S : Signature}

/-! ## Definitions -/

/-- A generator reads at a world as in the model of beta there, and a black
one as its complement. -/
theorem eval_gen_def (K : Kripke S) {n m} (c : Colour) (g : Gen S n m) (w : K.W)
    (xs ys : List K.D) :
    K.eval (.gen c g) w xs ys
      = c.paint ((⟨K.D, K.I w⟩ : Beta.Model S.toSignature).eval g.toBeta xs ys) := rfl

/-- The white composition is the relational one at the world, the black one
its De Morgan dual. -/
theorem eval_comp_def (K : Kripke S) {n m k} (d : Diagram S n m) (e : Diagram S m k)
    (w : K.W) (xs zs : List K.D) :
    K.eval (.comp .white d e) w xs zs
        = (∃ ys, ys.length = m ∧ K.eval d w xs ys ∧ K.eval e w ys zs)
    ∧ K.eval (.comp .black d e) w xs zs
        = ∀ ys, ys.length = m → K.eval d w xs ys ∨ K.eval e w ys zs := ⟨rfl, rfl⟩

/-- A bubble goes from the agents of its relation and the inputs of the
diagram inside it. One of necessity reads as that diagram at every world its
relation reaches from the world and the agents, one of possibility at some. -/
theorem eval_bubble_def (K : Kripke S) {n m} (r : S.Rel) (d : Diagram S n m) (w : K.W)
    (xs ys : List K.D) :
    K.eval (.necessity r d : Diagram S (S.agents r + n) m) w xs ys
        = (∀ v, K.R r w (xs.take (S.agents r)) v → K.eval d v (xs.drop (S.agents r)) ys)
    ∧ K.eval (.possibility r d : Diagram S (S.agents r + n) m) w xs ys
        = (∃ v, K.R r w (xs.take (S.agents r)) v ∧ K.eval d v (xs.drop (S.agents r)) ys) :=
  ⟨rfl, rfl⟩

/-- Semantic inclusion: at every world of every Kripke model, the worlds and
the individuals possibly empty. -/
theorem entails_def {n m} (d e : Diagram S n m) :
    (d ⊨ e) = ∀ (K : Kripke S) (w : K.W) (xs ys : List K.D), xs.length = n →
      ys.length = m → K.eval d w xs ys → K.eval e w xs ys := rfl

/-- The signature of the translation: a box takes the world as one more
input, an accessibility relation goes from its agents and a world to a world
and the worlds are a predicate. -/
theorem world_def (R : S.Box) (r : S.Rel) :
    S.world.Box = WorldBox S
    ∧ (S.world.dom (.box R) = S.dom R + 1 ∧ S.world.cod (.box R) = S.cod R)
    ∧ (S.world.dom (.rel r) = S.agents r + 1 ∧ S.world.cod (.rel r) = 1)
    ∧ (S.world.dom .world = 1 ∧ S.world.cod .world = 0) :=
  ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The translation of a composition copies the world to both sides, its
middle wires individuals, that of a bubble of possibility replaces the world
by a world its relation reaches from the agents and the world, and that of a
bubble of necessity is the cut of the possibility of the cut. -/
theorem translate_def {n m k} (r : S.Rel) (d : Diagram S n m) (e : Diagram S m k) :
    (Diagram.comp .white d e).translate
        = Beta.Diagram.thread (d.translate ⨾ Beta.Diagram.guard (inds m)) e.translate
    ∧ (Diagram.possibility r d).translate
        = Beta.Diagram.hop (S.agents r) (access r ⨾ Beta.Diagram.guard isWorld) d.translate
    ∧ (Diagram.necessity r d).translate
        = (Beta.Diagram.hop (S.agents r) (access r ⨾ Beta.Diagram.guard isWorld)
          d.translate.neg).neg
    ∧ ∀ (s : Beta.Diagram S.world (S.agents r + 1) 1) (t : Beta.Diagram S.world (n + 1) m),
      Beta.Diagram.hop (S.agents r) s t
        = (Beta.Diagram.tensor .white (n' := 1) (Beta.Diagram.swaps .white (S.agents r) n)
            (Beta.Diagram.wire .white)).cast rfl (Nat.add_assoc n (S.agents r) 1)
          ⨾ ((Beta.Diagram.ids .white n ⊗ s) ⨾ t) := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A diagram of gamma derives another when NPR derives the translation of
the second from that of the first, on individuals and a world. -/
theorem derives_def {n m} (d e : Diagram S n m) :
    Derives d e = (Beta.Diagram.guard (inds n ⊗ isWorld) ⨾ d.translate
      ⨾ Beta.Diagram.guard (inds m) ≲ e.translate) := rfl

/-! ## Theorems -/

/-- A cut reads as the complement. -/
theorem eval_neg (K : Kripke S) {n m} (d : Diagram S n m) (w : K.W) (xs ys : List K.D) :
    K.eval d.neg w xs ys ↔ ¬ K.eval d w xs ys := Kripke.eval_neg d w xs ys

/-- Possibility is the cut of the necessity of the cut,
`gamma.Model.possibility_duality`, an identity of diagrams. -/
theorem possibility_duality {n m} (r : S.Rel) (d : Diagram S n m) :
    (Diagram.necessity r d.neg).neg = .possibility r d := Diagram.neg_necessity_neg r d

/-- The translation of a cut is the cut of the translation. -/
theorem translate_neg {n m} (d : Diagram S n m) : d.neg.translate = d.translate.neg :=
  Diagram.translate_neg d

/-- The agreement: the translation of a diagram reads in a model of beta, on
individuals and a world, as the diagram does at that world in the Kripke model
it represents. -/
theorem statement_agreement {K : Kripke S} {M : Beta.Model S.world} (rep : Represents K M)
    {n m} (d : Diagram S n m) (w : K.W) (xs ys : List K.D) (hx : xs.length = n)
    (hy : ys.length = m) :
    M.eval d.translate (xs.map rep.iD ++ [rep.iW w]) (ys.map rep.iD) ↔ K.eval d w xs ys :=
  rep.eval_translate d w xs ys hx hy

/-- The Kripke models are the models of beta of the signature of the
translation: each Kripke model is represented by a model of beta, and each
model of beta represents a Kripke model. -/
theorem statement_models (K : Kripke S) (M : Beta.Model S.world) :
    Nonempty (Represents K K.model) ∧ Nonempty (Represents (Kripke.ofModel M) M) :=
  ⟨⟨K.represents⟩, ⟨Kripke.represents_ofModel M⟩⟩

/-- A semantic inclusion of diagrams of gamma, in every Kripke model, is one
of their translations, in every model of beta. -/
theorem statement_entails_iff {n m} (d e : Diagram S n m) :
    d ⊨ e ↔ restrict d.translate ≦ e.translate := entails_iff d e

/-- **Soundness**: what gamma derives holds at every world of every Kripke
model. -/
theorem soundness {n m} {d e : Diagram S n m} (h : Derives d e) : d ⊨ e :=
  _root_.DisCoLean.Peirce.Gamma.soundness h

/-- **Completeness** of the modal logic K with a constant domain, for any
number of accessibility relations of any number of agents: every semantic
inclusion of diagrams of gamma is derivable. -/
theorem completeness {n m} (d e : Diagram S n m) (h : d ⊨ e) : Derives d e :=
  complete d e h

/-- The law K, distribution: if `a` implies `b` necessarily and `a` holds
necessarily, so does `b`. -/
theorem statement_distribution {n m} (r : S.Rel) (a b : Diagram S n m) :
    Derives ((Diagram.necessity r (a.conj b.neg).neg).conj (.necessity r a))
      (.necessity r b) := distribution r a b

/-- The bubbles are monotone. -/
theorem statement_mono {n m} (r : S.Rel) {d e : Diagram S n m} (h : Derives d e) :
    Derives (.necessity r d) (.necessity r e)
      ∧ Derives (.possibility r d) (.possibility r e) :=
  ⟨necessity_mono r h, possibility_mono r h⟩

/-- The Barcan formula and its converse: a bubble of necessity goes through a
universal quantifier, the black composition with the black discard, both
ways. -/
theorem statement_barcan {n} (r : S.Rel) (d : Diagram S n 1) :
    Derives (Diagram.comp .black (.necessity r d) (.gen .black .discard))
        (.necessity r (.comp .black d (.gen .black .discard)))
      ∧ Derives (Diagram.necessity r (.comp .black d (.gen .black .discard)))
        (.comp .black (.necessity r d) (.gen .black .discard)) := barcan_derives r d

end DisCoLean.Statements.Gamma
