import DisCoLean.Cat

/-!
# What is proved of the terms of `discopy.cat`

The model of `discopy.cat.TermBase` is its kappa calculus, nameless since a
context has one variable: `Open S a b` is `x : a ⊢ e : b`, `Closed S a b` is
`⊢ e : a → b`. The definitions are restated by `rfl` and each theorem names
one broken implementation it rules out. `Audit.lean` covers this file. The
model is not linked to the Python by a test: it mirrors `discopy/cat.py`.
-/

namespace DisCoLean.Statements.Cat
open _root_.DisCoLean.Cat.Term

variable {S : Signature} {a b c : S.Ob}

/-! ## Definitions -/

/-- A term evaluates to a path: a variable is the identity, a call
composes its argument then its box, a `let` its expression then its body. -/
theorem toPath_def (f : S.Box) (e : Open S a (S.dom f)) (e' : Open S a b)
    (body : Open S b c) :
    (Open.var a).toPath = Path.nil a ∧ (Open.call f e).toPath = .cons f e.toPath
    ∧ (Open.letIn e' body).toPath = e'.toPath.comp body.toPath := ⟨rfl, rfl, rfl⟩

/-- Beta reduction substitutes the expression of each `let` for the
variable of its body. -/
theorem normal_form_def (f : S.Box) (e : Open S a (S.dom f)) (e' : Open S a b)
    (body : Open S b c) :
    (Open.var a).normal_form = .var a ∧ (Open.call f e).normal_form = .call f e.normal_form
    ∧ (Open.letIn e' body).normal_form = body.normal_form.subst e'.normal_form :=
  ⟨rfl, rfl, rfl⟩

/-- An arrow reads as the kappa of the variable under its boxes, and eta
expansion applies a term to its variable under a kappa. -/
theorem read_def (p : Path S a b) (t : Closed S a b) :
    p.read = .kappa p.spine ∧ t.expand = .kappa (t.apply (.var a)) := ⟨rfl, rfl⟩

/-! ## Theorems: the five laws of `cat.TermBase` -/

/-- `eta`: a term and its eta expansion have one arrow.
Rules out: an `expand` that applies the term to a variable of its codomain. -/
theorem eta (t : Closed S a b) : t.expand.toPath = t.toPath := t.toPath_expand

/-- `normal_form_soundness`: a term and its normal form have one arrow.
Rules out: a substitution that puts the expression after the body. -/
theorem normal_form_soundness (e : Open S a b) : e.normal_form.toPath = e.toPath :=
  e.toPath_normal_form

/-- `normal_form_idempotence`.
Rules out: a normal form that contracts only the outermost `let`. -/
theorem normal_form_idempotence (e : Open S a b) :
    e.normal_form.normal_form = e.normal_form := e.normal_form_normal_form

/-- `normal_form_completeness`: the normal form of the eta expansion of a
term is the reading of its arrow, so two terms are equal up to beta and eta
exactly when their arrows are.
Rules out: a normal form that keeps a `let`. The model is nameless, so the
shadowing that keeps one in the Python (`rel-int/discopy-next#704`) has no
counterpart here. -/
theorem normal_form_completeness (t : Closed S a b) (e e' : Open S a b) :
    t.expand.normal_form = t.toPath.read
    ∧ (e.normal_form = e'.normal_form ↔ e.toPath = e'.toPath) :=
  ⟨t.normal_form_expand, Open.normal_form_eq_iff e e'⟩

/-- `reading`: reading is a section of evaluation.
Rules out: a reading that drops the identity boxes of a path. -/
theorem reading (p : Path S a b) : p.read.toPath = p := p.toPath_read

/-- A term in normal form is a variable under a sequence of calls, i.e. a path.
Rules out: a normal form that leaves a `let` behind. -/
theorem normal_iff (e : Open S a b) : e.Normal ↔ ∃ p : Path S a b, e = p.spine :=
  e.normal_iff

/-- Evaluation under any functor, i.e. into any category with images of the
boxes of the right boundary, factors through the path of the term, and so
beta reduction is sound under every functor.
Rules out: an evaluation that composes a `let` body then its expression. -/
theorem eval_factors (C : _root_.DisCoLean.Cat.Category) (ob : S.Ob → C.Ob)
    (ar : S.Box → C.Hom) (hdom : ∀ f, C.dom (ar f) = ob (S.dom f))
    (hcod : ∀ f, C.cod (ar f) = ob (S.cod f)) (e : Open S a b) (t : Closed S a b) :
    e.eval C ob ar = e.toPath.eval C ob ar ∧ t.eval C ob ar = t.toPath.eval C ob ar
    ∧ e.normal_form.eval C ob ar = e.eval C ob ar :=
  ⟨e.eval_eq C ob ar hdom hcod, t.eval_eq C ob ar hdom hcod,
    e.eval_normal_form C ob ar hdom hcod⟩

end DisCoLean.Statements.Cat

/-!
# Arrows are the free category

`Cat.Arrow` is `discopy.cat.Arrow`, raw: a list of boxes, a domain and a
codomain. `Cat.Free` is the free category as theory: the terms of the rules of
`abc.Category` up to its axioms. Coherence relates the two.
-/

namespace DisCoLean.Statements.Cat.Coherence
open _root_.DisCoLean.Cat CategoryTheory Extrinsic

variable {S : _root_.DisCoLean.Cat.Signature}

/-- What `Arrow.__init__` checks: the identity is typed, and a box then an
arrow is typed when the box ends where the arrow starts.
Rules out: an arrow whose stored domain is not that of its first box. -/
theorem typing_def (X Z : S.Ob) :
    Arrow.Typing (⟨[], X, Z⟩ : Arrow S.Box) X Z ↔ X = Z := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .id X

/-- The typing of arrows is decided by one pass over their boxes.
Rules out: a checker that accepts a list of boxes that do not compose. -/
theorem typing_decidable [DecidableEq S.Ob] (f : Arrow S.Box) (A B : S.Ob) :
    f.Typing A B ↔ Arrow.checkFrom f.inside f.dom f.cod = true ∧ f.dom = A ∧ f.cod = B :=
  Checker.typing_iff (Ar := Arrow S.Box)

/-- The free category has the laws of `abc.Category` by construction, and a
functor of DisCoPy, an object for each object and an arrow for each box,
extends to it.
Rules out: a functor that composes the images of two boxes in the wrong order. -/
theorem lift {Ob' Ar' : Type} [ExtrinsicCategory Ob' Ar'] (F : Functor S Ar') :
    ∃ G : ExtrinsicFunctor (Free S) Ar', G.obj = F.ob ∧
      ∀ b, (G.map ⟨.box b, .box b⟩).val = (F.ar b).val :=
  ⟨F.toExtrinsicFunctor, rfl, fun b => congrArg Subtype.val (Functor.apply_box b (.box b))⟩

/-- **Coherence of `discopy.cat`**: evaluating a term as an arrow is an
equivalence of categories, from the free category to arrows compared on the
nose, i.e. full, faithful and essentially surjective.
Rules out: an arrow that is not the composite of its boxes, and two terms
with the same boxes that the axioms of a category do not relate. -/
theorem free (S : _root_.DisCoLean.Cat.Signature) : (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Cat.free S

end DisCoLean.Statements.Cat.Coherence
