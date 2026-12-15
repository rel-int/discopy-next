import DisCoLean.Doctrine.Diagrams

/-!
# Python's terms

`TermBase`: a term of the kappa calculus of the module, a variable for each
input wire and a `let` for each box, typed by a context of wires `Γ` and one
output wire `b`, `Γ ⊢ t : b`. `eval` reads a term as a diagram and
`to_term` a diagram with one output as a term; `normal_form` inlines every
`let` (beta) and `canonical_form` names its variables in order (alpha). Two
terms are the same up to alpha, beta and eta when their canonical normal forms
are equal, and this is how they meet the diagrams: a diagram with one output
is the same as a term, up to the relations.

The laws are Python's `@axiom`s of `TermBase`: `eta`,
`normal_form_soundness`, `normal_form_idempotence` and
`normal_form_completeness`.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **Python's terms of a module of DisCoPy**: their syntax and typing,
checked by a program, their reading as diagrams and back, their normal forms,
and Python's axioms of `TermBase`. -/
class Terms (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T] [Diagrams σ T] where
  /-- The raw terms, `TermBase`. -/
  Term (S : σ) : Type
  /-- The type of one wire, the output of a term. -/
  wire {S : σ} : Signature.Ob S → Doctrine.Ty S
  /-- The typing of a term, `Γ ⊢ t : b`. -/
  Typing {S : σ} : Term S → Doctrine.Ty S → Signature.Ob S → Prop
  /-- The context of a raw term. -/
  context {S : σ} : Term S → Doctrine.Ty S
  /-- The output of a raw term. -/
  output {S : σ} : Term S → Signature.Ob S
  /-- Whether a raw term is well-formed. -/
  check {S : σ} [Signature.Hashable S] : Term S → Bool
  /-- The checker is sound and complete. -/
  typing_iff {S : σ} [Signature.Hashable S] {t : Term S} {Γ : Doctrine.Ty S}
    {b : Signature.Ob S} : Typing t Γ b ↔ check t = true ∧ context t = Γ ∧ output t = b
  /-- `TermBase.eval`: a term as a diagram. -/
  eval {S : σ} [Signature.Hashable S] {t : Term S} {Γ : Doctrine.Ty S}
    {b : Signature.Ob S} : Typing t Γ b → Diagrams.Hom S Γ (wire b)
  /-- `Diagram.to_term`: a diagram with one output as a term. -/
  to_term {S : σ} [Signature.Hashable S] {Γ : Doctrine.Ty S} {b : Signature.Ob S} :
    Diagrams.Hom S Γ (wire b) → { t : Term S // Typing t Γ b }
  /-- `TermBase.normal_form`: every `let` inlined. -/
  normal_form {S : σ} : Term S → Term S
  /-- `TermBase.canonical_form`: the variables named in order. -/
  canonical_form {S : σ} : Term S → Term S
  /-- `TermBase.expand`: eta expansion. -/
  expand {S : σ} : Term S → Term S
  normal_form_typing {S : σ} {t : Term S} {Γ : Doctrine.Ty S} {b : Signature.Ob S} :
    Typing t Γ b → Typing (normal_form t) Γ b
  canonical_form_typing {S : σ} {t : Term S} {Γ : Doctrine.Ty S} {b : Signature.Ob S} :
    Typing t Γ b → Typing (canonical_form t) Γ b
  expand_typing {S : σ} {t : Term S} {Γ : Doctrine.Ty S} {b : Signature.Ob S} :
    Typing t Γ b → Typing (expand t) Γ b
  /-- The axiom `eta`: a term and its eta expansion evaluate alike. -/
  eta {S : σ} [Signature.Hashable S] {t : Term S} {Γ : Doctrine.Ty S}
    {b : Signature.Ob S} (h : Typing t Γ b) : eval (expand_typing h) ≈ eval h
  /-- The axiom `normal_form_soundness`: a term and its normal form evaluate
  to related diagrams. -/
  normal_form_soundness {S : σ} [Signature.Hashable S] {t : Term S} {Γ : Doctrine.Ty S}
    {b : Signature.Ob S} (h : Typing t Γ b) : eval (normal_form_typing h) ≈ eval h
  /-- Naming the variables in order keeps the diagram. -/
  canonical_form_soundness {S : σ} [Signature.Hashable S] {t : Term S}
    {Γ : Doctrine.Ty S} {b : Signature.Ob S} (h : Typing t Γ b) :
    eval (canonical_form_typing h) ≈ eval h
  /-- The axiom `normal_form_idempotence`. -/
  normal_form_idempotence {S : σ} (t : Term S) : normal_form (normal_form t) = normal_form t
  /-- A diagram with one output is the evaluation of its term. -/
  eval_to_term {S : σ} [Signature.Hashable S] {Γ : Doctrine.Ty S} {b : Signature.Ob S}
    (d : Diagrams.Hom S Γ (wire b)) : eval (to_term d).property ≈ d
  /-- The axiom `normal_form_completeness`: the term of the evaluation of a
  term is that term, up to alpha, beta and eta. -/
  to_term_eval {S : σ} [Signature.Hashable S] {t : Term S} {Γ : Doctrine.Ty S}
    {b : Signature.Ob S} (h : Typing t Γ b) :
    canonical_form (normal_form (to_term (eval h)).val) = canonical_form (normal_form t)
  /-- Related diagrams have the same term, up to alpha, beta and eta. -/
  to_term_congr {S : σ} [Signature.Hashable S] {Γ : Doctrine.Ty S} {b : Signature.Ob S}
    {d d' : Diagrams.Hom S Γ (wire b)} : d ≈ d' →
      canonical_form (normal_form (to_term d).val) = canonical_form (normal_form (to_term d').val)

namespace Terms

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T] [Terms σ T]
    {S : σ} [Signature.Hashable S] {Γ : Doctrine.Ty S} {b : Signature.Ob S}

  /-- Two terms are the same up to alpha, beta and eta. -/
  def Same (t u : Term S) : Prop := canonical_form (normal_form t) = canonical_form (normal_form u)

  /-- Equal terms, typed alike, evaluate alike. -/
  theorem eval_eq {t u : Term S} (ht : Typing t Γ b) (hu : Typing u Γ b) (h : t = u) :
      eval ht = eval hu := by
    subst h
    rfl

  /-- A term evaluates as its canonical normal form. -/
  theorem eval_equiv_canonical {t : Term S} (h : Typing t Γ b) :
      eval h ≈ eval (canonical_form_typing (normal_form_typing h)) :=
    Setoid.symm (Setoid.trans (canonical_form_soundness _) (normal_form_soundness h))

  /-- Terms that are the same up to alpha, beta and eta evaluate to related
  diagrams. -/
  theorem eval_congr {t u : Term S} (ht : Typing t Γ b) (hu : Typing u Γ b) (h : Same t u) :
      eval ht ≈ eval hu :=
    Setoid.trans (eval_equiv_canonical ht)
      (Setoid.trans (Extrinsic.equiv_of_eq (eval_eq _ _ h)) (Setoid.symm (eval_equiv_canonical hu)))

  /-- **Terms are diagrams with one output**: two diagrams with one output
  are related exactly when their terms are the same up to alpha, beta and
  eta, which is how Python compares them. -/
  theorem equiv_iff {d d' : Diagrams.Hom S Γ (wire b)} :
      d ≈ d' ↔ Same (to_term d).val (to_term d').val :=
    ⟨to_term_congr, fun h => Setoid.trans (Setoid.symm (eval_to_term d))
      (Setoid.trans (eval_congr _ _ h) (eval_to_term d'))⟩

  /-- A term is the same as the term of its evaluation. -/
  theorem same_to_term_eval {t : Term S} (h : Typing t Γ b) : Same (to_term (eval h)).val t :=
    to_term_eval h

end Terms

end DisCoLean.Doctrine
