import DisCoLean.Doctrine.Coherent
import DisCoLean.Doctrine.Formal
import DisCoLean.Doctrine.Plumbed
import DisCoLean.Doctrine.Rewriting
import DisCoLean.Doctrine.Terms

/-!
# What every module of DisCoPy proves

`Complete σ T` holds when a module has every stage: it is how DisCoLean says,
uniformly, what each module of DisCoPy has to prove. A stage may admit some
of its fields, a `sorry` in a named theorem, which `Audit.lean` lists.

A module may also have any number of other representations of its free
category, e.g. the staircases of `monoidal`, each a `Represents`, and of
procedures that decide its relation, e.g. `InterchangeEquation`, each a
`Decides`: one for each `up_to` and each `__bool__` of Python.

A module whose free category the terms cannot state yet is a `Module`,
every stage of it admitted at once.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **Every stage of a module of DisCoPy**: its theory, its diagrams, their
coherence, the free category of Mathlib, the normal form, Python's plumbing,
Python's rewrites and Python's terms. -/
class Complete (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T] [Diagrams σ T]
    [Coherent σ T] [Formal σ T] [Normalising σ T] [Plumbed σ T] [Rewriting σ T] [Terms σ T] :
    Prop where

instance {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T] [Coherent σ T]
    [Formal σ T] [Normalising σ T] [Plumbed σ T] [Rewriting σ T] [Terms σ T] : Complete σ T := ⟨⟩

/-- **A module admitted as a whole**: an instance of every stage, bundled,
for a module whose free category `Monoidal.Free` cannot state yet, e.g. one
with the bubble `Curry` of `closed` or the feedback of `feedback`. Such a
module defines `module : Module σ T := sorry`, and `Audit.lean` reads every
stage of it as admitted. -/
structure Module (σ : Type 1) (T : Theory) where
  [signature : Signature σ]
  [doctrine : Doctrine σ T]
  [diagrams : Diagrams σ T]
  [coherent : Coherent σ T]
  [formal : Formal σ T]
  [normalising : Normalising σ T]
  [plumbed : Plumbed σ T]
  [rewriting : Rewriting σ T]
  [terms : Terms σ T]

/-- **Another representation** of the free category of a module, e.g. the
staircases of `monoidal`: raw arrows, a category of `T` up to their relation,
and evaluation from the terms, with an inverse up to the relations. -/
structure Represents (σ : Type 1) [Signature σ] (T : Theory) [Doctrine σ T] where
  /-- The raw arrows of the representation. -/
  Ar (S : σ) [Signature.Hashable S] : Type
  /-- They are a category, up to their relation. -/
  category (S : σ) [Signature.Hashable S] : ExtrinsicCategory (Doctrine.Ty S) (Ar S)
  /-- They are a category of `T`. -/
  struct (S : σ) [Signature.Hashable S] :
    @Theory.Struct T _ (Doctrine.obj S) (Ar S) (category S)
  /-- Evaluate a term in the representation. -/
  eval (S : σ) [Signature.Hashable S] :
    @Theory.Functor T _ _ _ _ _ _ _ (category S) (Doctrine.free S) (struct S)
  /-- Read an arrow back as a term, inverse to evaluation up to the relations. -/
  inverse (S : σ) [Signature.Hashable S] : (eval S).toExtrinsicFunctor.Inverse

/-- **A procedure that decides the relation of diagrams**, e.g.
`InterchangeEquation.__bool__` or `Equation(up_to=normal_form)`: a program on
two raw diagrams, sound and complete on those it covers. -/
structure Decides (σ : Type 1) [Signature σ] (T : Theory) [Doctrine σ T] [Diagrams σ T] where
  /-- The diagrams the procedure is complete on. -/
  Covers {S : σ} [Signature.Hashable S] : Diagrams.Diagram S → Prop
  /-- The procedure, `bool(Equation(f, g))`. -/
  check {S : σ} [Signature.Hashable S] : Diagrams.Diagram S → Diagrams.Diagram S → Bool
  /-- It is sound and complete on the diagrams it covers. -/
  check_iff {S : σ} [Signature.Hashable S] {A B : Doctrine.Ty S} {f g : Diagrams.Hom S A B} :
    Covers f.val → Covers g.val → (check f.val g.val = true ↔ f ≈ g)

namespace Represents

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T]

  /-- A representation is the free category: evaluation is an equivalence. -/
  theorem isEquivalence (R : Represents σ T) (S : σ) [Signature.Hashable S] :
      letI := R.category S
      (R.eval S).toExtrinsicFunctor.toFunctor.IsEquivalence :=
    letI := R.category S
    (R.inverse S).isEquivalence

end Represents

namespace Decides

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]

  /-- The normal form decides the relation on the diagrams it normalises,
  as `Equation(up_to=normal_form)` does. -/
  def normalForm [Normalising σ T]
      [∀ (S : σ) [Signature.Hashable S], DecidableEq (Diagrams.Diagram S)] :
      Decides σ T where
    Covers := Extrinsic.Normalising.Normalisable
    check f g := decide (Extrinsic.Normalising.normalForm f = Extrinsic.Normalising.normalForm g)
    check_iff nf ng := by
      rw [decide_eq_true_iff]
      exact (Normalising.equiv_iff nf ng).symm

end Decides

end DisCoLean.Doctrine
