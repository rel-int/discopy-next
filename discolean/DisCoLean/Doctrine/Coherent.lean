import DisCoLean.Doctrine.Diagrams

/-!
# Coherence of a doctrine

Evaluating a term as a diagram, the functor of `T` that sends a box to
itself, has an inverse up to the relations: the diagrams of Python are the
arrows of the free category. Every module states its coherence this way.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **Coherence of a module of DisCoPy**: evaluation, a functor of `T` from
the terms to the diagrams that sends a box to itself, and its inverse up to
the relations, which reads a diagram back as a term. -/
class Coherent (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T]
    [Diagrams σ T] where
  /-- Evaluate a term as a diagram. -/
  eval (S : σ) [Signature.Hashable S] : T.Functor (Doctrine.free S) (Diagrams.diagram S)
  /-- Evaluation sends a box to itself. -/
  eval_box {S : σ} [Signature.Hashable S] (b : Signature.Box S) :
    (eval S).toExtrinsicFunctor.map (Doctrine.box b) ≍ Diagrams.box (T := T) b
  /-- Reading a diagram back as a term, inverse to evaluation up to the
  relations. -/
  inverse (S : σ) [Signature.Hashable S] : (eval S).toExtrinsicFunctor.Inverse

namespace Coherent

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T] [Coherent σ T]

  /-- **Coherence**: the diagrams of the module are its free category, i.e.
  evaluation is full, faithful and essentially surjective. -/
  theorem free (S : σ) [Signature.Hashable S] :
      (eval S).toExtrinsicFunctor.toFunctor.IsEquivalence :=
    (inverse S).isEquivalence

  /-- Terms are related exactly when their diagrams are. -/
  theorem equiv_iff (S : σ) [Signature.Hashable S] {A B : Doctrine.Ty S}
      {t u : Doctrine.Free.Hom S A B} :
      t ≈ u ↔ (eval S).toExtrinsicFunctor.map t ≈ (eval S).toExtrinsicFunctor.map u :=
    ⟨(eval S).toExtrinsicFunctor.map_congr, fun h =>
      Setoid.trans (Setoid.symm ((inverse S).quote_map t))
        (Setoid.trans ((inverse S).quote_congr h) ((inverse S).quote_map u))⟩

end Coherent

end DisCoLean.Doctrine
