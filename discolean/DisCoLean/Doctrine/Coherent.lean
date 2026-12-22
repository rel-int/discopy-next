import DisCoLean.Doctrine.Diagrams
import DisCoLean.Cat.Fold

/-!
# Coherence of a doctrine

Evaluating a term as a diagram, the functor of `T` that sends a box to
itself, has an inverse up to the relations: the diagrams of Python are the
arrows of the free category. Every module states its coherence this way.

Every module proves it the same way, too, and `Coherent.ofReadback` is that
proof, once. Evaluation is the universal property, applied to the model of
the signature in its diagrams: `Functor(ob=lambda x: x, ar=lambda f: f)`, a
box to itself and a bubble to the bubble of its arg. Reading a diagram back is the fold of its layers, each read back as
a term: `Cat.Arrow.Hom.fold`, the universal property of `cat.Arrow`. The
three laws of the inverse are then

* `quote_map`: reading back an evaluated term gives the term, by induction on
  the term, which is what a module proves: the cases are its rules;
* `quote_congr`: the fold respects the steps when each step reads back to
  related terms (`Cat.Arrow.Hom.fold_rel`), which a module proves of each of
  its steps, an axiom by the law above;
* `map_quote`: a diagram is the evaluation of its reading, by induction on
  the diagram (`Readback.eval_fold`), when each layer is the evaluation of its
  own reading, which a module proves of its layers.

What is left to a module is a `Readback`: that model, how to read a layer
back, and the three facts above about its terms, its steps and its layers.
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

/-- **What a module proves for coherence**: the model of the signature in its
diagrams, a box to itself, which respects the axioms, so that terms evaluate
as diagrams; a layer read back as a term; and the three facts that make reading back an inverse: an
evaluated term reads back as itself, each step reads back to related terms,
and each layer is the evaluation of its reading. -/
structure Readback (σ : Type 1) [Signature σ] (T : Theory) [Doctrine σ T] [Diagrams σ T] where
  /-- The model of the signature in its diagrams: `Functor(ob=lambda x: x,
  ar=lambda f: f)`, a box to itself and a bubble to the bubble of its arg. -/
  model (S : σ) [Signature.Hashable S] : Doctrine.Model S (Diagrams.diagram S)
  /-- It respects the axioms of the module. -/
  sound (S : σ) [Signature.Hashable S] : Doctrine.Sound (model S)
  /-- Its functor is the identity on types. -/
  model_obj {S : σ} [Signature.Hashable S] (A : Doctrine.Ty S) :
    (Doctrine.interpret (model S) (sound S)).toExtrinsicFunctor.obj A = A
  /-- Its functor sends a box to itself. -/
  model_box {S : σ} [Signature.Hashable S] (b : Signature.Box S) :
    (Doctrine.interpret (model S) (sound S)).toExtrinsicFunctor.map (Doctrine.box b) ≍
      Diagrams.box (T := T) b
  /-- A layer read back as a term, e.g. the tensor of its components. -/
  quote {S : σ} [Signature.Hashable S] {A B : Doctrine.Ty S} :
    Extrinsic.Hom (Diagrams.Layer S) A B → Doctrine.Free.Hom S A B
  /-- An evaluated term reads back as itself: by induction on the term. -/
  quote_eval {S : σ} [Signature.Hashable S] {A B : Doctrine.Ty S}
    (t : Doctrine.Free.Hom S A B) :
    (Cat.Arrow.Hom.fold quote
      (((Doctrine.interpret _ (sound S)).toExtrinsicFunctor.map t).cast
        (model_obj A) (model_obj B))).val ≈ t.val
  /-- A step reads back to related terms, e.g. an interchange to an instance
  of bifunctoriality. -/
  quote_step {S : σ} [Signature.Hashable S] {ls ls' : List (Diagrams.Layer S)}
    (_ : Cat.Congruence.Generator ls ls') {U V : Doctrine.Ty S}
    (h : Cat.Arrow.Typing (⟨ls, U, V⟩ : Diagrams.Diagram S) U V)
    (h' : Cat.Arrow.Typing (⟨ls', U, V⟩ : Diagrams.Diagram S) U V) :
    Cat.Arrow.Hom.fold quote ⟨_, h⟩ ≈ Cat.Arrow.Hom.fold quote ⟨_, h'⟩
  /-- A layer is the evaluation of its reading. -/
  eval_quote {S : σ} [Signature.Hashable S] {A B : Doctrine.Ty S}
    (l : Extrinsic.Hom (Diagrams.Layer S) A B) :
    ((Doctrine.interpret _ (sound S)).toExtrinsicFunctor.map (quote l)).val ≈
      (Cat.Arrow.Hom.box l).val

namespace Readback

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]
    (R : Readback σ T) (S : σ) [Signature.Hashable S]

  /-- Evaluate a term as a diagram: the universal property, applied to the
  model of the signature in its diagrams. -/
  def eval : T.Functor (Doctrine.free S) (Diagrams.diagram S) :=
    Doctrine.interpret _ (R.sound S)

  theorem eval_obj (A : Doctrine.Ty S) : (R.eval S).toExtrinsicFunctor.obj A = A :=
    R.model_obj A

  variable {S}

  /-- Read a diagram back: the fold of its layers. -/
  def quoteHom {A B : Doctrine.Ty S} (f : Diagrams.Hom S A B) : Doctrine.Free.Hom S A B :=
    Cat.Arrow.Hom.fold R.quote f

  /-- A diagram is the evaluation of its reading, by induction on the
  diagram, a layer at a time. -/
  theorem eval_fold {A B : Doctrine.Ty S} (f : Diagrams.Hom S A B) :
      ((R.eval S).toExtrinsicFunctor.map (R.quoteHom f)).val ≈ f.val := by
    induction f using Cat.Arrow.Hom.induction with
    | id X => exact ExtrinsicFunctor.map_id_val (R.eval_obj S) X
    | cons l f ih =>
      rw [quoteHom, Cat.Arrow.Hom.fold_cons, Cat.Arrow.Hom.cons_eq]
      exact ExtrinsicFunctor.map_comp_val (R.eval_obj S) (R.eval_quote l) ih

end Readback

/-- **Coherence, proved once**: from what a module proves for it. -/
@[reducible] def Coherent.ofReadback {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]
    (R : Readback σ T) : Coherent σ T where
  eval S _ := R.eval S
  eval_box {S} _ b := R.model_box b
  inverse S _ :=
    { quote := fun g => R.quoteHom (g.cast (R.eval_obj S _) (R.eval_obj S _))
      quote_congr := fun h => Cat.Arrow.Hom.fold_rel R.quote_step h
      quote_map := fun t => R.quote_eval t
      map_quote := fun g => R.eval_fold _
      obj_surjective := fun A => ⟨A, R.eval_obj S A⟩ }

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
