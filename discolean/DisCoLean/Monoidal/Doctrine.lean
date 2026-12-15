import DisCoLean.Doctrine
import DisCoLean.Monoidal.Formal
import DisCoLean.Monoidal.Interchange

/-!
# The doctrine of a level from `monoidal` on

Every level of the hierarchy from `monoidal` on is the free monoidal category
on a monoidal signature, its generators and those it adds, e.g. the swaps of
`symmetric`, up to the axioms it adds, e.g. `swap_naturality`: a `Level`. Its
terms are `Monoidal.Free`, its diagrams `Monoidal.Diagram` with types as
plumbing, and coherence is `Monoidal.coherence`, proved once for all of them.
This file builds the first stages of the doctrine of any level from those, so
that each level states only what is its own.

The theory of every level is `Theory.monoidal` until `discopy.lean` compiles
the classes of `discopy.abc` below `abc.MonoidalCategory`, e.g.
`abc.SymmetricCategory`: the structure a level adds is then generators and
axioms.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic Doctrine

/-- **A level of the hierarchy from `monoidal` on**: a monoidal signature for
each of its signatures, its generators and those it adds, and the axioms it
adds. -/
class Level (σ : Type 1) where
  /-- The monoidal signature of the level, e.g. `Symmetric.Signature.toMonoidal`. -/
  toMonoidal : σ → Signature
  /-- The axioms the level adds, e.g. `Symmetric.Ax`. -/
  axioms (S : σ) : Free.Axioms (toMonoidal S)

namespace Level

  variable {σ : Type 1} [Level σ]

  /-- The axioms of a level, as an instance in this file only: `monoidal`'s
are `Free.Axioms.none`, which is never global. -/
  @[reducible] def instAxioms (S : σ) : Free.Axioms (toMonoidal S) := axioms S

  attribute [local instance] instAxioms

  /-- The wires and the boxes of a level are those of its monoidal signature. -/
  @[reducible] def signature : Doctrine.Signature σ where
    Ob S := (toMonoidal S).Ob
    Box S := (toMonoidal S).Box

  attribute [local instance] signature

  /-- The wires of a hashable signature have decidable equality. -/
  @[reducible] def decEqOb (S : σ) [Signature.Hashable S] : DecidableEq (toMonoidal S).Ob :=
    Signature.Hashable.decEqOb (σ := σ)

  /-- The boxes of a hashable signature have decidable equality. -/
  @[reducible] def decEqBox (S : σ) [Signature.Hashable S] : DecidableEq (toMonoidal S).Box :=
    Signature.Hashable.decEqBox (σ := σ)

  attribute [local instance] decEqOb decEqBox

  /-- A monoidal functor that respects the axioms of the level preserves the
  tensor: it sends the tensor of terms to the tensor of their images. -/
  theorem preserves {S : σ} {Ob' Ar' : Type} [o : Monoid Ob'] [ExtrinsicCategory Ob' Ar']
      [s : MonoidalStructure Ob' Ar'] (F : @Functor (toMonoidal S) Ar' Ob' o s.toMonoidal)
      (hF : @Functor.Sound _ _ _ _ s.toMonoidal F _) :
      @Theory.MonoidalPreserves _ _ _ _ _ o _ _ (MonoidalStructure.of) s
        (@Functor.toExtrinsicFunctor _ _ _ _ s.toMonoidal F _ hF) := by
    let _ := s.toMonoidal
    refine ⟨map_one F.ob, map_mul F.ob, fun f g => ?_⟩
    show (F.map (Free.Hom.tensor f g)).val ≈ _
    rw [Functor.map_tensor, Hom.cast_val]
    exact Setoid.refl _

  /-- **The theory of a level**: its terms are `Monoidal.Free` and its models
  monoidal functors that respect its axioms. -/
  @[reducible] def doctrine : Doctrine σ Theory.monoidal where
    Ty S := Ty (toMonoidal S)
    obj S := (inferInstance : Monoid (Ty (toMonoidal S)))
    dom {S} b := (toMonoidal S).dom b
    cod {S} b := (toMonoidal S).cod b
    Free S := Free (toMonoidal S)
    freeCategory S := (Free.category (S := toMonoidal S)).toExtrinsicCategory
    free S := MonoidalStructure.of (C := Free.category (S := toMonoidal S))
    freeChecker S _ := Free.checker (S := toMonoidal S)
    box b := Free.Hom.box b
    Model := fun S {_ Ar'} {o} [_] s =>
      @Functor (toMonoidal S) Ar' _ o (@MonoidalStructure.toMonoidal _ _ o _ s)
    Sound := fun {_ _ _ o} [_] {s} F =>
      @Functor.Sound _ _ _ o (@MonoidalStructure.toMonoidal _ _ o _ s) F _
    interpret := fun {_ _ _ o} [_] {s} F hF =>
      ⟨@Functor.toExtrinsicFunctor _ _ _ o (@MonoidalStructure.toMonoidal _ _ o _ s) F _ hF,
        @preserves _ _ _ _ _ o _ s F hF⟩

  attribute [local instance] doctrine

  /-- **The diagrams of a level**: `Monoidal.Diagram` with types as
  plumbing, up to the interchange law and the axioms of the level. -/
  @[reducible] def diagrams : Diagrams σ Theory.monoidal where
    Layer S _ := Layer (toMonoidal S) (Ty (toMonoidal S))
    layer S _ := Layer.quiver (S := toMonoidal S) (P := Ty (toMonoidal S))
    layerChecker S _ := Layer.checker (S := toMonoidal S) (P := Ty (toMonoidal S))
    steps S _ := (inferInstance : Congruence (toMonoidal S) (Ty (toMonoidal S))).toCongruence
    diagram S _ := MonoidalStructure.of (C := Diagram.category (S := toMonoidal S))
    box b := Diagram.Hom.box b

  attribute [local instance] diagrams

  /-- **Coherence for a level**: `Monoidal.coherence`. -/
  @[reducible] def coherent : Coherent σ Theory.monoidal where
    eval S _ := ⟨eval (toMonoidal S),
      preserves (s := MonoidalStructure.of (C := Diagram.category (S := toMonoidal S)))
        (evalFunctor (toMonoidal S)) evalFunctor_sound⟩
    eval_box {S} _ b := heq_of_eq (Functor.map_box (F := evalFunctor (toMonoidal S)) b)
    inverse S _ := coherence (toMonoidal S)

  /-- **Coherence against Mathlib for a level**: `Formal.coherence`. -/
  @[reducible] def formal : Doctrine.Formal σ Theory.monoidal where
    Free S := Formal (toMonoidal S)
    category _ := inferInstance
    eval S _ := Formal.eval (toMonoidal S)
    isEquivalence S _ := Formal.coherence (toMonoidal S)

  /-- **The rewrites of a level**: Python's steps, `Interchange`,
  `Layer.merge` and the axioms of the level, which generate its relation by
  `Interchange.rel_iff_python`, given `Diagram.normalization`. -/
  @[reducible] def rewriting [Doctrine.Normalising σ Theory.monoidal]
      (normalization : ∀ {S : σ} [Signature.Hashable S] (f : Doctrine.Diagrams.Diagram S),
        Normalising.Normalisable f → Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f)) :
      Doctrine.Rewriting σ Theory.monoidal where
    Step S _ := Layer.PythonStep (S := toMonoidal S) (P := Ty (toMonoidal S))
    generates := Interchange.rel_iff_python
    normalization := normalization

end Level

end DisCoLean.Monoidal
