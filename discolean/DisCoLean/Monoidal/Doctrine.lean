import DisCoLean.Doctrine
import DisCoLean.Monoidal.Coherence

/-!
# The doctrine of a level from `monoidal` on

Every level of the hierarchy from `monoidal` on is the free monoidal category
on a monoidal signature, its generators and those it adds, e.g. the swaps of
`symmetric`, up to the axioms it adds, e.g. `swap_naturality`: a `Level`. Its
terms are `Monoidal.Free`, its diagrams `Monoidal.Diagram` with types as
plumbing, and coherence is `Doctrine.Coherent.ofReadback` with what
`Monoidal/Coherence.lean` proves, once for all of them. This file builds the first stages of the doctrine of any level from those, so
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
  /-- A level from `monoidal` on has the interchange law. -/
  interchange (S : σ) : (axioms S).Interchange := by intros; trivial

namespace Level

  variable {σ : Type 1} [Level σ]

  /-- The axioms of a level, as an instance in this file only: `monoidal`'s
are `Free.Axioms.none`, which is never global. -/
  @[reducible] def instAxioms (S : σ) : Free.Axioms (toMonoidal S) := axioms S

  /-- The interchange law of a level, as an instance in this file only. -/
  instance instInterchange (S : σ) : @Free.Interchange (toMonoidal S) (axioms S) := ⟨interchange S⟩

  attribute [local instance] instAxioms

  /-- The wires, the boxes and the bubbles of a level are those of its
  monoidal signature. -/
  @[reducible] def signature : Doctrine.Signature σ where
    Ob S := (toMonoidal S).Ob
    Box S := (toMonoidal S).Box
    Bubble S := (toMonoidal S).Bubble

  attribute [local instance] signature

  /-- The wires of a hashable signature have decidable equality. -/
  @[reducible] def decEqOb (S : σ) [Signature.Hashable S] : DecidableEq (toMonoidal S).Ob :=
    Signature.Hashable.decEqOb (σ := σ)

  /-- The boxes of a hashable signature have decidable equality. -/
  @[reducible] def decEqBox (S : σ) [Signature.Hashable S] : DecidableEq (toMonoidal S).Box :=
    Signature.Hashable.decEqBox (σ := σ)

  /-- The bubbles of a hashable signature have decidable equality. -/
  @[reducible] def decEqBubble (S : σ) [Signature.Hashable S] :
      DecidableEq (toMonoidal S).Bubble :=
    Signature.Hashable.decEqBubble (σ := σ)

  attribute [local instance] decEqOb decEqBox decEqBubble

  /-- The premonoidal category of a monoidal structure. -/
  @[reducible] def cat {Ob' Ar' : Type} [Monoid Ob'] [ExtrinsicCategory Ob' Ar']
      (s : MonoidalStructure Ob' Ar') : ExtrinsicPremonoidalCategory Ob' Ar' :=
    s.toMonoidal.toExtrinsicPremonoidalCategory

  /-- A monoidal functor that respects the axioms of the level preserves the
  tensor: it sends the tensor of terms to the tensor of their images. -/
  theorem preserves {S : σ} {Ob' Ar' : Type} [o : Monoid Ob'] [ExtrinsicCategory Ob' Ar']
      [s : MonoidalStructure Ob' Ar'] (F : @Functor (toMonoidal S) Ar' Ob' o (cat s))
      (hF : @Functor.Sound _ _ _ _ (cat s) F _) :
      @Theory.PremonoidalPreserves _ _ _ _ _ o _ _ PremonoidalStructure.of
        s.toPremonoidalStructure (@Functor.toExtrinsicFunctor _ _ _ _ (cat s) F _ hF) := by
    let _ := cat s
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
    Model := fun S {_ Ar'} {o} [_] s => @Functor (toMonoidal S) Ar' _ o (@cat _ _ o _ s)
    Sound := fun {_ _ _ o} [_] {s} F => @Functor.Sound _ _ _ o (@cat _ _ o _ s) F _
    interpret := fun {_ _ _ o} [_] {s} F hF =>
      ⟨@Functor.toExtrinsicFunctor _ _ _ o (@cat _ _ o _ s) F _ hF, @preserves _ _ _ _ _ o _ s F hF⟩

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

  /-- **What a level proves for coherence**: a layer reads back as the
  tensor of its components, and `Monoidal/Coherence.lean` proves the rest. -/
  def readback : Readback σ Theory.monoidal where
    model S _ := evalFunctor (toMonoidal S)
    sound _ _ := evalFunctor_sound
    model_obj _ := rfl
    model_box {S} _ b := heq_of_eq (Functor.map_box (F := evalFunctor (toMonoidal S)) b)
    quote l := Layer.Hom.quote l
    quote_eval := fun t => by
      refine Setoid.trans (equiv_of_eq (congrArg Subtype.val (Diagram.Hom.fold_eq _))) ?_
      show Free.Rel (Diagram.quote ((evalFunctor _).map t).val) t.val
      rw [Free.map_evalFunctor]
      exact quote_eval t
    quote_step := fun {_} _ {_ _} s {_ _} h h' => by
      refine Setoid.trans (equiv_of_eq (Diagram.Hom.fold_eq ⟨_, h⟩)) ?_
      exact Setoid.trans (Diagram.quote_step s h h') (equiv_of_eq (Diagram.Hom.fold_eq ⟨_, h'⟩).symm)
    eval_quote l := Layer.eval_quote l

  /-- **Coherence for a level**: `Doctrine.Coherent.ofReadback`. -/
  @[reducible] def coherent : Coherent σ Theory.monoidal := .ofReadback readback

end Level

/-- A monoidal signature with axioms, e.g. those of a level: a level of its
own, for a statement about one signature. -/
structure Presentation where
  toSignature : Signature
  axioms : Free.Axioms toSignature
  interchange : axioms.Interchange

instance : Level Presentation :=
  ⟨Presentation.toSignature, Presentation.axioms, Presentation.interchange⟩

section coherence

  variable (S : Signature) [DecidableEq S.Ob] [Free.Axioms S]

  /-- Evaluate a term as a diagram: the functor that is the identity on boxes. -/
  def eval : ExtrinsicFunctor (Free S) (Diagram S (Ty S)) :=
    (evalFunctor S).toExtrinsicFunctor evalFunctor_sound

  variable [Free.Interchange S]

  /-- **Coherence for a monoidal signature with axioms**: that of its level,
  `Level.coherent`. Its boxes need no equality to compare: any will do. -/
  noncomputable def coherence : (Monoidal.eval S).Inverse :=
    letI := Level.signature (σ := Presentation)
    letI : Signature.Hashable (⟨S, inferInstance, Fact.out⟩ : Presentation) :=
      ⟨‹DecidableEq S.Ob›, Classical.decEq _, Classical.decEq _⟩
    letI := Level.doctrine (σ := Presentation)
    letI := Level.diagrams (σ := Presentation)
    let I := @Coherent.inverse _ _ _ _ _ (Level.coherent (σ := Presentation)) ⟨S, inferInstance, Fact.out⟩ _
    { quote := fun g => I.quote g
      quote_congr := fun h => I.quote_congr h
      quote_map := fun f => I.quote_map f
      map_quote := fun g => by
        have h : Cat.Arrow.Rel _ g.val := I.map_quote g
        exact h
      obj_surjective := I.obj_surjective }

  /-- Diagrams up to interchange and the axioms of a level are its free
  category: `eval` is full, faithful and essentially surjective. For
  `monoidal`, which has no axiom of its own, monoidal diagrams up to
  interchange are the free monoidal category. -/
  theorem free : (Monoidal.eval S).toFunctor.IsEquivalence := (coherence S).isEquivalence

  /-- Both sides are monoidal categories of Mathlib. -/
  example : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
  example : MonoidalCategory (Extrinsic.Cat (Diagram S (Ty S))) := inferInstance


end coherence

end DisCoLean.Monoidal
