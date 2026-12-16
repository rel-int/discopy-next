import DisCoLean.Doctrine
import DisCoLean.Monoidal.Interchange
import DisCoLean.Premonoidal.Diagram

/-!
# The doctrine of `abc.PremonoidalCategory`

`premonoidal` is the level with no generator, no axiom and no interchange
law. Its terms are `Monoidal.Free` up to the laws of
`abc.PremonoidalCategory`, `Free.Axioms.premonoidal`; its diagrams are
`Monoidal.Diagram` with types as plumbing, up to the split of a layer into
its left part then its right part, i.e. `Layer.merge` undone; coherence is
`Doctrine.Coherent.ofReadback` with the readback of `Monoidal/Coherence.lean`,
which is proved without the interchange law, and Python's steps are
`Layer.merge` alone, `Interchange.rel_iff_python`.

Python has no module of its own for it: `discopy.monoidal` implements
`abc.PremonoidalCategory` and `abc.MonoidalCategory` at once, and its
diagrams up to `Layer.merge` alone are premonoidal.
-/

namespace DisCoLean.Premonoidal

open CategoryTheory Extrinsic Doctrine Monoidal

/-- The monoidal signature of a staircase: the same wires and boxes. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := S.Ob
  Box := S.Box
  dom b := FreeMonoid.ofList (S.dom b)
  cod b := FreeMonoid.ofList (S.cod b)

/-- `premonoidal` has no axiom and no interchange law. -/
instance axioms (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := Monoidal.Free.Axioms.premonoidal

/-- The wires and the boxes of a staircase. -/
instance signature : Doctrine.Signature Signature where
  Ob S := S.toMonoidal.Ob
  Box S := S.toMonoidal.Box

instance decEqOb (S : Signature) [Doctrine.Signature.Hashable S] : DecidableEq S.toMonoidal.Ob :=
  Doctrine.Signature.Hashable.decEqOb (σ := Signature)

instance decEqBox (S : Signature) [Doctrine.Signature.Hashable S] :
    DecidableEq S.toMonoidal.Box :=
  Doctrine.Signature.Hashable.decEqBox (σ := Signature)

instance decEqBubble (S : Signature) : DecidableEq S.toMonoidal.Bubble :=
  inferInstanceAs (DecidableEq Empty)

/-- The premonoidal category of a premonoidal structure. -/
@[reducible] def cat {Ob' Ar' : Type} [Monoid Ob'] [ExtrinsicCategory Ob' Ar']
    (s : PremonoidalStructure Ob' Ar') : ExtrinsicPremonoidalCategory Ob' Ar' :=
  PremonoidalStructure.toPremonoidal (M := s)

/-- A premonoidal functor preserves the tensor: it sends the tensor of terms
to the tensor of their images. -/
theorem preserves {S : Signature} {Ob' Ar' : Type} [o : Monoid Ob'] [ExtrinsicCategory Ob' Ar']
    [s : PremonoidalStructure Ob' Ar'] (F : @Monoidal.Functor S.toMonoidal Ar' Ob' o (cat s))
    (hF : @Monoidal.Functor.Sound _ _ _ _ (cat s) F _) :
    @Theory.PremonoidalPreserves _ _ _ _ _ o _ _ PremonoidalStructure.of s
      (@Monoidal.Functor.toExtrinsicFunctor _ _ _ _ (cat s) F _ hF) := by
  let _ := cat s
  refine ⟨map_one F.ob, map_mul F.ob, fun f g => ?_⟩
  show (F.map (Monoidal.Free.Hom.tensor f g)).val ≈ _
  rw [Monoidal.Functor.map_tensor, Hom.cast_val]
  exact Setoid.refl _

/-- **The theory**: `Monoidal.Free` up to the laws of
`abc.PremonoidalCategory`, its models premonoidal functors. -/
instance doctrine : Doctrine Signature Theory.premonoidal where
  Ty S := Monoidal.Ty S.toMonoidal
  obj S := (inferInstance : Monoid (Monoidal.Ty S.toMonoidal))
  dom {S} b := S.toMonoidal.dom b
  cod {S} b := S.toMonoidal.cod b
  Free S := Monoidal.Free S.toMonoidal
  freeCategory S := (Monoidal.Free.premonoidal (S := S.toMonoidal)).toExtrinsicCategory
  free S := PremonoidalStructure.of (C := Monoidal.Free.premonoidal (S := S.toMonoidal))
  freeChecker S _ := Monoidal.Free.checker (S := S.toMonoidal)
  box b := Monoidal.Free.Hom.box b
  Model := fun S {_ Ar'} {o} [_] s => @Monoidal.Functor S.toMonoidal Ar' _ o (@cat _ _ o _ s)
  Sound := fun {_ _ _ o} [_] {s} F => @Monoidal.Functor.Sound _ _ _ o (@cat _ _ o _ s) F _
  interpret := fun {_ _ _ o} [_] {s} F hF =>
    ⟨@Monoidal.Functor.toExtrinsicFunctor _ _ _ o (@cat _ _ o _ s) F _ hF, @preserves _ _ _ o _ s F hF⟩

/-- **The diagrams**: `Monoidal.Diagram` with types as plumbing, up to the
split of a layer into its left part then its right part. -/
instance diagrams : Diagrams Signature Theory.premonoidal where
  Layer S _ := Monoidal.Layer S.toMonoidal (Monoidal.Ty S.toMonoidal)
  layer S _ := Monoidal.Layer.quiver (S := S.toMonoidal) (P := Monoidal.Ty S.toMonoidal)
  layerChecker S _ := Monoidal.Layer.checker (S := S.toMonoidal) (P := Monoidal.Ty S.toMonoidal)
  steps S _ := (inferInstance : Monoidal.Congruence S.toMonoidal (Monoidal.Ty S.toMonoidal)).toCongruence
  diagram S _ := PremonoidalStructure.of (C := Monoidal.Diagram.premonoidal (S := S.toMonoidal))
  box b := Monoidal.Diagram.Hom.box b

/-- **What `premonoidal` proves for coherence**: the readback of
`Monoidal/Coherence.lean`, a layer read back as the tensor of its
components. -/
def readback : Readback Signature Theory.premonoidal where
  model S _ := Monoidal.evalFunctor S.toMonoidal
  sound _ _ := Monoidal.evalFunctor_sound
  model_obj _ := rfl
  model_box {S} _ b := heq_of_eq (Monoidal.Functor.map_box (F := Monoidal.evalFunctor S.toMonoidal) b)
  quote l := Monoidal.Layer.Hom.quote l
  quote_eval := fun t => by
    refine Setoid.trans (equiv_of_eq (congrArg Subtype.val (Monoidal.Diagram.Hom.fold_eq _))) ?_
    show Monoidal.Free.Rel (Monoidal.Diagram.quote ((Monoidal.evalFunctor _).map t).val) t.val
    rw [Monoidal.Free.map_evalFunctor]
    exact Monoidal.quote_eval t
  quote_step := fun {_} _ {_ _} s {_ _} h h' => by
    refine Setoid.trans (equiv_of_eq (Monoidal.Diagram.Hom.fold_eq ⟨_, h⟩)) ?_
    exact Setoid.trans (Monoidal.Diagram.quote_step s h h') (equiv_of_eq (Monoidal.Diagram.Hom.fold_eq ⟨_, h'⟩).symm)
  eval_quote l := Monoidal.Layer.eval_quote l

/-- **Coherence**: `Doctrine.Coherent.ofReadback`. -/
instance coherent : Coherent Signature Theory.premonoidal := .ofReadback readback

/-- Coherence against Mathlib: admitted, as Mathlib has no free premonoidal
category to compare with. -/
instance formal : Doctrine.Formal Signature Theory.premonoidal := sorry

/-- The normal form, each layer split into its boxes: admitted until it is
stated in Lean. -/
instance normalising : Doctrine.Normalising Signature Theory.premonoidal := sorry

/-- The plumbing of `premonoidal` is its types. -/
instance plumbed : Doctrine.Plumbed Signature Theory.premonoidal := Doctrine.Plumbed.trivial

/-- The splits into one box per layer: admitted with the normal form. -/
def normalization {S : Signature} [Doctrine.Signature.Hashable S]
    (f : Doctrine.Diagrams.Diagram S) (_ : Normalising.Normalisable f) :
    Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f) :=
  sorry

/-- The rewrites: Python's `Monoidal.Layer.merge`, its only step without the
interchange law. -/
instance rewriting : Doctrine.Rewriting Signature Theory.premonoidal where
  Step S _ := Monoidal.Layer.PythonStep (S := S.toMonoidal) (P := Monoidal.Ty S.toMonoidal)
  generates := Monoidal.Interchange.rel_iff_python
  normalization := normalization

/-- The terms of `premonoidal`: admitted until they are stated in Lean. -/
instance terms : Doctrine.Terms Signature Theory.premonoidal := sorry

example : Doctrine.Complete Signature Theory.premonoidal := inferInstance

end DisCoLean.Premonoidal
