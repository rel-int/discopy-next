import DisCoLean.Cat.Congruence
import DisCoLean.Cat.Functor
import DisCoLean.Doctrine

/-!
# Coherence: arrows are the free category

`cat` compares arrows on the nose: it has no step. A box, as a layer, reads
back as itself, and coherence is `Doctrine.Coherent.ofReadback`, the argument
every module shares: evaluation is the universal property, applied to the
boxes as arrows, and reading back is the fold of the boxes of an arrow.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

variable {S : Signature}

/-- `cat` compares arrows of boxes on the nose. -/
instance : Congruence S.Box := ⟨fun _ _ => Empty⟩

instance : Congruence.Discrete S.Box where
  not_generator := ⟨fun h => Empty.elim h⟩

/-- A box, as a typed arrow. -/
def box (b : S.Box) : Hom (Arrow S.Box) (S.dom b) (S.cod b) := ⟨.box b, .box ⟨rfl, rfl⟩⟩

/-- A box, as a layer, read back: the box. -/
def quote {A B : S.Ob} (b : Extrinsic.Hom S.Box A B) : Free.Hom S A B :=
  (Free.Hom.box b.val).cast b.property.1 b.property.2

/-- Evaluate a term as an arrow: the functor that is the identity on boxes. -/
def eval (S : Signature) : ExtrinsicFunctor (Free S) (Arrow S.Box) :=
  (Functor.mk _root_.id box).toExtrinsicFunctor

/-- A term is the reading of its evaluation, by induction on the typed term:
a box is itself, and the reading of a composite is the composite. -/
theorem quote_eval {A B : S.Ob} (t : Free.Hom S A B) :
    (Arrow.Hom.fold quote ((eval S).map t)).val ≈ t.val := by
  induction t using Free.Hom.induction with
  | id A => exact Setoid.refl _
  | box b =>
    rw [show (eval S).map (Free.Hom.box b) = box b from Functor.map_box b]
    exact Arrow.Hom.fold_box (q := quote) ⟨b, rfl, rfl⟩
  | comp f g ihf ihg =>
    rw [show (eval S).map (f.comp g) = ExtrinsicCategory.comp ((eval S).map f) ((eval S).map g)
      from Functor.map_comp f g]
    exact Setoid.trans (Arrow.Hom.fold_comp _ _) (ExtrinsicCategory.comp_congr ihf ihg)

instance signature : Doctrine.Signature Signature where
  Ob S := S.Ob
  Box S := S.Box

/-- The theory: `Cat.Free` and `cat.Functor`. -/
instance doctrine : Doctrine Signature Doctrine.Theory.category where
  Ty S := S.Ob
  obj _ := ()
  dom {S} b := S.dom b
  cod {S} b := S.cod b
  Free S := Free S
  freeCategory _ := Free.category
  free _ := ()
  freeChecker S _ :=
    letI : DecidableEq S.Ob := Doctrine.Signature.Hashable.decEqOb (σ := Signature) (S := S)
    Free.checker
  box b := Free.Hom.box b
  Model := fun S {_ Ar'} {_} [_] _ => Functor S Ar'
  Sound _ := True
  interpret F _ := ⟨F.toExtrinsicFunctor, trivial⟩
  boxes _ ar := Functor.mk _root_.id ar
  interpret_obj _ _ := rfl
  interpret_box _ b := heq_of_eq (Functor.map_box b)

/-- The diagrams: `cat.Arrow` of boxes, with no step. -/
instance diagrams : Doctrine.Diagrams Signature Doctrine.Theory.category where
  Layer S _ := S.Box
  layer _ _ := inferInstance
  layerChecker _ _ := inferInstance
  steps _ _ := inferInstance
  diagram _ _ := ()
  box b := box b

/-- **What `cat` proves for coherence**: a box reads back as itself, a term
is the reading of its evaluation, there is no step, and a box is the
evaluation of its reading. -/
def readback : Doctrine.Readback Signature Doctrine.Theory.category where
  quote := quote
  sound _ := trivial
  quote_step s := Empty.elim s
  quote_eval t := quote_eval t
  eval_quote := by
    rintro S _ A B ⟨b, rfl, rfl⟩
    exact equiv_of_eq (congrArg Subtype.val (Functor.map_box (F := Functor.mk _root_.id box) b))

/-- **Coherence for `cat`**: `Doctrine.Coherent.ofReadback`. -/
instance coherent : Doctrine.Coherent Signature Doctrine.Theory.category :=
  Doctrine.Coherent.ofReadback readback

/-- **Coherence for `cat`**, for any signature: evaluation has an inverse up
to the relations. Its boxes need no equality to compare: any will do. -/
noncomputable def coherence (S : Signature) : (eval S).Inverse :=
  letI := Doctrine.Signature.Hashable.classical (σ := Signature) S
  Doctrine.Coherent.inverse (T := Doctrine.Theory.category) S

/-- Arrows are the free category: `eval` is full, faithful and essentially
surjective. -/
theorem free (S : Signature) : (eval S).toFunctor.IsEquivalence := (coherence S).isEquivalence

end DisCoLean.Cat
