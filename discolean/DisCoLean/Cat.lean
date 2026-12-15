import DisCoLean.Cat.Signature
import DisCoLean.Cat.Free
import DisCoLean.Cat.Functor
import DisCoLean.Cat.Arrow
import DisCoLean.Cat.Congruence
import DisCoLean.Cat.Coherence
import DisCoLean.Cat.Category
import DisCoLean.Cat.Term
import DisCoLean.Doctrine
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# `discopy.cat`

The doctrine of `discopy.cat`: every stage of `Doctrine.Complete`, proved in
the files of `DisCoLean/Cat/` or admitted by name. A diagram of `cat` is an
arrow of boxes, compared on the nose.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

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

/-- The diagrams: `cat.Arrow` of boxes, with no step. -/
instance diagrams : Doctrine.Diagrams Signature Doctrine.Theory.category where
  Layer S _ := S.Box
  layer _ _ := inferInstance
  layerChecker _ _ := inferInstance
  steps _ _ := inferInstance
  diagram _ _ := ()
  box b := box b

/-- Coherence: `Cat.coherence`. -/
instance coherent : Doctrine.Coherent Signature Doctrine.Theory.category where
  eval S _ := ⟨eval S, trivial⟩
  eval_box {S} _ b := by
    show HEq ((Functor.mk (S := S) _root_.id box).map (Free.Hom.box b)) (box b)
    exact heq_of_eq (Functor.map_box b)
  inverse S _ := coherence S

/-- The boxes of a signature, as a quiver of Mathlib on its objects. -/
def Graph (S : Signature) : Type := S.Ob

instance (S : Signature) : Quiver (Graph S) := ⟨fun X Y => {b : S.Box // S.dom b = X ∧ S.cod b = Y}⟩

/-- A box, as an arrow of Mathlib between its objects. -/
def Graph.box (S : Signature) : Graph S ⥤q Extrinsic.Cat (Arrow S.Box) where
  obj X := ⟨X⟩
  map b := Extrinsic.Cat.homMk ((Cat.box b.val).cast b.property.1 b.property.2)

/-- **Coherence against Mathlib for `cat`**: the free category of Mathlib on
the boxes, `Paths`, is equivalent to arrows of boxes. Admitted: an arrow is
the composite of its boxes, `Arrow.quote`, and a path is the list of its
boxes. -/
theorem Graph.isEquivalence (S : Signature) : (Paths.lift (Graph.box S)).IsEquivalence := sorry

/-- The free category of Mathlib: `Paths`. -/
instance formal : Doctrine.Formal Signature Doctrine.Theory.category where
  Free S := Paths (Graph S)
  category _ := inferInstance
  eval S _ := Paths.lift (Graph.box S)
  isEquivalence S _ := Graph.isEquivalence S

/-- The normal form of `cat` is the arrow itself: arrows are compared on the
nose. -/
instance normalising : Doctrine.Normalising Signature Doctrine.Theory.category where
  normalising S _ :=
    { Normalisable _ := True
      normalForm := _root_.id
      typing f := f.property
      sound _ _ := Setoid.refl _
      complete _ _ h := Arrow.Rel.eq (Box := S.Box) h }

/-- The plumbing of `cat` is its objects. -/
instance plumbed : Doctrine.Plumbed Signature Doctrine.Theory.category := Doctrine.Plumbed.trivial

/-- The rewrites of `cat` have no step: an arrow is its own normal form. -/
instance rewriting : Doctrine.Rewriting Signature Doctrine.Theory.category :=
  Doctrine.Rewriting.ofSteps fun f _ => Arrow.Hom.id f

/-- The terms of `cat`, `cat.Term`: admitted until `Cat/Term.lean` is stated
on `cat.Arrow`. -/
instance terms : Doctrine.Terms Signature Doctrine.Theory.category := sorry

example : Doctrine.Complete Signature Doctrine.Theory.category := inferInstance

end DisCoLean.Cat
