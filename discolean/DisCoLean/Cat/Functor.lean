import DisCoLean.Cat.Free
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Functor

/-!
# Functors: the universal property of the free category

`cat.Functor(ob, ar, cod)` is an object for each object and an arrow of the
codomain for each box. It extends to the terms of the free category, by
recursion, and related terms have related images, by induction on the
relation, each axiom closed by the law of the same name in the codomain.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

universe v u

variable {S : Signature} {Ob' : Type u} {Ar' : Type v} [ExtrinsicCategory Ob' Ar']

/-- `cat.Functor(ob, ar, cod)`, into any category presented by raw arrows. -/
structure Functor (S : Signature) (Ar' : Type v) {Ob' : Type u} [ExtrinsicCategory Ob' Ar'] where
  ob : S.Ob → Ob'
  ar : (b : S.Box) → Hom Ar' (ob (S.dom b)) (ob (S.cod b))

namespace Functor

  variable (F : Functor S Ar')

  /-- `Functor.__call__`: the image of a typed term, by recursion on the term. -/
  def apply : (t : Free S) → {A B : S.Ob} → t.Typing A B → Hom Ar' (F.ob A) (F.ob B)
    | .id X, _, _, h =>
      (ExtrinsicCategory.id (F.ob X)).cast (congrArg F.ob h.dom_eq) (congrArg F.ob h.cod_eq)
    | .box b, _, _, h => (F.ar b).cast (congrArg F.ob h.dom_eq) (congrArg F.ob h.cod_eq)
    | .comp f g, _, _, h => ExtrinsicCategory.comp (apply f h.comp_inv.1) (apply g h.comp_inv.2)

  variable {F} {A B C : S.Ob}

  variable (F) in
  /-- `Functor.__call__` on a typed term: `apply`, with the typing it takes
  bundled in the term. -/
  def map (t : Free.Hom S A B) : Hom Ar' (F.ob A) (F.ob B) := F.apply t.val t.property

  @[simp] theorem map_id (A : S.Ob) : F.map (Free.Hom.id A) = ExtrinsicCategory.id (F.ob A) := by
    rw [map, Free.Hom.id, apply]
    rfl

  @[simp] theorem map_box (b : S.Box) : F.map (Free.Hom.box b) = F.ar b := by
    rw [map, Free.Hom.box, apply]
    rfl

  @[simp] theorem map_comp (f : Free.Hom S A B) (g : Free.Hom S B C) :
      F.map (f.comp g) = ExtrinsicCategory.comp (F.map f) (F.map g) := by
    obtain ⟨f, hf⟩ := f
    obtain rfl := hf.cod_eq
    rw [map, Free.Hom.comp, apply]
    rfl

  /-- Related terms have related images: by induction on the relation between
  typed terms, each axiom closed by the law of the same name in the codomain. -/
  theorem map_congr {t u : Free.Hom S A B} (h : t ≈ u) : F.map t ≈ F.map u := by
    induction h using Free.Rel.hom_induction with
    | refl => exact Setoid.refl _
    | symm _ ih => exact Setoid.symm ih
    | trans _ _ ih ih' => exact Setoid.trans ih ih'
    | comp_congr _ _ ih ih' =>
      rw [map_comp, map_comp]
      exact ExtrinsicCategory.comp_congr ih ih'
    | id_comp f =>
      rw [map_comp, map_id]
      exact ExtrinsicCategory.id_comp _
    | comp_id f =>
      rw [map_comp, map_id]
      exact ExtrinsicCategory.comp_id _
    | assoc f g h =>
      simp only [map_comp]
      exact ExtrinsicCategory.assoc _ _ _

  variable (F)

  /-- A functor of DisCoPy is a functor from the free category. -/
  def toExtrinsicFunctor : ExtrinsicFunctor (Free S) Ar' where
    obj := F.ob
    map := F.map
    map_congr := map_congr
    map_id X := equiv_of_eq (map_id X)
    map_comp f g := equiv_of_eq (map_comp f g)

end Functor

end DisCoLean.Cat
