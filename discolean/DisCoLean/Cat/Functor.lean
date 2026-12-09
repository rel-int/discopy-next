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

  variable {F} {f g : Free S} {A B C : S.Ob}

  theorem apply_id (X : S.Ob) (h : (Free.id X).Typing X X) :
      F.apply (.id X) h = ExtrinsicCategory.id (F.ob X) := by
    rw [apply]
    rfl

  theorem apply_box (b : S.Box) (h : (Free.box b).Typing (S.dom b) (S.cod b)) :
      F.apply (.box b) h = F.ar b := by
    rw [apply]
    rfl

  /-- The image of a composite, whatever the object the two terms meet at. -/
  theorem apply_comp (hf : f.Typing A B) (hg : g.Typing B C) (h : (f.comp g).Typing A C) :
      F.apply (.comp f g) h = ExtrinsicCategory.comp (F.apply f hf) (F.apply g hg) := by
    obtain rfl := hf.cod_eq
    rw [apply]

  /-- Related terms have related images: by induction on the relation, each
  axiom closed by the law of the same name in the codomain. -/
  theorem apply_congr {t u : Free S} (h : Free.Rel t u) :
      ∀ {A B : S.Ob} (ht : t.Typing A B) (hu : u.Typing A B),
        (F.apply t ht).val ≈ (F.apply u hu).val := by
    induction h with
    | refl => intro _ _ _ _; exact Setoid.refl _
    | symm _ ih => intro _ _ ht hu; exact Setoid.symm (ih hu ht)
    | trans h _ ih ih' =>
      intro _ _ ht hu
      exact Setoid.trans (ih ht (h.typing_iff.1 ht)) (ih' (h.typing_iff.1 ht) hu)
    | comp_congr h h' ih ih' =>
      intro _ _ ht hu
      obtain ⟨hf, hg⟩ := ht.comp_inv
      rw [apply_comp hf hg ht, apply_comp (h.typing_iff.1 hf) (h'.typing_iff.1 hg) hu]
      exact ExtrinsicCategory.comp_congr (ih hf _) (ih' hg _)
    | id_comp hf =>
      intro _ _ ht hu
      obtain rfl := hf.dom_eq.symm.trans hu.dom_eq
      rw [apply_comp (.id _) hu ht, apply_id]
      exact ExtrinsicCategory.id_comp _
    | comp_id hf =>
      intro _ _ ht hu
      obtain rfl := hf.cod_eq.symm.trans hu.cod_eq
      rw [apply_comp hu (.id _) ht, apply_id]
      exact ExtrinsicCategory.comp_id _
    | assoc f g h =>
      intro _ _ ht hu
      obtain ⟨hfg, hh⟩ := ht.comp_inv
      obtain ⟨hf, hg⟩ := hfg.comp_inv
      rw [apply_comp hfg hh ht, apply_comp hf hg hfg, apply_comp hf (.comp hg hh) hu,
        apply_comp hg hh]
      exact ExtrinsicCategory.assoc _ _ _

  variable (F)

  /-- A functor of DisCoPy is a functor from the free category. -/
  def toExtrinsicFunctor : ExtrinsicFunctor (Free S) Ar' where
    obj := F.ob
    map f := F.apply f.val f.property
    map_congr h := apply_congr h _ _
    map_id X := by
      rw [show (ExtrinsicCategory.id X : Hom (Free S) X X) = ⟨.id X, .id X⟩ from rfl, apply_id]
      exact Setoid.refl _
    map_comp f g := by
      rw [show ExtrinsicCategory.comp f g = ⟨.comp f.val g.val, .comp f.property g.property⟩
        from rfl, apply_comp f.property g.property]
      exact Setoid.refl _

end Functor

end DisCoLean.Cat
