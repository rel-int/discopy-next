import DisCoLean.Monoidal.Free
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Functor

/-!
# Functors: the universal property of the free monoidal category

`monoidal.Functor(ob, ar, cod)` is a morphism of monoids on the types, which
Python gives on the wires, and an arrow of the codomain for each box. It
extends to the terms of the free monoidal category, by recursion, and related
terms have related images, by induction on the relation, each axiom closed by
the law of the same name in the codomain.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic ExtrinsicMonoidalCategory

universe v u

variable {S : Signature} {Ob' : Type u} {Ar' : Type v} [Monoid Ob']
  [ExtrinsicMonoidalCategory Ob' Ar']

/-- `monoidal.Functor(ob, ar, cod)`, into any monoidal category presented by
raw arrows. -/
structure Functor (S : Signature) (Ar' : Type v) {Ob' : Type u} [Monoid Ob']
    [ExtrinsicMonoidalCategory Ob' Ar'] where
  ob : Ty S →* Ob'
  ar : (b : S.Box) → Hom Ar' (ob (S.dom b)) (ob (S.cod b))

namespace Functor

  variable (F : Functor S Ar')

  /-- `Functor.__call__`: the image of a typed term, by recursion on the term. -/
  def apply : (t : Free S) → {A B : Ty S} → t.Typing A B → Hom Ar' (F.ob A) (F.ob B)
    | .id X, _, _, h =>
      (ExtrinsicCategory.id (F.ob X)).cast (congrArg F.ob h.dom_eq) (congrArg F.ob h.cod_eq)
    | .box b, _, _, h => (F.ar b).cast (congrArg F.ob h.dom_eq) (congrArg F.ob h.cod_eq)
    | .comp f g, _, _, h => ExtrinsicCategory.comp (apply f h.comp_inv.1) (apply g h.comp_inv.2)
    | .tensor f g, _, _, h =>
      (tensor (apply f h.tensor_inv.1) (apply g h.tensor_inv.2.1)).cast
        ((map_mul F.ob _ _).symm.trans (congrArg F.ob h.tensor_inv.2.2.1))
        ((map_mul F.ob _ _).symm.trans (congrArg F.ob h.tensor_inv.2.2.2))

  variable {F} {f g : Free S} {A B C D X Y : Ty S}

  theorem apply_id (X : Ty S) (h : (Free.id X).Typing A B) :
      (F.apply (.id X) h).val = (ExtrinsicCategory.id (F.ob X) : Hom Ar' _ _).val := by
    rw [apply]
    rfl

  theorem apply_box (b : S.Box) (h : (Free.box b).Typing A B) :
      (F.apply (.box b) h).val = (F.ar b).val := by
    rw [apply]
    rfl

  /-- The image of a composite, whatever the object the two terms meet at. -/
  theorem apply_comp (hf : f.Typing A B) (hg : g.Typing B C) (h : (f.comp g).Typing A C) :
      F.apply (.comp f g) h = ExtrinsicCategory.comp (F.apply f hf) (F.apply g hg) := by
    obtain rfl := hf.cod_eq
    rw [apply]

  /-- The image of a tensor, whatever the types its terms are given. -/
  theorem apply_tensor (hf : f.Typing A B) (hg : g.Typing C D) (h : (f.tensor g).Typing X Y) :
      (F.apply (.tensor f g) h).val = (tensor (F.apply f hf) (F.apply g hg)).val := by
    obtain rfl := hf.dom_eq
    obtain rfl := hf.cod_eq
    obtain rfl := hg.dom_eq
    obtain rfl := hg.cod_eq
    rw [apply]
    rfl

  /-- The image of a term does not depend on how it is typed. -/
  theorem apply_val (h : f.Typing A B) (h' : f.Typing X Y) :
      (F.apply f h).val = (F.apply f h').val := by
    obtain ⟨rfl, rfl⟩ := h.unique h'
    rfl

  /-- The image of a tensor of terms typed as the rule `mix` types them. -/
  theorem apply_tensor' (hf : f.Typing A B) (hg : g.Typing C D) :
      F.apply (.tensor f g) (.tensor hf hg) = (tensor (F.apply f hf) (F.apply g hg)).cast
        (map_mul F.ob A C).symm (map_mul F.ob B D).symm :=
    Subtype.ext (apply_tensor hf hg _)

  /-- `monoidal` has no axiom of its own for a functor to respect. -/
  theorem sound_none (F : Functor S Ar') :
      ∀ {A B : Ty S} {t u : Free.Hom S A B}, Free.Axioms.Ax (self := Free.Axioms.none) t u →
        (F.apply t.val t.property).val ≈ (F.apply u.val u.property).val :=
    fun h => h.elim

  variable [Free.Axioms S]

  variable (F) in
  /-- A functor respects the axioms of a level: the two sides of each have
  related images. -/
  def Sound : Prop := ∀ {A B : Ty S} {t u : Free.Hom S A B}, Free.Axioms.Ax t u →
    (F.apply t.val t.property).val ≈ (F.apply u.val u.property).val

  /-- Related terms have related images: by induction on the relation, each
  axiom closed by the law of the same name in the codomain. -/
  theorem apply_congr (hF : F.Sound) {t u : Free S} (h : Free.Rel t u) :
      ∀ {A B : Ty S} (ht : t.Typing A B) (hu : u.Typing A B),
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
    | tensor_congr h h' ih ih' =>
      intro _ _ ht hu
      obtain ⟨hf, hg, -, -⟩ := ht.tensor_inv
      rw [apply_tensor hf hg ht, apply_tensor (h.typing_iff.1 hf) (h'.typing_iff.1 hg) hu]
      exact tensor_congr (ih hf _) (ih' hg _)
    | id_comp hf =>
      intro _ _ ht hu
      obtain ⟨rfl, rfl⟩ := hf.unique hu
      rw [apply_comp (.id _) hu ht]
      refine Setoid.trans ?_ (ExtrinsicCategory.id_comp _)
      exact ExtrinsicCategory.comp_congr (equiv_of_eq (apply_id _ _)) (Setoid.refl _)
    | comp_id hf =>
      intro _ _ ht hu
      obtain ⟨rfl, rfl⟩ := hf.unique hu
      rw [apply_comp hu (.id _) ht]
      refine Setoid.trans ?_ (ExtrinsicCategory.comp_id _)
      exact ExtrinsicCategory.comp_congr (Setoid.refl _) (equiv_of_eq (apply_id _ _))
    | assoc f g h =>
      intro _ _ ht hu
      obtain ⟨hfg, hh⟩ := ht.comp_inv
      obtain ⟨hf, hg⟩ := hfg.comp_inv
      rw [apply_comp hfg hh ht, apply_comp hf hg hfg, apply_comp hf (.comp hg hh) hu,
        apply_comp hg hh]
      exact ExtrinsicCategory.assoc _ _ _
    | tensor_id A B =>
      intro _ _ ht hu
      rw [apply_tensor (.id A) (.id B) ht, apply_id _ hu, id_val_congr (map_mul F.ob A B)]
      refine Setoid.trans ?_ (tensor_id _ _)
      exact tensor_congr (equiv_of_eq (apply_id _ _)) (equiv_of_eq (apply_id _ _))
    | tensor_comp hf hg hh hk =>
      intro _ _ ht hu
      rw [apply_tensor (.comp hf hg) (.comp hh hk) ht, apply_comp hf hg, apply_comp hh hk,
        apply_val hu (.comp (.tensor hf hh) (.tensor hg hk)),
        apply_comp (.tensor hf hh) (.tensor hg hk), apply_tensor' hf hh, apply_tensor' hg hk,
        comp_cast_val]
      exact tensor_comp _ _ _ _
    | tensor_assoc f g h =>
      intro _ _ ht hu
      obtain ⟨hfg, hh, -, -⟩ := ht.tensor_inv
      obtain ⟨hf, hg, -, -⟩ := hfg.tensor_inv
      rw [apply_val ht (.tensor (.tensor hf hg) hh), apply_tensor (.tensor hf hg) hh,
        apply_tensor' hf hg, tensor_cast_left_val,
        apply_val hu (.tensor hf (.tensor hg hh)), apply_tensor hf (.tensor hg hh),
        apply_tensor' hg hh, tensor_cast_right_val]
      exact tensor_assoc _ _ _
    | one_tensor f =>
      intro _ _ ht hu
      rw [apply_tensor (.id 1) hu ht]
      refine Setoid.trans ?_ (one_tensor _)
      rw [← id_tensor_val_congr (map_one F.ob)]
      exact tensor_congr (equiv_of_eq (apply_id _ _)) (Setoid.refl _)
    | tensor_one f =>
      intro _ _ ht hu
      rw [apply_tensor hu (.id 1) ht]
      refine Setoid.trans ?_ (tensor_one _)
      rw [← tensor_id_val_congr _ (map_one F.ob)]
      exact tensor_congr (Setoid.refl _) (equiv_of_eq (apply_id _ _))
    | @ax _ _ t u h =>
      intro _ _ ht hu
      rw [apply_val ht t.property, apply_val hu u.property]
      exact hF h

  variable (F)

  /-- A functor of DisCoPy that respects the axioms of the level is a functor
  from its free category. -/
  def toExtrinsicFunctor (hF : F.Sound) : ExtrinsicFunctor (Free S) Ar' where
    obj := F.ob
    map f := F.apply f.val f.property
    map_congr h := apply_congr hF h _ _
    map_id X := equiv_of_eq (apply_id X (.id X))
    map_comp f g := by
      rw [show ExtrinsicCategory.comp f g = ⟨.comp f.val g.val, .comp f.property g.property⟩
        from rfl, apply_comp f.property g.property]
      exact Setoid.refl _

  /-- The functor of a functor of DisCoPy preserves the tensor. -/
  theorem map_tensor (hF : F.Sound) {A B C D : Ty S} (f : Hom (Free S) A B)
      (g : Hom (Free S) C D) :
      ((F.toExtrinsicFunctor hF).map (tensor f g)).val =
        (tensor ((F.toExtrinsicFunctor hF).map f) ((F.toExtrinsicFunctor hF).map g)).val :=
    apply_tensor f.property g.property (.tensor f.property g.property)

end Functor

end DisCoLean.Monoidal
