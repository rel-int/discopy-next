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

  /-- The image of a tensor of terms typed as the rule `mix` types them. -/
  theorem apply_tensor' (hf : f.Typing A B) (hg : g.Typing C D) :
      F.apply (.tensor f g) (.tensor hf hg) = (tensor (F.apply f hf) (F.apply g hg)).cast
        (map_mul F.ob A C).symm (map_mul F.ob B D).symm :=
    Subtype.ext (apply_tensor hf hg _)

  variable (F) in
  /-- `Functor.__call__` on a typed term: `apply`, with the typing it takes
  bundled in the term. -/
  def map (t : Free.Hom S A B) : Hom Ar' (F.ob A) (F.ob B) := F.apply t.val t.property

  @[simp] theorem map_id (A : Ty S) : F.map (Free.Hom.id A) = ExtrinsicCategory.id (F.ob A) :=
    Subtype.ext (apply_id A _)

  @[simp] theorem map_box (b : S.Box) : F.map (Free.Hom.box b) = F.ar b :=
    Subtype.ext (apply_box b _)

  @[simp] theorem map_comp (f : Free.Hom S A B) (g : Free.Hom S B C) :
      F.map (f.comp g) = ExtrinsicCategory.comp (F.map f) (F.map g) :=
    apply_comp f.property g.property _

  /-- The image of a tensor is the tensor of the images, retyped along
  `map_mul`: the functor is a morphism of monoids on the types. -/
  @[simp] theorem map_tensor (f : Free.Hom S A B) (g : Free.Hom S C D) :
      F.map (f.tensor g) = (tensor (F.map f) (F.map g)).cast
        (map_mul F.ob A C).symm (map_mul F.ob B D).symm :=
    apply_tensor' f.property g.property

  @[simp] theorem map_cast {A' B' : Ty S} (f : Free.Hom S A B) (hA : A = A') (hB : B = B') :
      F.map (f.cast hA hB) = (F.map f).cast (congrArg F.ob hA) (congrArg F.ob hB) := by
    subst hA hB
    rfl

  /-- `monoidal` has no axiom of its own for a functor to respect. -/
  theorem sound_none (F : Functor S Ar') :
      ∀ {A B : Ty S} {t u : Free.Hom S A B}, Free.Axioms.Ax (self := Free.Axioms.none) t u →
        F.map t ≈ F.map u :=
    fun h => h.elim

  variable [Free.Axioms S]

  variable (F) in
  /-- A functor respects the axioms of a level: the two sides of each have
  related images. -/
  def Sound : Prop := ∀ {A B : Ty S} {t u : Free.Hom S A B}, Free.Axioms.Ax t u →
    F.map t ≈ F.map u

  /-- Related terms have related images: by induction on the relation between
  typed terms, each axiom closed by the law of the same name in the codomain. -/
  theorem map_congr (hF : F.Sound) {t u : Free.Hom S A B} (h : t ≈ u) : F.map t ≈ F.map u := by
    induction h using Free.Rel.hom_induction with
    | refl => exact Setoid.refl _
    | symm _ ih => exact Setoid.symm ih
    | trans _ _ ih ih' => exact Setoid.trans ih ih'
    | comp_congr _ _ ih ih' =>
      rw [map_comp, map_comp]
      exact ExtrinsicCategory.comp_congr ih ih'
    | tensor_congr _ _ ih ih' =>
      rw [map_tensor, map_tensor]
      exact tensor_congr ih ih'
    | id_comp f =>
      rw [map_comp, map_id]
      exact ExtrinsicCategory.id_comp _
    | comp_id f =>
      rw [map_comp, map_id]
      exact ExtrinsicCategory.comp_id _
    | assoc f g h =>
      simp only [map_comp]
      exact ExtrinsicCategory.assoc _ _ _
    | tensor_id A B =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_id, Hom.cast_val]
      rw [id_val_congr (map_mul F.ob A B)]
      exact tensor_id _ _
    | tensor_comp f g h k =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_comp, Hom.cast_val, comp_cast_val]
      exact tensor_comp _ _ _ _
    | tensor_assoc f g h =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_cast, Hom.cast_val, tensor_cast_left_val, tensor_cast_right_val]
      exact tensor_assoc _ _ _
    | one_tensor f =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_cast, map_id, Hom.cast_val]
      rw [id_tensor_val_congr (map_one F.ob)]
      exact one_tensor _
    | tensor_one f =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_cast, map_id, Hom.cast_val]
      rw [tensor_id_val_congr _ (map_one F.ob)]
      exact tensor_one _
    | ax h => exact hF h

  variable (F)

  /-- A functor of DisCoPy that respects the axioms of the level is a functor
  from its free category. -/
  def toExtrinsicFunctor (hF : F.Sound) : ExtrinsicFunctor (Free S) Ar' where
    obj := F.ob
    map := F.map
    map_congr := map_congr hF
    map_id X := equiv_of_eq (map_id X)
    map_comp f g := equiv_of_eq (map_comp f g)

end Functor

end DisCoLean.Monoidal
