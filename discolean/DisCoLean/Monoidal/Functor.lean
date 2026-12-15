import DisCoLean.Monoidal.Free
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Functor

/-!
# Functors: the universal property of the free monoidal category

`monoidal.Functor(ob, ar, cod)` is a morphism of monoids on the types, which
Python gives on the wires, an arrow of the codomain for each box, and for
each bubble a function on its arrows, which Python calls by the `method` of
the bubble. It
extends to the terms of the free monoidal category, by recursion, and related
terms have related images, by induction on the relation, each axiom closed by
the law of the same name in the codomain.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic ExtrinsicPremonoidalCategory

universe v u

variable {S : Signature} {Ob' : Type u} {Ar' : Type v} [Monoid Ob']
  [ExtrinsicPremonoidalCategory Ob' Ar']

/-- `monoidal.Functor(ob, ar, cod)`, into any premonoidal category presented
by raw arrows. -/
structure Functor (S : Signature) (Ar' : Type v) {Ob' : Type u} [Monoid Ob']
    [ExtrinsicPremonoidalCategory Ob' Ar'] where
  ob : Ty S →* Ob'
  ar : (b : S.Box) → Hom Ar' (ob (S.dom b)) (ob (S.cod b))
  /-- The image of a bubble around an arrow, e.g. `cod.curry`. -/
  bubble (b : S.Bubble) : Hom Ar' (ob (S.argDom b)) (ob (S.argCod b)) →
    Hom Ar' (ob (S.bubbleDom b)) (ob (S.bubbleCod b))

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
    | .bubble b f, _, _, h => (F.bubble b (apply f h.bubble_inv.1)).cast
        (congrArg F.ob h.bubble_inv.2.1) (congrArg F.ob h.bubble_inv.2.2)

  variable {F} {A B C D : Ty S}

  variable (F) in
  /-- `Functor.__call__` on a typed term: `apply`, with the typing it takes
  bundled in the term. -/
  def map (t : Free.Hom S A B) : Hom Ar' (F.ob A) (F.ob B) := F.apply t.val t.property

  @[simp] theorem map_id (A : Ty S) : F.map (Free.Hom.id A) = ExtrinsicCategory.id (F.ob A) := by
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

  /-- The image of a tensor is the tensor of the images, retyped along
  `map_mul`: the functor is a morphism of monoids on the types. -/
  @[simp] theorem map_tensor (f : Free.Hom S A B) (g : Free.Hom S C D) :
      F.map (f.tensor g) = (tensor (F.map f) (F.map g)).cast
        (map_mul F.ob A C).symm (map_mul F.ob B D).symm := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    obtain rfl := hf.dom_eq
    obtain rfl := hf.cod_eq
    obtain rfl := hg.dom_eq
    obtain rfl := hg.cod_eq
    rw [map, Free.Hom.tensor, apply]
    rfl

  @[simp] theorem map_bubble (b : S.Bubble) (f : Free.Hom S (S.argDom b) (S.argCod b)) :
      F.map (Free.Hom.bubble b f) = F.bubble b (F.map f) := by
    rw [map, Free.Hom.bubble, apply]
    rfl

  @[simp] theorem map_cast {A' B' : Ty S} (f : Free.Hom S A B) (hA : A = A') (hB : B = B') :
      F.map (f.cast hA hB) = (F.map f).cast (congrArg F.ob hA) (congrArg F.ob hB) := by
    subst hA hB
    rfl

  variable (F) in
  /-- The image of each bubble sends related arrows to related arrows, as
  that of each rule does. -/
  def BubbleCongr : Prop :=
    ∀ (b : S.Bubble) {f g : Hom Ar' (F.ob (S.argDom b)) (F.ob (S.argCod b))},
      f ≈ g → F.bubble b f ≈ F.bubble b g

  omit [ExtrinsicPremonoidalCategory Ob' Ar'] in
  /-- A signature with no bubble has nothing for a functor to respect. -/
  theorem bubbleCongr_of_isEmpty [ExtrinsicPremonoidalCategory Ob' Ar'] [IsEmpty S.Bubble]
      (F : Functor S Ar') : F.BubbleCongr :=
    fun b _ _ _ => (IsEmpty.false b).elim

  variable [Free.Axioms S]

  variable (F) in
  /-- A functor respects the axioms of a level: the congruence of its
  bubbles, the interchange law if the level has it, and its own axioms, the
  two sides of each having related images. -/
  structure Sound : Prop where
    bubble_congr : F.BubbleCongr
    interchange : Free.Axioms.Interchange S → ∀ {A B C A' B' C' : Ty S} (f : Free.Hom S A B)
      (g : Free.Hom S B C) (h : Free.Hom S A' B') (k : Free.Hom S B' C'),
      F.map ((f.comp g).tensor (h.comp k)) ≈ F.map ((f.tensor h).comp (g.tensor k))
    ax {A B : Ty S} {t u : Free.Hom S A B} : Free.Axioms.Ax t u → F.map t ≈ F.map u

  omit [Free.Axioms S] in
  /-- Into a monoidal category a functor has the interchange law: it
  respects the axioms of a level if it respects its own. -/
  theorem Sound.of_ax {Ar' : Type v} [ExtrinsicMonoidalCategory Ob' Ar'] [Free.Axioms S]
      {F : Functor S Ar'} (hb : F.BubbleCongr)
      (h : ∀ {A B : Ty S} {t u : Free.Hom S A B}, Free.Axioms.Ax t u → F.map t ≈ F.map u) :
      F.Sound where
    bubble_congr := hb
    interchange := fun _ {_ _ _ _ _ _} f g h k => by
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_comp, Hom.cast_val, comp_cast_val]
      exact ExtrinsicMonoidalCategory.tensor_comp _ _ _ _
    ax := h

  omit [Free.Axioms S] in
  /-- `monoidal` has no axiom of its own for a functor to respect: one that
  respects its bubbles is sound. -/
  theorem sound_none {Ar' : Type v} [ExtrinsicMonoidalCategory Ob' Ar'] (F : Functor S Ar')
      (hb : F.BubbleCongr) : @Sound S Ob' Ar' _ _ F Free.Axioms.none :=
    @Sound.of_ax _ _ _ _ _ Free.Axioms.none F hb fun h => h.elim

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
    | bubble_congr b _ ih =>
      rw [map_bubble, map_bubble]
      exact hF.bubble_congr b ih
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
    | left_whiskering X f g =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_comp, map_id, Hom.cast_val, comp_cast_val]
      exact left_whiskering _ _ _
    | right_whiskering f g X =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_comp, map_id, Hom.cast_val, comp_cast_val]
      exact right_whiskering _ _ _
    | tensor_whiskering f g =>
      refine Subtype.equiv_iff.2 ?_
      simp only [map_tensor, map_comp, map_id, Hom.cast_val, comp_cast_val]
      exact tensor_whiskering _ _
    | bifunctoriality hi f g h k => exact hF.interchange hi f g h k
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
    | ax h => exact hF.ax h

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
