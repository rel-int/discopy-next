import DisCoLean.Mathlib
import DisCoLean.Mathlib.CategoryTheory.Monoidal.Free.Strictification
import DisCoLean.Monoidal.Doctrine

/-!
# Diagrams and the free monoidal category of Mathlib

`monoidal.Diagram` is a `MonoidalCategory` of `discopy.abc` up to
interchange, hence presents a strict monoidal category of Mathlib,
`Extrinsic.Cat (Diagram S (Ty S))`. The free monoidal category on a
signature in the style of Mathlib, `FreeMonoidalCategory.On (Formal.V S)`, has
formal objects, e.g. `(x ⊗ y) ⊗ z` and `x ⊗ (y ⊗ z)` are different and
isomorphic, and its morphisms are a quotient. The free category of a level,
`Formal S`, is its quotient by the axioms of the level in any context: for
`monoidal`, which has none, it is the free monoidal category itself.

Coherence is that `Formal S` is equivalent to diagrams, for any level, i.e.
any `Free.Axioms S`. It factors through the strict terms of `Monoidal.Free`:

    Cat (Free S) ──ofFree──▶ Formal S ──eval──▶ Cat (Diagram S (Ty S))

The composite is `Monoidal.eval`, an equivalence by `Monoidal.free`, and
`ofFree` is one by strictification, so `eval` is one.

## Main definitions

* `Formal.lift`: the formal morphism of a typed term, `Functor.__call__` into
  the strictification `On.Strict` of the free monoidal category.
* `Formal S`: the free category of a level, in the style of Mathlib.
* `Formal.ofFree`: the functor from the terms of the level.
* `Functor.toFormal`: the universal property of `Formal S`, i.e. a functor of
  DisCoPy that respects the axioms of the level is a functor from it.
* `Formal.eval`: the functor to diagrams that sends a box to itself.

## Main statements

* `Functor.formal_map_lift`: on the lift of a term, the functor of the
  universal property is `Functor.__call__`.
* `Formal.exists_lift`: every formal morphism is the lift of a term, up to
  the morphisms of structure `can`.
* `Formal.strictification`: `ofFree` is an equivalence of categories. It is
  Mac Lane's strictification, *Categories for the Working Mathematician*,
  XI.3, of the free monoidal category on generators, up to any axioms.
* `Formal.coherence`: `eval` is an equivalence of categories. For `monoidal`
  it is the theorem of Joyal and Street, *The geometry of tensor calculus I*
  (1991), Theorem 1.2, for planar diagrams up to interchange.
-/

namespace DisCoLean.Monoidal

open CategoryTheory (ExtrinsicCategory ExtrinsicMonoidalCategory FreeMonoidalCategory eqToHom
  eqToIso eqToHom_trans eqToHom_trans_assoc eqToHom_refl Category.assoc Category.id_comp
  Category.comp_id)
open CategoryTheory.Extrinsic (Hom Cat)
open CategoryTheory.FreeMonoidalCategory (On projectObj ty word word_ty)
open scoped CategoryTheory CategoryTheory.MonoidalCategory

variable {S : Signature}

namespace Diagram

  variable [DecidableEq S.Ob]

  attribute [local instance] Free.Axioms.none

  variable {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P] [Congruence S P]

  /-- `monoidal.Diagram` is a `MonoidalCategory` of `discopy.abc` up to the
  steps of its level: the laws of a premonoidal category hold on the nose and
  `bifunctoriality` is the interchange law. Its whiskering, that of the
  `Precategory` on its types, is `MonoidalCategory.whisker`: the tensor with
  an identity on either side. -/
  instance monoidalCategory : ABC.MonoidalCategory Unit (Ty S) (Diagram S P) where
    Typing := CategoryTheory.ExtrinsicQuiver.Typing
    r := Setoid.r
    iseqv := Setoid.iseqv
    id := ExtrinsicCategory.id
    comp := ExtrinsicCategory.comp
    unitality f := ⟨ExtrinsicCategory.id_comp f, Setoid.symm (ExtrinsicCategory.comp_id f)⟩
    associativity := ExtrinsicCategory.assoc
    comp_congruence := ExtrinsicCategory.comp_congr
    tensor f g := ExtrinsicMonoidalCategory.tensor f g
    tensor_unitality X Y := ExtrinsicMonoidalCategory.tensor_id X.val Y.val
    tensor_associativity := ExtrinsicMonoidalCategory.tensor_assoc
    tensor_unit f := ⟨ExtrinsicMonoidalCategory.one_tensor f,
      Setoid.symm (ExtrinsicMonoidalCategory.tensor_one f)⟩
    whiskerLeft f X := ExtrinsicMonoidalCategory.tensor (ExtrinsicCategory.id X.val) f
    whiskerRight f X := ExtrinsicMonoidalCategory.tensor f (ExtrinsicCategory.id X.val)
    left_whiskering X _ _ _ f g :=
      Setoid.trans (ExtrinsicMonoidalCategory.tensor_congr
          (Setoid.symm (ExtrinsicCategory.id_comp (ExtrinsicCategory.id X.val))) (Setoid.refl _))
        (ExtrinsicMonoidalCategory.tensor_comp _ _ f g)
    right_whiskering X f g :=
      Setoid.trans (ExtrinsicMonoidalCategory.tensor_congr (Setoid.refl _)
          (Setoid.symm (ExtrinsicCategory.id_comp (ExtrinsicCategory.id X.val))))
        (ExtrinsicMonoidalCategory.tensor_comp f g _ _)
    whisker_associativity X _ _ Y f :=
      ExtrinsicMonoidalCategory.tensor_assoc (ExtrinsicCategory.id X.val) f
        (ExtrinsicCategory.id Y.val)
    whisker_composition X Y _ _ f :=
      Setoid.trans
        (Setoid.symm (ExtrinsicMonoidalCategory.tensor_assoc (ExtrinsicCategory.id X.val)
          (ExtrinsicCategory.id Y.val) f))
        (ExtrinsicMonoidalCategory.tensor_congr
          (ExtrinsicMonoidalCategory.tensor_id X.val Y.val) (Setoid.refl f))
    right_whisker_composition X Y f :=
      Setoid.trans
        (ExtrinsicMonoidalCategory.tensor_assoc f (ExtrinsicCategory.id X.val)
          (ExtrinsicCategory.id Y.val))
        (ExtrinsicMonoidalCategory.tensor_congr (Setoid.refl f)
          (ExtrinsicMonoidalCategory.tensor_id X.val Y.val))
    whisker_unitality X A Y :=
      Setoid.trans
        (ExtrinsicMonoidalCategory.tensor_congr
          (ExtrinsicMonoidalCategory.tensor_id X.val A.val) (Setoid.refl _))
        (ExtrinsicMonoidalCategory.tensor_id (X.val * A.val) Y.val)
    whisker_unit f := ⟨ExtrinsicMonoidalCategory.one_tensor f,
      Setoid.symm (ExtrinsicMonoidalCategory.tensor_one f)⟩
    whiskerLeft_congruence hf := ExtrinsicMonoidalCategory.tensor_congr (Setoid.refl _) hf
    whiskerRight_congruence hf := ExtrinsicMonoidalCategory.tensor_congr hf (Setoid.refl _)
    object_composition _ _ := Setoid.refl _
    left_whisker_is_tensor _ _ _ _ := Setoid.refl _
    right_whisker_is_tensor _ _ := Setoid.refl _
    tensor_whiskering f g :=
      Setoid.trans (ExtrinsicMonoidalCategory.tensor_congr
          (Setoid.symm (ExtrinsicCategory.comp_id f)) (Setoid.symm (ExtrinsicCategory.id_comp g)))
        (ExtrinsicMonoidalCategory.tensor_comp f _ _ g)
    tensor_congruence := ExtrinsicMonoidalCategory.tensor_congr
    bifunctoriality f g h k := Setoid.symm (ExtrinsicMonoidalCategory.tensor_comp f h g k)

end Diagram

namespace Formal

  open CategoryTheory.FreeMonoidalCategory.On (can)

  /-- The generating morphisms of a signature: a box, between the formal
  objects of its domain and its codomain. -/
  inductive V (S : Signature) : FreeMonoidalCategory S.Ob → FreeMonoidalCategory S.Ob → Type
    | box (b : S.Box) : V S (ty (S.dom b)) (ty (S.cod b))

  /-! ### Lifting a term to a formal morphism -/

  /-- The functor of DisCoPy to the strictification of the free monoidal
  category on the signature: a box goes to its generator. -/
  def liftFunctor (S : Signature) : Functor S (On.Strict (V S)) where
    ob := MonoidHom.id _
    ar b := On.Strict.homMk (On.of (.box b))

  /-- The formal morphism of a typed term, between the formal objects of its
  types: `Functor.__call__` inserts a `can` around each tensor. -/
  def lift {A B : Ty S} (t : Free.Hom S A B) : (⟨ty A⟩ : On (V S)) ⟶ ⟨ty B⟩ :=
    On.Strict.homOf ((liftFunctor S).map t)

  section lift

    variable {A B C D A' B' : Ty S}

    theorem lift_id (A : Ty S) : lift (Free.Hom.id A) = 𝟙 _ :=
      (congrArg On.Strict.homOf (Functor.map_id A)).trans (On.Strict.homOf_homMk _)

    theorem lift_box (b : S.Box) : lift (Free.Hom.box b) = On.of (.box b) :=
      (congrArg On.Strict.homOf (Functor.map_box b)).trans (On.Strict.homOf_homMk _)

    theorem lift_comp (f : Free.Hom S A B) (g : Free.Hom S B C) :
        lift (f.comp g) = lift f ≫ lift g :=
      (congrArg On.Strict.homOf (Functor.map_comp f g)).trans (On.Strict.homOf_homMk _)

    theorem lift_tensor (f : Free.Hom S A B) (g : Free.Hom S C D) :
        lift (f.tensor g) =
          can (X := ⟨ty (A * C)⟩) (Y := (⟨ty A⟩ : On (V S)) ⊗ ⟨ty C⟩) (by simp) ≫
          (lift f ⊗ₘ lift g) ≫
            can (X := (⟨ty B⟩ : On (V S)) ⊗ ⟨ty D⟩) (Y := ⟨ty (B * D)⟩) (by simp) :=
      (congrArg On.Strict.homOf (Functor.map_tensor f g)).trans (On.Strict.homOf_homMk _)

    /-- Retyping a term conjugates its lift by `can`. -/
    theorem lift_cast (f : Free.Hom S A B) (hA : A = A') (hB : B = B') :
        lift (f.cast hA hB) = can (by rw [hA]) ≫ lift f ≫ can (by rw [hB]) := by
      subst hA hB
      simp [lift, Free.Hom.cast]

  end lift

  /-! ### The free category of a level -/

  /-- The axioms of a level, on formal morphisms: the lifts of their two
  sides. -/
  inductive Ax (S : Signature) [Free.Axioms S] : HomRel (On (V S))
    | mk {A B : Ty S} {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u) :
        Ax S (lift t) (lift u)

  /-- The relation of a level on formal morphisms: its axioms, in any
  context. -/
  abbrev rel (S : Signature) [Free.Axioms S] : HomRel (On (V S)) :=
    CategoryTheory.HomRel.WhiskerClosure (Ax S)

  variable [Free.Axioms S]

  /-- `liftFunctor`, into the strictification up to the axioms of the level:
  the same raw arrows and operations, with a coarser relation. -/
  def liftFunctorQuotient (S : Signature) [Free.Axioms S] :
      @Functor S (On.Strict (V S)) _ _ (On.Strict.quotient (rel S)) :=
    @Functor.mk S (On.Strict (V S)) _ _ (On.Strict.quotient (rel S)) (MonoidHom.id _)
      fun b => On.Strict.homMk (On.of (.box b))

  /-- The image of a term does not depend on the relation, by induction on
  the typed term. -/
  theorem liftFunctorQuotient_map {A B : Ty S} (t : Free.Hom S A B) :
      @Functor.map S _ _ _ (On.Strict.quotient (rel S)) (liftFunctorQuotient S) A B t =
        (liftFunctor S).map t := by
    induction t using Free.Hom.induction with
    | id A => rfl
    | box b => rfl
    | comp f g ihf ihg =>
      rw [@Functor.map_comp S _ _ _ (On.Strict.quotient (rel S)), ihf, ihg, Functor.map_comp]
      rfl
    | tensor f g ihf ihg =>
      rw [@Functor.map_tensor S _ _ _ (On.Strict.quotient (rel S)), ihf, ihg, Functor.map_tensor]
      rfl

  /-- The functor respects the axioms of the level, which are relations of
  its free category by definition. -/
  theorem liftFunctorQuotient_sound :
      @Functor.Sound S _ _ _ (On.Strict.quotient (rel S)) (liftFunctorQuotient S) _ :=
    fun {A B t u} h => by
      rw [liftFunctorQuotient_map, liftFunctorQuotient_map]
      exact On.Strict.toQuotient_eq_iff.2 (CategoryTheory.Quotient.sound _ (.of (.mk h)))

  /-- Related terms have the same lift in the free category of the level:
  `Functor.map_congr`, into the strictification up to the axioms. -/
  theorem lift_congr {A B : Ty S} {t u : Free.Hom S A B} (h : t ≈ u) :
      (CategoryTheory.Quotient.functor (rel S)).map (lift t) =
        (CategoryTheory.Quotient.functor (rel S)).map (lift u) := by
    have e := @Functor.map_congr S _ _ _ (On.Strict.quotient (rel S)) (liftFunctorQuotient S)
      A B _ liftFunctorQuotient_sound t u h
    rw [liftFunctorQuotient_map, liftFunctorQuotient_map] at e
    exact On.Strict.toQuotient_eq_iff.1 e

end Formal

/-- The free category of a level, in the style of Mathlib: the free monoidal
category on the signature, with formal objects, up to the axioms of the
level in any context. For `monoidal`, which has no axiom of its own, it is
the free monoidal category on the signature. -/
abbrev Formal (S : Signature) [Free.Axioms S] : Type :=
  CategoryTheory.Quotient (Formal.rel S)

namespace Formal

  open CategoryTheory.FreeMonoidalCategory.On (can)

  variable [Free.Axioms S]

  /-- It is a monoidal category of Mathlib. -/
  example : CategoryTheory.MonoidalCategory (Formal S) := inferInstance

  /-- The free monoidal category on the signature, up to the axioms of the
  level. -/
  abbrev of (S : Signature) [Free.Axioms S] : On (V S) ⥤ Formal S :=
    CategoryTheory.Quotient.functor (rel S)

  /-- The functor from the terms of the level: a type goes to its formal
  object and a term to its lift. -/
  def ofFree (S : Signature) [Free.Axioms S] : Cat (Free S) ⥤ Formal S where
    obj A := ⟨⟨ty A.as⟩⟩
    map {A B} := _root_.Quotient.lift
      (fun f : Free.Hom S A.as B.as => (of S).map (lift f)) fun _ _ h => lift_congr h
    map_id A := (congrArg (of S).map (lift_id A.as)).trans ((of S).map_id _)
    map_comp := by
      rintro A B C ⟨f⟩ ⟨g⟩
      exact (congrArg (of S).map (lift_comp f g)).trans ((of S).map_comp _ _)

  @[simp] theorem ofFree_map_homMk {A B : Ty S} (f : Hom (Free S) A B) :
      (ofFree S).map (Cat.homMk f) = (of S).map (lift f) := rfl

end Formal

/-! ### The universal property of the free category of a level

A functor of DisCoPy sends a wire to an object and a box to an arrow, so it
extends to the free monoidal category on the signature by `On.project`, and
to the free category of the level when it respects its axioms. On the lift of
a term it is `Functor.__call__`. -/

namespace Functor

  open CategoryTheory.FreeMonoidalCategory.On (can)
  open Formal (V lift)

  universe v u

  variable {Ob' : Type u} {Ar' : Type v} [Monoid Ob'] [ExtrinsicMonoidalCategory Ob' Ar']
    (F : Functor S Ar')

  /-- The image of a wire. -/
  abbrev wire (x : S.Ob) : Cat Ar' := ⟨F.ob (FreeMonoid.of x)⟩

  /-- The formal object of a type is sent to the image of that type. -/
  theorem projectObj_ty (A : Ty S) : projectObj F.wire (ty A) = ⟨F.ob A⟩ := by
    induction A using FreeMonoid.inductionOn' with
    | one => exact Cat.ext (map_one F.ob).symm
    | of_mul x A ih =>
      show F.wire x ⊗ projectObj F.wire (ty A) = _
      rw [ih]
      exact Cat.ext (map_mul F.ob _ _).symm

  /-- The image of a generator: that of the box, between the images of the
  formal objects of its types. -/
  def gen : ∀ {X Y : FreeMonoidalCategory S.Ob}, V S X Y →
      (projectObj F.wire X ⟶ projectObj F.wire Y)
    | _, _, .box b => eqToHom (F.projectObj_ty _) ≫
        Cat.homMk (F.ar b) ≫ eqToHom (F.projectObj_ty _).symm

  /-- A functor of DisCoPy, from the free monoidal category on the signature
  by its universal property. -/
  def formal : On (V S) ⥤ Cat Ar' := On.project F.wire F.gen

  /-- It is a monoidal functor. -/
  instance : F.formal.Monoidal := inferInstanceAs (On.project F.wire F.gen).Monoidal

  variable {F} in
  /-- On the lift of a term, the functor from the free monoidal category is
  `Functor.__call__`, up to the equalities of `projectObj_ty`: by induction
  on the typed term. -/
  theorem formal_map_lift {A B : Ty S} (t : Free.Hom S A B) :
      F.formal.map (lift t) ≍ Cat.homMk (F.map t) := by
    induction t using Free.Hom.induction with
    | id X =>
      rw [Formal.lift_id, CategoryTheory.Functor.map_id, map_id]
      exact congr_arg_heq (fun X : Cat Ar' => 𝟙 X) (F.projectObj_ty X)
    | box b =>
      rw [Formal.lift_box, map_box]
      exact (CategoryTheory.conj_eqToHom_iff_heq _ _ (F.projectObj_ty _) (F.projectObj_ty _)).1 rfl
    | @comp A B C f g ihf ihg =>
      rw [Formal.lift_comp, CategoryTheory.Functor.map_comp, map_comp]
      exact CategoryTheory.heq_comp (F.projectObj_ty A) (F.projectObj_ty B) (F.projectObj_ty C)
        ihf ihg
    | @tensor A B C D f g ihf ihg =>
      obtain ⟨e, he⟩ : ∃ e, F.formal.map (can (X := ⟨ty (A * C)⟩)
          (Y := (⟨ty A⟩ : On (V S)) ⊗ ⟨ty C⟩) (by simp)) = eqToHom e :=
        On.project_map_can F.wire F.gen (by simp)
      obtain ⟨e', he'⟩ : ∃ e, F.formal.map (can (X := (⟨ty B⟩ : On (V S)) ⊗ ⟨ty D⟩)
          (Y := ⟨ty (B * D)⟩) (by simp)) = eqToHom e :=
        On.project_map_can F.wire F.gen (by simp)
      rw [Formal.lift_tensor, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, map_tensor, he, he']
      refine HEq.trans ?_ (Cat.homMk_cast_heq _ _ _).symm
      refine (CategoryTheory.eqToHom_comp_heq_iff _ _ e).2 ?_
      refine (CategoryTheory.comp_eqToHom_heq_iff _ _ e').2 ?_
      rw [show F.formal.map (lift f ⊗ₘ lift g) = F.formal.map (lift f) ⊗ₘ F.formal.map (lift g)
        from On.project_map_tensorHom _ _ _ _, ← Cat.tensorHom_homMk]
      exact CategoryTheory.MonoidalCategory.heq_tensorHom (F.projectObj_ty A) (F.projectObj_ty C)
        (F.projectObj_ty B) (F.projectObj_ty D) ihf ihg

  variable [Free.Axioms S] {F}

  /-- A functor that respects the axioms of a level sends related formal
  morphisms to the same morphism: an axiom by `formal_map_lift`, in any
  context. -/
  theorem formal_map_congr (hF : F.Sound) {X Y : On (V S)} {f g : X ⟶ Y} (h : Formal.rel S f g) :
      F.formal.map f = F.formal.map g := by
    induction h with
    | of h =>
      obtain @⟨_, _, t, u, h⟩ := h
      refine eq_of_heq ((formal_map_lift t).trans (HEq.trans ?_ (formal_map_lift u).symm))
      exact heq_of_eq (Cat.homMk_eq_iff.2 (hF h))
    | whiskerLeft X _ ih =>
      exact (On.project_map_whiskerLeft _ _ X _).trans
        ((congrArg _ ih).trans (On.project_map_whiskerLeft _ _ X _).symm)
    | whiskerRight Z _ ih =>
      exact (On.project_map_whiskerRight _ _ _ Z).trans
        ((congrArg (· ▷ _) ih).trans (On.project_map_whiskerRight _ _ _ Z).symm)

  variable (F) in
  /-- The universal property of the free category of a level: a functor of
  DisCoPy that respects its axioms is a functor from it. -/
  def toFormal (hF : F.Sound) : Formal S ⥤ Cat Ar' :=
    CategoryTheory.Quotient.lift _ F.formal fun _ _ _ _ h => formal_map_congr hF h

  /-- `Functor.__call__` factors through the free category of the level: on
  the lift of a term, the functor from it is the functor from the terms. -/
  def ofFreeCompToFormal (hF : F.Sound) :
      Formal.ofFree S ⋙ F.toFormal hF ≅ (F.toExtrinsicFunctor hF).toFunctor :=
    CategoryTheory.NatIso.ofComponents (fun A => eqToIso (F.projectObj_ty A.as)) (by
      rintro ⟨A⟩ ⟨B⟩ ⟨f⟩
      exact CategoryTheory.comp_eqToHom_of_heq (F.projectObj_ty A) (F.projectObj_ty B)
        (formal_map_lift f))

end Functor

/-! ### Coherence -/

namespace Formal

  open CategoryTheory.FreeMonoidalCategory.On (can)

  /-- A morphism of structure is the lift of an identity, up to `can`. -/
  theorem exists_lift_can {X Y : On (V S)} (h : word X.as = word Y.as) :
      ∃ t : Free.Hom S (word X.as) (word Y.as), can h = can (by simp) ≫ lift t ≫ can (by simp) :=
    ⟨(Free.Hom.id _).cast rfl h, by rw [lift_cast, lift_id]; simp⟩

  /-- The identity of a formal object is the lift of that of its word, up to
  `can`. -/
  theorem lift_id_conj (X : On (V S)) :
      𝟙 X = can (by simp) ≫ lift (Free.Hom.id (word X.as)) ≫ can (by simp) := by
    rw [lift_id]
    simp

  /-- The tensor of two lifts, up to `can`, is the lift of the tensor. -/
  theorem conj_lift_tensorHom {W X Y Z : On (V S)} (t : Free.Hom S (word W.as) (word Y.as))
      (u : Free.Hom S (word X.as) (word Z.as)) :
      (can (by simp) ≫ lift t ≫ can (by simp)) ⊗ₘ (can (by simp) ≫ lift u ≫ can (by simp)) =
        can (X := W ⊗ X) (Y := ⟨ty (word W.as * word X.as)⟩) (by simp) ≫
          lift (t.tensor u) ≫
            can (X := ⟨ty (word Y.as * word Z.as)⟩) (Y := Y ⊗ Z) (by simp) := by
    rw [lift_tensor, On.conj_tensorHom_conj]
    exact (On.conj_can_conj_can _ _ _ _ _).symm

  /-- Every formal morphism is the lift of a typed term, up to `can`: by
  induction on the morphism. -/
  theorem exists_lift {X Y : On (V S)} (g : X ⟶ Y) :
      ∃ t : Free.Hom S (word X.as) (word Y.as), g = can (by simp) ≫ lift t ≫ can (by simp) := by
    induction g using On.Hom.inductionOn with
    | of f =>
      obtain ⟨b⟩ := f
      exact ⟨(Free.Hom.box b).cast (word_ty _).symm (word_ty _).symm, by
        rw [lift_cast, lift_box]; simp⟩
    | id X => exact ⟨Free.Hom.id _, by rw [lift_id]; simp⟩
    | α_hom X Y Z => rw [On.associator_hom_eq_can]; exact exists_lift_can _
    | α_inv X Y Z => rw [On.associator_inv_eq_can]; exact exists_lift_can _
    | l_hom X => rw [On.leftUnitor_hom_eq_can]; exact exists_lift_can _
    | l_inv X => rw [On.leftUnitor_inv_eq_can]; exact exists_lift_can _
    | ρ_hom X => rw [On.rightUnitor_hom_eq_can]; exact exists_lift_can _
    | ρ_inv X => rw [On.rightUnitor_inv_eq_can]; exact exists_lift_can _
    | comp f g ihf ihg =>
      obtain ⟨t, rfl⟩ := ihf
      obtain ⟨u, rfl⟩ := ihg
      exact ⟨t.comp u, by rw [lift_comp]; simp⟩
    | whiskerLeft X f ih =>
      obtain ⟨t, rfl⟩ := ih
      refine ⟨(Free.Hom.id (word X.as)).tensor t, ?_⟩
      rw [← CategoryTheory.MonoidalCategory.id_tensorHom]
      exact (congrArg (· ⊗ₘ _) (lift_id_conj X)).trans (conj_lift_tensorHom (Free.Hom.id _) t)
    | whiskerRight f Z ih =>
      obtain ⟨t, rfl⟩ := ih
      refine ⟨t.tensor (Free.Hom.id (word Z.as)), ?_⟩
      rw [← CategoryTheory.MonoidalCategory.tensorHom_id]
      exact (congrArg (_ ⊗ₘ ·) (lift_id_conj Z)).trans (conj_lift_tensorHom t (Free.Hom.id _))

  variable [Free.Axioms S]

  /-- Every formal object is isomorphic to that of its word. -/
  instance ofFree_essSurj : (ofFree S).EssSurj where
    mem_essImage Y := ⟨⟨word Y.as.as⟩,
      ⟨(of S).mapIso ⟨can (by simp), can (by simp), by simp, by simp⟩⟩⟩

  /-- Every formal morphism between the formal objects of two types is the
  lift of a term. -/
  instance ofFree_full : (ofFree S).Full where
    map_surjective := by
      rintro ⟨A⟩ ⟨B⟩ x
      obtain ⟨g, rfl⟩ := (of S).map_surjective x
      obtain ⟨t, rfl⟩ := exists_lift g
      exact ⟨Cat.homMk (t.cast (word_ty A) (word_ty B)), by rw [ofFree_map_homMk, lift_cast]⟩

  variable [DecidableEq S.Ob]

  /-- Evaluate a formal morphism as a diagram: the functor from the free
  category of the level that sends a box to itself, by its universal
  property. -/
  def eval (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      Formal S ⥤ Cat (Diagram S (Ty S)) :=
    (evalFunctor S).toFormal evalFunctor_sound

  /-- Evaluating the lift of a term is evaluating the term. -/
  def ofFreeCompEval (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      ofFree S ⋙ eval S ≅ (Monoidal.eval S).toFunctor :=
    Functor.ofFreeCompToFormal evalFunctor_sound

  /-- Terms with the same lift are related: they evaluate to the same
  diagram, and `Monoidal.free` is faithful. -/
  instance ofFree_faithful : (ofFree S).Faithful :=
    haveI := (Monoidal.free S).faithful
    CategoryTheory.Functor.Faithful.of_comp_iso (ofFreeCompEval S)

  /-- **Strictification, for any level**: the terms of the level on types,
  where the tensor is strictly associative and unital, are equivalent to its
  free category on formal objects. -/
  theorem strictification (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      (ofFree S).IsEquivalence where

  /-- **Coherence, for any level**: its free category in the style of Mathlib
  is equivalent to its diagrams up to interchange and its axioms. -/
  theorem coherence (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      (eval S).IsEquivalence :=
    haveI := Monoidal.free S
    haveI := strictification S
    haveI : (ofFree S ⋙ eval S).IsEquivalence :=
      CategoryTheory.Functor.isEquivalence_of_iso (ofFreeCompEval S).symm
    CategoryTheory.Functor.isEquivalence_of_comp_left (ofFree S) (eval S)

end Formal

namespace Level

  open Doctrine

  variable {σ : Type 1} [Level σ]

  attribute [local instance] instAxioms signature decEqOb decEqBox doctrine diagrams

  /-- **Coherence against Mathlib for a level**: `Formal.coherence`. -/
  @[reducible] def formal : Doctrine.Formal σ Theory.monoidal where
    Free S := Formal (toMonoidal S)
    category _ := inferInstance
    eval S _ := Formal.eval (toMonoidal S)
    isEquivalence S _ := Formal.coherence (toMonoidal S)

end Level

end DisCoLean.Monoidal
