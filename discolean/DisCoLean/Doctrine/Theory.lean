import DisCoLean.Mathlib
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Functor
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Monoidal
import DisCoLean.ABC.MonoidalCategory
import DisCoLean.ABC.PremonoidalCategory

/-!
# The theory of a doctrine

A doctrine presents the free categories of a kind, e.g. the free monoidal
categories, and the kind is a class of `discopy.abc`. A `Theory` is that
class as the doctrine uses it: the structure of the objects, e.g. a monoid,
what it is for raw arrows over them to be one, e.g. an
`ExtrinsicMonoidalCategory`, what a functor of them preserves beyond
identities and composition, e.g. the tensor, and that each is an instance of
the class of `discopy.abc` it stands for, e.g. `ABC.MonoidalCategory`.

A level whose class `discopy.lean` does not compile yet, e.g.
`abc.SymmetricCategory`, takes the theory of its nearest compiled ancestor,
e.g. `Theory.monoidal`, and states the structure it adds, e.g. the swaps, as
generators and axioms.

## Main definitions

* `Theory`: a class of categories presented by raw arrows.
* `Theory.Functor`: a functor of them, i.e. an `ExtrinsicFunctor` that
  preserves the structure.
* `Theory.category`, `Theory.premonoidal`, `Theory.monoidal`:
  `abc.Category`, `abc.PremonoidalCategory` and `abc.MonoidalCategory`.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- The identity functor of a category presented by raw arrows. -/
@[reducible] def identity (Ob Ar : Type) [ExtrinsicCategory Ob Ar] : ExtrinsicFunctor Ar Ar where
  obj := id
  map := id
  map_congr := id
  map_id _ := Setoid.refl _
  map_comp _ _ := Setoid.refl _

/-- A class of categories presented by raw arrows, e.g. those of
`abc.MonoidalCategory`: the structure of the objects, the structure a category
of the class adds to a category on raw arrows over them, what a functor
preserves, and the class of `discopy.abc` each one is an instance of.

The structure is a mixin over the category, as in Mathlib: a data structure
has one category, e.g. `cat.Arrow` on its layers, and the theory adds e.g. a
tensor to it, so that there is one typing and one relation to speak of. -/
structure Theory where
  /-- The structure of the objects, e.g. a monoid. -/
  Obj : Type → Type
  /-- The structure a category of the class adds to a category on raw
  arrows `Ar` over objects with the structure `o`, e.g. a tensor. -/
  Struct {Ob : Type} (o : Obj Ob) (Ar : Type) [ExtrinsicCategory Ob Ar] : Type
  /-- What a functor of the class preserves beyond identities and
  composition, e.g. the tensor. -/
  Preserves {Ob Ar Ob' Ar' : Type} {o : Obj Ob} {o' : Obj Ob'} [ExtrinsicCategory Ob Ar]
    [ExtrinsicCategory Ob' Ar'] (s : Struct o Ar) (s' : Struct o' Ar') :
    ExtrinsicFunctor Ar Ar' → Prop
  /-- The identity preserves the structure. -/
  preserves_id {Ob Ar : Type} {o : Obj Ob} [ExtrinsicCategory Ob Ar] (s : Struct o Ar) :
    Preserves s s (identity Ob Ar)
  /-- The class of `discopy.abc` that a category of the class is an instance
  of, e.g. `ABC.MonoidalCategory`. -/
  ABC {Ob : Type} {o : Obj Ob} {Ar : Type} [ExtrinsicCategory Ob Ar] : Struct o Ar → Type
  /-- Every category of the class is an instance of its class of
  `discopy.abc`. -/
  toABC {Ob : Type} {o : Obj Ob} {Ar : Type} [ExtrinsicCategory Ob Ar] (s : Struct o Ar) : ABC s

/-- The tensor of a strict premonoidal category, over a category presented by
raw arrows: `ExtrinsicPremonoidalCategory` as a mixin. -/
class PremonoidalStructure (Ob Ar : Type) [Monoid Ob] [ExtrinsicCategory Ob Ar] where
  /-- The tensor of typed arrows. -/
  tensor {A B C D : Ob} : Hom Ar A B → Hom Ar C D → Hom Ar (A * C) (B * D)
  tensor_congr {A B C D : Ob} {f f' : Hom Ar A B} {g g' : Hom Ar C D} :
    f ≈ f' → g ≈ g' → tensor f g ≈ tensor f' g'
  tensor_id (A B : Ob) :
    tensor (ExtrinsicCategory.id A) (ExtrinsicCategory.id B) ≈ ExtrinsicCategory.id (A * B)
  left_whiskering (X : Ob) {A B C : Ob} (f : Hom Ar A B) (g : Hom Ar B C) :
    tensor (ExtrinsicCategory.id X) (ExtrinsicCategory.comp f g) ≈
      ExtrinsicCategory.comp (tensor (ExtrinsicCategory.id X) f) (tensor (ExtrinsicCategory.id X) g)
  right_whiskering {A B C : Ob} (f : Hom Ar A B) (g : Hom Ar B C) (X : Ob) :
    tensor (ExtrinsicCategory.comp f g) (ExtrinsicCategory.id X) ≈
      ExtrinsicCategory.comp (tensor f (ExtrinsicCategory.id X)) (tensor g (ExtrinsicCategory.id X))
  tensor_whiskering {A B C D : Ob} (f : Hom Ar A B) (g : Hom Ar C D) :
    tensor f g ≈
      ExtrinsicCategory.comp (tensor f (ExtrinsicCategory.id C)) (tensor (ExtrinsicCategory.id B) g)
  tensor_assoc {A B C D E F : Ob} (f : Hom Ar A B) (g : Hom Ar C D) (h : Hom Ar E F) :
    (tensor (tensor f g) h).val ≈ (tensor f (tensor g h)).val
  one_tensor {A B : Ob} (f : Hom Ar A B) : (tensor (ExtrinsicCategory.id 1) f).val ≈ f.val
  tensor_one {A B : Ob} (f : Hom Ar A B) : (tensor f (ExtrinsicCategory.id 1)).val ≈ f.val

/-- The tensor of a strict monoidal category: a premonoidal one with the
interchange law, `ExtrinsicMonoidalCategory` as a mixin. -/
class MonoidalStructure (Ob Ar : Type) [Monoid Ob] [ExtrinsicCategory Ob Ar] extends
    PremonoidalStructure Ob Ar where
  tensor_comp {A B C A' B' C' : Ob} (f : Hom Ar A B) (g : Hom Ar B C)
      (h : Hom Ar A' B') (k : Hom Ar B' C') :
    tensor (ExtrinsicCategory.comp f g) (ExtrinsicCategory.comp h k) ≈
      ExtrinsicCategory.comp (tensor f h) (tensor g k)

namespace PremonoidalStructure

  variable {Ob Ar : Type} [Monoid Ob]

  /-- The tensor of an extrinsic premonoidal category, over its category. -/
  @[reducible] def of [C : ExtrinsicPremonoidalCategory Ob Ar] :
      @PremonoidalStructure Ob Ar _ C.toExtrinsicCategory where
    tensor := ExtrinsicPremonoidalCategory.tensor
    tensor_congr := ExtrinsicPremonoidalCategory.tensor_congr
    tensor_id := ExtrinsicPremonoidalCategory.tensor_id
    left_whiskering := ExtrinsicPremonoidalCategory.left_whiskering
    right_whiskering := ExtrinsicPremonoidalCategory.right_whiskering
    tensor_whiskering := ExtrinsicPremonoidalCategory.tensor_whiskering
    tensor_assoc := ExtrinsicPremonoidalCategory.tensor_assoc
    one_tensor := ExtrinsicPremonoidalCategory.one_tensor
    tensor_one := ExtrinsicPremonoidalCategory.tensor_one

  /-- A category with a tensor is an extrinsic premonoidal category. -/
  @[reducible] def toPremonoidal [ExtrinsicCategory Ob Ar] [M : PremonoidalStructure Ob Ar] :
      ExtrinsicPremonoidalCategory Ob Ar :=
    { ‹ExtrinsicCategory Ob Ar› with
      tensor := M.tensor
      tensor_congr := M.tensor_congr
      tensor_id := M.tensor_id
      left_whiskering := M.left_whiskering
      right_whiskering := M.right_whiskering
      tensor_whiskering := M.tensor_whiskering
      tensor_assoc := M.tensor_assoc
      one_tensor := M.one_tensor
      tensor_one := M.tensor_one }

end PremonoidalStructure

namespace MonoidalStructure

  variable {Ob Ar : Type} [Monoid Ob]

  /-- The tensor of an extrinsic monoidal category, over its category. -/
  @[reducible] def of [C : ExtrinsicMonoidalCategory Ob Ar] :
      @MonoidalStructure Ob Ar _ C.toExtrinsicCategory where
    toPremonoidalStructure := PremonoidalStructure.of
    tensor_comp := ExtrinsicMonoidalCategory.tensor_comp

  /-- A category with a tensor is an extrinsic monoidal category. -/
  @[reducible] def toMonoidal [ExtrinsicCategory Ob Ar] [M : MonoidalStructure Ob Ar] :
      ExtrinsicMonoidalCategory Ob Ar :=
    { PremonoidalStructure.toPremonoidal (M := M.toPremonoidalStructure) with
      tensor_comp := M.tensor_comp }

end MonoidalStructure

namespace Theory

  variable (T : Theory)

  /-- A functor of the class: an `ExtrinsicFunctor` that preserves its
  structure. -/
  structure Functor {Ob Ar Ob' Ar' : Type} {o : T.Obj Ob} {o' : T.Obj Ob'}
      [ExtrinsicCategory Ob Ar] [ExtrinsicCategory Ob' Ar'] (s : T.Struct o Ar)
      (s' : T.Struct o' Ar') where
    /-- The functor of categories. -/
    toExtrinsicFunctor : ExtrinsicFunctor Ar Ar'
    /-- It preserves the structure of the class. -/
    preserves : T.Preserves s s' toExtrinsicFunctor

  /-- The identity functor of a category of the class. -/
  @[reducible] def Functor.id {Ob Ar : Type} {o : T.Obj Ob} [ExtrinsicCategory Ob Ar]
      (s : T.Struct o Ar) : T.Functor s s :=
    ⟨identity Ob Ar, T.preserves_id s⟩

  /-! ### `abc.Category` -/

  /-- `abc.Category` from an extrinsic category: the same operations, its
  laws those of the extrinsic category. -/
  @[reducible] def categoryABC {Ob Ar : Type} (C : ExtrinsicCategory Ob Ar) : ABC.Category Ob Ar :=
    letI := C
    { Typing := ExtrinsicQuiver.Typing
      r := Setoid.r
      iseqv := Setoid.iseqv
      id := ExtrinsicCategory.id
      comp := ExtrinsicCategory.comp
      unitality := fun f => ⟨ExtrinsicCategory.id_comp f, Setoid.symm (ExtrinsicCategory.comp_id f)⟩
      associativity := ExtrinsicCategory.assoc
      comp_congruence := ExtrinsicCategory.comp_congr }

  /-- `abc.Category`: plain objects, and no structure beyond composition. -/
  def category : Theory where
    Obj _ := Unit
    Struct := fun _ _ _ => Unit
    Preserves := fun _ _ _ => True
    preserves_id := fun _ => trivial
    ABC := fun {Ob _ Ar} [_] _ => ABC.Category Ob Ar
    toABC := fun _ => categoryABC inferInstance

  /-! ### `abc.MonoidalCategory` -/

  /-- The types of a monoidal category with one colour, as a coloured monoid
  of `discopy.abc`: those of `ColouredMonoid.ofMonoid`, compared on the nose. -/
  theorem onTheNose (Ob : Type) [Monoid Ob] :
      @ABC.OnTheNose Ob (ABC.ColouredMonoid.ofMonoid Ob).toSetoid :=
    @ABC.OnTheNose.mk Ob (ABC.ColouredMonoid.ofMonoid Ob).toSetoid id

  /-- `abc.PremonoidalCategory` from an extrinsic strict premonoidal
  category, with one colour: the same operations, whiskering the tensor with
  an identity on either side, and its laws those of the extrinsic category. -/
  @[reducible] def premonoidalABC {Ob Ar : Type} [Monoid Ob] [ExtrinsicCategory Ob Ar]
      [PremonoidalStructure Ob Ar] :
      @ABC.PremonoidalCategory Unit Ob Ar (ABC.ColouredMonoid.ofMonoid Ob) (onTheNose Ob) :=
    letI := PremonoidalStructure.toPremonoidal (Ob := Ob) (Ar := Ar)
    letI := ABC.ColouredMonoid.ofMonoid Ob
    letI := onTheNose Ob
    { Typing := ExtrinsicQuiver.Typing
      r := Setoid.r
      iseqv := Setoid.iseqv
      id := ExtrinsicCategory.id
      comp := ExtrinsicCategory.comp
      unitality := fun f => ⟨ExtrinsicCategory.id_comp f, Setoid.symm (ExtrinsicCategory.comp_id f)⟩
      associativity := ExtrinsicCategory.assoc
      comp_congruence := ExtrinsicCategory.comp_congr
      tensor := fun f g => ExtrinsicPremonoidalCategory.tensor f g
      tensor_unitality := fun X Y => ExtrinsicPremonoidalCategory.tensor_id X.val Y.val
      tensor_associativity := ExtrinsicPremonoidalCategory.tensor_assoc
      tensor_unit := fun f => ⟨ExtrinsicPremonoidalCategory.one_tensor f,
        Setoid.symm (ExtrinsicPremonoidalCategory.tensor_one f)⟩
      whiskerLeft := fun f X => ExtrinsicPremonoidalCategory.tensor (ExtrinsicCategory.id X.val) f
      whiskerRight := fun f X => ExtrinsicPremonoidalCategory.tensor f (ExtrinsicCategory.id X.val)
      left_whiskering := fun X _ _ _ f g => ExtrinsicPremonoidalCategory.left_whiskering X.val f g
      right_whiskering := fun X f g => ExtrinsicPremonoidalCategory.right_whiskering f g X.val
      whisker_associativity := fun X _ _ Y f =>
        ExtrinsicPremonoidalCategory.tensor_assoc (ExtrinsicCategory.id X.val) f
          (ExtrinsicCategory.id Y.val)
      whisker_composition := fun X Y _ _ f =>
        Setoid.trans
          (Setoid.symm (ExtrinsicPremonoidalCategory.tensor_assoc (ExtrinsicCategory.id X.val)
            (ExtrinsicCategory.id Y.val) f))
          (ExtrinsicPremonoidalCategory.tensor_congr
            (ExtrinsicPremonoidalCategory.tensor_id X.val Y.val) (Setoid.refl f))
      right_whisker_composition := fun X Y f =>
        Setoid.trans
          (ExtrinsicPremonoidalCategory.tensor_assoc f (ExtrinsicCategory.id X.val)
            (ExtrinsicCategory.id Y.val))
          (ExtrinsicPremonoidalCategory.tensor_congr (Setoid.refl f)
            (ExtrinsicPremonoidalCategory.tensor_id X.val Y.val))
      whisker_unitality := fun X A Y =>
        Setoid.trans
          (ExtrinsicPremonoidalCategory.tensor_congr
            (ExtrinsicPremonoidalCategory.tensor_id X.val A.val) (Setoid.refl _))
          (ExtrinsicPremonoidalCategory.tensor_id (X.val * A.val) Y.val)
      whisker_unit := fun f => ⟨ExtrinsicPremonoidalCategory.one_tensor f,
        Setoid.symm (ExtrinsicPremonoidalCategory.tensor_one f)⟩
      whiskerLeft_congruence := fun hf =>
        ExtrinsicPremonoidalCategory.tensor_congr (Setoid.refl _) hf
      whiskerRight_congruence := fun hf =>
        ExtrinsicPremonoidalCategory.tensor_congr hf (Setoid.refl _)
      object_composition := fun _ _ => Setoid.refl _
      left_whisker_is_tensor := fun _ _ _ _ => Setoid.refl _
      right_whisker_is_tensor := fun _ _ => Setoid.refl _
      tensor_whiskering := ExtrinsicPremonoidalCategory.tensor_whiskering
      tensor_congruence := ExtrinsicPremonoidalCategory.tensor_congr }

  /-- `abc.MonoidalCategory` from an extrinsic strict monoidal category: the
  premonoidal category, and the interchange law. -/
  @[reducible] def monoidalABC {Ob Ar : Type} [Monoid Ob] [ExtrinsicCategory Ob Ar]
      [M : MonoidalStructure Ob Ar] :
      @ABC.MonoidalCategory Unit Ob Ar (ABC.ColouredMonoid.ofMonoid Ob) (onTheNose Ob) :=
    letI := MonoidalStructure.toMonoidal (Ob := Ob) (Ar := Ar)
    letI := ABC.ColouredMonoid.ofMonoid Ob
    letI := onTheNose Ob
    { premonoidalABC (Ob := Ob) (Ar := Ar) with
      bifunctoriality := fun f g h k =>
        Setoid.symm (ExtrinsicMonoidalCategory.tensor_comp f h g k) }

  /-- A functor of premonoidal categories preserves the tensor: of objects on
  the nose and of arrows up to the relation. -/
  def PremonoidalPreserves {Ob Ar Ob' Ar' : Type} [Monoid Ob] [Monoid Ob']
      [ExtrinsicCategory Ob Ar] [ExtrinsicCategory Ob' Ar'] [PremonoidalStructure Ob Ar]
      [PremonoidalStructure Ob' Ar'] (F : ExtrinsicFunctor Ar Ar') : Prop :=
    F.obj 1 = 1 ∧ (∀ A B : Ob, F.obj (A * B) = F.obj A * F.obj B) ∧
      ∀ {A B C D : Ob} (f : Hom Ar A B) (g : Hom Ar C D),
        (F.map (PremonoidalStructure.tensor f g)).val ≈
          (PremonoidalStructure.tensor (F.map f) (F.map g)).val

  /-- `abc.PremonoidalCategory` with one colour: a monoid of types, and the
  strict premonoidal categories presented on it. -/
  def premonoidal : Theory where
    Obj := Monoid
    Struct := fun {Ob} o Ar [_] => @PremonoidalStructure Ob Ar o _
    Preserves := fun {_ _ _ _ o o'} [_] [_] s s' F => @PremonoidalPreserves _ _ _ _ o o' _ _ s s' F
    preserves_id := fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => Setoid.refl _⟩
    ABC := fun {Ob o Ar} [_] _ =>
      @ABC.PremonoidalCategory Unit Ob Ar (@ABC.ColouredMonoid.ofMonoid Ob o) (@onTheNose Ob o)
    toABC := fun {_ o _} [_] s => @premonoidalABC _ _ o _ s

  /-- `abc.MonoidalCategory` with one colour: the premonoidal categories with
  the interchange law, whose functors preserve the tensor alike. -/
  def monoidal : Theory where
    Obj := Monoid
    Struct := fun {Ob} o Ar [_] => @MonoidalStructure Ob Ar o _
    Preserves := fun {_ _ _ _ o o'} [_] [_] s s' F =>
      @PremonoidalPreserves _ _ _ _ o o' _ _ s.toPremonoidalStructure s'.toPremonoidalStructure F
    preserves_id := fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => Setoid.refl _⟩
    ABC := fun {Ob o Ar} [_] _ =>
      @ABC.MonoidalCategory Unit Ob Ar (@ABC.ColouredMonoid.ofMonoid Ob o) (@onTheNose Ob o)
    toABC := fun {_ o _} [_] s => @monoidalABC _ _ o _ s

end Theory

end DisCoLean.Doctrine
