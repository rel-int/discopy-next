import DisCoLean.ABC
import DisCoLean.Monoidal.Staircase.Functor

/-!
# Staircases are an `ABC.PremonoidalCategory`

`DisCoLean.ABC.PremonoidalCategory` is the theory of `monoidal.Diagram` on
the nose: the laws of `abc.MonoidalCategory` but bifunctoriality, which the
Python declares broken for `==`. `toABC` makes a strict premonoidal category,
e.g. the staircases of `Staircase.Diagram`, a structure of it with `=` as
its relation, the tensor of two morphisms the first one first. Its objects
are a monoid, i.e. a `ColouredMonoid` with one colour.
-/

universe u v

namespace DisCoLean.Monoidal.StrictPremonoidal

variable (C : StrictPremonoidal)

theorem tensorHom_eq (f g : C.Hom) : C.tensorHom f g
    = C.comp (C.whiskerRight f (C.dom g)) (C.whiskerLeft (C.cod f) g) := rfl

theorem composable_tensorHom (f g : C.Hom) :
    C.cod (C.whiskerRight f (C.dom g)) = C.dom (C.whiskerLeft (C.cod f) g) := by
  rw [C.cod_whiskerRight, C.dom_whiskerLeft]

theorem dom_tensorHom (f g : C.Hom) :
    C.dom (C.tensorHom f g) = C.tensor (C.dom f) (C.dom g) := by
  rw [tensorHom, C.dom_comp _ _ (C.composable_tensorHom f g), C.dom_whiskerRight]

theorem cod_tensorHom (f g : C.Hom) :
    C.cod (C.tensorHom f g) = C.tensor (C.cod f) (C.cod g) := by
  rw [tensorHom, C.cod_comp _ _ (C.composable_tensorHom f g), C.cod_whiskerLeft]

theorem id_tensorHom (X : C.Ob) (f : C.Hom) :
    C.tensorHom (C.id X) f = C.whiskerLeft X f := by
  have h := C.id_comp (C.whiskerLeft X f)
  rw [C.dom_whiskerLeft] at h
  rw [tensorHom, C.id_whiskerRight, C.cod_id, h]

theorem tensorHom_id (f : C.Hom) (X : C.Ob) :
    C.tensorHom f (C.id X) = C.whiskerRight f X := by
  have h := C.comp_id (C.whiskerRight f X)
  rw [C.cod_whiskerRight] at h
  rw [tensorHom, C.whiskerLeft_id, C.dom_id, h]

theorem tensorHom_assoc (f g h : C.Hom) :
    C.tensorHom (C.tensorHom f g) h = C.tensorHom f (C.tensorHom g h) := by
  have first : C.cod (C.whiskerRight f (C.tensor (C.dom g) (C.dom h)))
      = C.dom (C.whiskerLeft (C.cod f) (C.whiskerRight g (C.dom h))) := by
    rw [C.cod_whiskerRight, C.dom_whiskerLeft, C.dom_whiskerRight]
  have second : C.cod (C.whiskerLeft (C.cod f) (C.whiskerRight g (C.dom h)))
      = C.dom (C.whiskerLeft (C.cod f) (C.whiskerLeft (C.cod g) h)) := by
    rw [C.cod_whiskerLeft, C.dom_whiskerLeft, C.cod_whiskerRight, C.dom_whiskerLeft]
  rw [C.tensorHom_eq (C.tensorHom f g) h, cod_tensorHom, C.tensorHom_eq f g,
    C.comp_whiskerRight _ _ _ (C.composable_tensorHom f g), ← C.whiskerRight_tensor,
    C.whisker_assoc, C.tensor_whiskerLeft, C.tensorHom_eq f (C.tensorHom g h), dom_tensorHom,
    C.tensorHom_eq g h, C.whiskerLeft_comp _ _ _ (C.composable_tensorHom g h),
    C.assoc _ _ _ first second]

/-- The objects of a strict premonoidal category are a monoid, compared
with `=`. -/
instance colouredMonoid : DisCoLean.ABC.ColouredMonoid Unit C.Ob where
  Typing _ _ _ := True
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  id _ := ⟨C.unit, trivial⟩
  comp X Y := ⟨C.tensor X.val Y.val, trivial⟩
  tensor X Y := ⟨C.tensor X.val Y.val, trivial⟩
  unitality X := ⟨C.unit_tensor X.val, (C.tensor_unit X.val).symm⟩
  associativity X Y Z := C.tensor_assoc X.val Y.val Z.val
  comp_congruence := @fun _ _ _ _ _ _ _ hX hY => congrArg₂ C.tensor hX hY
  then_is_tensor _ _ := rfl
  tensor_congruence := @fun _ _ _ _ _ _ _ hX hY => congrArg₂ C.tensor hX hY

instance onTheNose : DisCoLean.ABC.OnTheNose C.Ob := ⟨id⟩

/-- A strict premonoidal category as an `abc.PremonoidalCategory` with `=` as
its relation: its whiskering is that of the `abc.Precategory` on its objects,
and the tensor of morphisms is `f ⋉ dom g` then `cod f ⋊ g`. -/
@[reducible] def toABC : DisCoLean.ABC.PremonoidalCategory Unit C.Ob C.Hom where
  Typing f A B := C.dom f = A ∧ C.cod f = B
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  id X := ⟨C.id X, C.dom_id X, C.cod_id X⟩
  comp f g := ⟨C.comp f.val g.val,
    (C.dom_comp _ _ (f.property.2.trans g.property.1.symm)).trans f.property.1,
    (C.cod_comp _ _ (f.property.2.trans g.property.1.symm)).trans g.property.2⟩
  tensor f g := ⟨C.tensorHom f.val g.val,
    (C.dom_tensorHom _ _).trans (congrArg₂ C.tensor f.property.1 g.property.1),
    (C.cod_tensorHom _ _).trans (congrArg₂ C.tensor f.property.2 g.property.2)⟩
  unitality := @fun A B f => by
    change C.comp (C.id A) f.val = f.val ∧ f.val = C.comp f.val (C.id B)
    have dom : C.dom f.val = A := f.property.1
    have cod : C.cod f.val = B := f.property.2
    exact ⟨by simpa only [dom] using C.id_comp f.val,
      by simpa only [cod] using (C.comp_id f.val).symm⟩
  associativity f g h :=
    C.assoc f.val g.val h.val (f.property.2.trans g.property.1.symm)
      (g.property.2.trans h.property.1.symm)
  comp_congruence := @fun _ _ _ _ _ _ _ hf hg => congrArg₂ C.comp hf hg
  tensor_unitality X Y := (C.id_tensorHom X.val (C.id Y.val)).trans (C.whiskerLeft_id X.val Y.val)
  tensor_associativity f g h := C.tensorHom_assoc f.val g.val h.val
  tensor_unit f := ⟨(C.id_tensorHom _ f.val).trans (C.unit_whiskerLeft f.val),
    ((C.tensorHom_id f.val _).trans (C.whiskerRight_unit f.val)).symm⟩
  whiskerLeft f X := ⟨C.whiskerLeft X.val f.val,
    (C.dom_whiskerLeft _ _).trans (congrArg (C.tensor X.val) f.property.1),
    (C.cod_whiskerLeft _ _).trans (congrArg (C.tensor X.val) f.property.2)⟩
  whiskerRight f X := ⟨C.whiskerRight f.val X.val,
    (C.dom_whiskerRight _ _).trans (congrArg (C.tensor · X.val) f.property.1),
    (C.cod_whiskerRight _ _).trans (congrArg (C.tensor · X.val) f.property.2)⟩
  left_whiskering X _ _ _ f g :=
    C.whiskerLeft_comp X.val f.val g.val (f.property.2.trans g.property.1.symm)
  right_whiskering X f g :=
    C.comp_whiskerRight f.val g.val X.val (f.property.2.trans g.property.1.symm)
  whisker_associativity X _ _ Y f := C.whisker_assoc X.val f.val Y.val
  whisker_composition X Y _ _ f := (C.tensor_whiskerLeft X.val Y.val f.val).symm
  right_whisker_composition X Y f := (C.whiskerRight_tensor f.val X.val Y.val).symm
  whisker_unitality X A Y := by
    show C.whiskerRight (C.whiskerLeft X.val (C.id A.val)) Y.val
      = C.id (C.tensor (C.tensor X.val A.val) Y.val)
    rw [C.whiskerLeft_id, C.id_whiskerRight]
  whisker_unit f := ⟨C.unit_whiskerLeft f.val, (C.whiskerRight_unit f.val).symm⟩
  whiskerLeft_congruence := @fun _ _ _ X _ _ _ _ hf => congrArg (C.whiskerLeft X.val) hf
  whiskerRight_congruence := @fun _ _ _ _ _ X _ _ hf => congrArg (C.whiskerRight · X.val) hf
  object_composition _ _ := rfl
  left_whisker_is_tensor X _ _ f := (C.id_tensorHom X.val f.val).symm
  right_whisker_is_tensor X f := (C.tensorHom_id f.val X.val).symm
  tensor_whiskering := @fun _ _ _ A B D E f g => by
    show C.tensorHom f.val g.val = C.comp (C.tensorHom f.val (C.id D.val))
      (C.tensorHom (C.id B.val) g.val)
    have cod : C.cod f.val = B.val := f.property.2
    have dom : C.dom g.val = D.val := g.property.1
    simpa only [C.tensorHom_id, C.id_tensorHom, dom, cod] using C.tensorHom_eq f.val g.val
  tensor_congruence := @fun _ _ _ _ _ _ _ _ _ _ _ hf hg => congrArg₂ C.tensorHom hf hg

end DisCoLean.Monoidal.StrictPremonoidal

namespace DisCoLean.Monoidal.Staircase.Diagram

variable (S : Signature) [DecidableEq S.Ob]

/-- Diagram(S) has the laws of `monoidal.Diagram`, those of
`abc.PremonoidalCategory`, on the nose. -/
abbrev monoidal : DisCoLean.ABC.PremonoidalCategory Unit (premonoidal S).Ob (premonoidal S).Hom :=
  (premonoidal S).toABC

end DisCoLean.Monoidal.Staircase.Diagram
