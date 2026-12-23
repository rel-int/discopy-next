import DisCoLean.Graphical.Compact.Int
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The language of compact closed categories

The object terms with duals, the morphism terms over a right autonomous
signature, and the equations that follow from the axioms of compact closed
categories, after P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), Sections 4.1 and 4.8: a compact closed category is
a right autonomous symmetric monoidal category.

* `Compact.Term S X Y`, the terms, with every associator and unitor written out;
* `Compact.Follows f g`, the equation `f = g` follows from the axioms;
* `Compact.Follows.eval`, such an equation holds in each compact closed category,
  i.e. each `SymmetricCategory` that is a `LeftRigidCategory`;
* `Compact.Free S`, the terms up to the axioms, itself a compact closed category.

The survey's right dual `A*` of `A` has `η : I ⟶ A* ⊗ A` and `ε : A ⊗ A* ⟶ I`. This
is what Mathlib calls the left dual, `ᘁA`. In a symmetric monoidal category either
one gives the other.
-/

namespace DisCoLean.Graphical.Compact

open CategoryTheory MonoidalCategory

universe u v u' v'

/-- The object terms with duals on a type of object variables. -/
inductive Obj (α : Type u) : Type u
  | of (a : α)
  | unit
  | tensor (X Y : Obj α)
  | dual (X : Obj α)

/-- The object that an object term names, given one for each variable. -/
def Obj.eval {α : Type u} {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [LeftRigidCategory D]
    (F : α → D) : Obj α → D
  | .of a => F a
  | .unit => 𝟙_ D
  | .tensor X Y => X.eval F ⊗ Y.eval F
  | .dual X => ᘁ(X.eval F)

/-- A right autonomous signature: object variables, and morphism variables between
object terms with duals. -/
structure Signature where
  /-- The object variables. -/
  Ob : Type u
  /-- The morphism variables, drawn as boxes. -/
  Box : Type v
  /-- The inputs of a box. -/
  dom : Box → Obj Ob
  /-- The outputs of a box. -/
  cod : Box → Obj Ob

/-- The morphism terms in the language of compact closed categories. -/
inductive Term (S : Signature.{u, v}) : Obj S.Ob → Obj S.Ob → Type (max u v)
  | id (X : Obj S.Ob) : Term S X X
  | comp {X Y Z : Obj S.Ob} (f : Term S X Y) (g : Term S Y Z) : Term S X Z
  | tensor {X Y X' Y' : Obj S.Ob} (f : Term S X Y) (g : Term S X' Y') :
      Term S (.tensor X X') (.tensor Y Y')
  | assoc (X Y Z : Obj S.Ob) : Term S (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | assocInv (X Y Z : Obj S.Ob) : Term S (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
  | leftUnitor (X : Obj S.Ob) : Term S (.tensor .unit X) X
  | leftUnitorInv (X : Obj S.Ob) : Term S X (.tensor .unit X)
  | rightUnitor (X : Obj S.Ob) : Term S (.tensor X .unit) X
  | rightUnitorInv (X : Obj S.Ob) : Term S X (.tensor X .unit)
  | braid (X Y : Obj S.Ob) : Term S (.tensor X Y) (.tensor Y X)
  | unit (X : Obj S.Ob) : Term S .unit (.tensor (.dual X) X)
  | counit (X : Obj S.Ob) : Term S (.tensor X (.dual X)) .unit
  | box (b : S.Box) : Term S (S.dom b) (S.cod b)

/-- The equation `f = g` follows from the axioms of compact closed categories. -/
inductive Follows {S : Signature.{u, v}} : {X Y : Obj S.Ob} → Term S X Y → Term S X Y → Prop
  -- equational reasoning
  | refl {X Y} (f : Term S X Y) : Follows f f
  | symm {X Y} {f g : Term S X Y} : Follows f g → Follows g f
  | trans {X Y} {f g h : Term S X Y} : Follows f g → Follows g h → Follows f h
  | comp {X Y Z} {f f' : Term S X Y} {g g' : Term S Y Z} :
      Follows f f' → Follows g g' → Follows (.comp f g) (.comp f' g')
  | tensor {X Y X' Y'} {f f' : Term S X Y} {g g' : Term S X' Y'} :
      Follows f f' → Follows g g' → Follows (.tensor f g) (.tensor f' g')
  -- categories
  | id_comp {X Y} (f : Term S X Y) : Follows (.comp (.id X) f) f
  | comp_id {X Y} (f : Term S X Y) : Follows (.comp f (.id Y)) f
  | comp_assoc {W X Y Z} (f : Term S W X) (g : Term S X Y) (h : Term S Y Z) :
      Follows (.comp (.comp f g) h) (.comp f (.comp g h))
  -- monoidal categories
  | tensor_id (X Y) : Follows (.tensor (.id X) (.id Y)) (.id (.tensor X Y))
  | tensor_comp {X Y Z X' Y' Z'} (f : Term S X Y) (g : Term S Y Z) (f' : Term S X' Y')
      (g' : Term S Y' Z') :
      Follows (.comp (.tensor f f') (.tensor g g')) (.tensor (.comp f g) (.comp f' g'))
  | assoc_inv (X Y Z) : Follows (.comp (.assoc X Y Z) (.assocInv X Y Z)) (.id _)
  | inv_assoc (X Y Z) : Follows (.comp (.assocInv X Y Z) (.assoc X Y Z)) (.id _)
  | leftUnitor_inv (X) : Follows (.comp (.leftUnitor X) (.leftUnitorInv X)) (.id _)
  | inv_leftUnitor (X) : Follows (.comp (.leftUnitorInv X) (.leftUnitor X)) (.id _)
  | rightUnitor_inv (X) : Follows (.comp (.rightUnitor X) (.rightUnitorInv X)) (.id _)
  | inv_rightUnitor (X) : Follows (.comp (.rightUnitorInv X) (.rightUnitor X)) (.id _)
  | assoc_natural {X Y X' Y' X'' Y''} (f : Term S X Y) (g : Term S X' Y') (h : Term S X'' Y'') :
      Follows (.comp (.tensor (.tensor f g) h) (.assoc Y Y' Y''))
        (.comp (.assoc X X' X'') (.tensor f (.tensor g h)))
  | leftUnitor_natural {X Y} (f : Term S X Y) :
      Follows (.comp (.tensor (.id .unit) f) (.leftUnitor Y)) (.comp (.leftUnitor X) f)
  | rightUnitor_natural {X Y} (f : Term S X Y) :
      Follows (.comp (.tensor f (.id .unit)) (.rightUnitor Y)) (.comp (.rightUnitor X) f)
  | pentagon (W X Y Z) :
      Follows (.comp (.tensor (.assoc W X Y) (.id Z))
          (.comp (.assoc W (.tensor X Y) Z) (.tensor (.id W) (.assoc X Y Z))))
        (.comp (.assoc (.tensor W X) Y Z) (.assoc W X (.tensor Y Z)))
  | triangle (X Y) :
      Follows (.comp (.assoc X .unit Y) (.tensor (.id X) (.leftUnitor Y)))
        (.tensor (.rightUnitor X) (.id Y))
  -- symmetric monoidal categories
  | braid_natural {X Y X' Y'} (f : Term S X Y) (g : Term S X' Y') :
      Follows (.comp (.tensor f g) (.braid Y Y')) (.comp (.braid X X') (.tensor g f))
  | braid_braid (X Y) : Follows (.comp (.braid X Y) (.braid Y X)) (.id _)
  | hexagon (X Y Z) :
      Follows (.comp (.assoc X Y Z) (.comp (.braid X (.tensor Y Z)) (.assoc Y Z X)))
        (.comp (.tensor (.braid X Y) (.id Z))
          (.comp (.assoc Y X Z) (.tensor (.id Y) (.braid X Z))))
  | hexagon_inv (X Y Z) :
      Follows (.comp (.assocInv X Y Z) (.comp (.braid (.tensor X Y) Z) (.assocInv Z X Y)))
        (.comp (.tensor (.id X) (.braid Y Z))
          (.comp (.assocInv X Z Y) (.tensor (.braid X Z) (.id Y))))
  -- duals
  | unit_counit (X) :
      Follows (.comp (.tensor (.id X) (.unit X))
          (.comp (.assocInv X (.dual X) X) (.tensor (.counit X) (.id X))))
        (.comp (.rightUnitor X) (.leftUnitorInv X))
  | counit_unit (X) :
      Follows (.comp (.tensor (.unit X) (.id (.dual X)))
          (.comp (.assoc (.dual X) X (.dual X)) (.tensor (.id (.dual X)) (.counit X))))
        (.comp (.leftUnitor (.dual X)) (.rightUnitorInv (.dual X)))

section Eval

  variable {S : Signature.{u, v}} {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] [LeftRigidCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

  /-- The morphism that a term names, given an object for each object variable and a
  morphism for each box. -/
  def Term.eval : {X Y : Obj S.Ob} → Term S X Y → (X.eval F ⟶ Y.eval F)
    | _, _, .id X => 𝟙 (X.eval F)
    | _, _, .comp f g => f.eval ≫ g.eval
    | _, _, .tensor f g => f.eval ⊗ₘ g.eval
    | _, _, .assoc X Y Z => (α_ (X.eval F) (Y.eval F) (Z.eval F)).hom
    | _, _, .assocInv X Y Z => (α_ (X.eval F) (Y.eval F) (Z.eval F)).inv
    | _, _, .leftUnitor X => (λ_ (X.eval F)).hom
    | _, _, .leftUnitorInv X => (λ_ (X.eval F)).inv
    | _, _, .rightUnitor X => (ρ_ (X.eval F)).hom
    | _, _, .rightUnitorInv X => (ρ_ (X.eval F)).inv
    | _, _, .braid X Y => (β_ (X.eval F) (Y.eval F)).hom
    | _, _, .unit X => η_ (ᘁ(X.eval F)) (X.eval F)
    | _, _, .counit X => ε_ (ᘁ(X.eval F)) (X.eval F)
    | _, _, .box b => G b

  /-- An equation that follows from the axioms holds in every compact closed category. -/
  theorem Follows.eval {X Y : Obj S.Ob} {f g : Term S X Y} (h : Follows f g) :
      f.eval F G = g.eval F G := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
    | tensor _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
    | id_comp => exact Category.id_comp _
    | comp_id => exact Category.comp_id _
    | comp_assoc => exact Category.assoc _ _ _
    | tensor_id => exact id_tensorHom_id _ _
    | tensor_comp => exact tensorHom_comp_tensorHom _ _ _ _
    | assoc_inv => exact Iso.hom_inv_id _
    | inv_assoc => exact Iso.inv_hom_id _
    | leftUnitor_inv => exact Iso.hom_inv_id _
    | inv_leftUnitor => exact Iso.inv_hom_id _
    | rightUnitor_inv => exact Iso.hom_inv_id _
    | inv_rightUnitor => exact Iso.inv_hom_id _
    | assoc_natural => exact associator_naturality _ _ _
    | leftUnitor_natural => exact (congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
    | rightUnitor_natural => exact (congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
    | pentagon =>
      exact (congrArg₂ (fun a b => a ≫ _ ≫ b) (tensorHom_id _ _) (id_tensorHom _ _)).trans (MonoidalCategory.pentagon _ _ _ _)
    | triangle =>
      exact (congrArg (_ ≫ ·) (id_tensorHom _ _)).trans ((MonoidalCategory.triangle _ _).trans (tensorHom_id _ _).symm)
    | braid_natural => exact BraidedCategory.braiding_naturality _ _
    | braid_braid => exact SymmetricCategory.symmetry _ _
    | hexagon =>
      exact (BraidedCategory.hexagon_forward _ _ _).trans
        (congrArg₂ (fun a b => a ≫ _ ≫ b) (tensorHom_id _ _) (id_tensorHom _ _)).symm
    | hexagon_inv =>
      exact (BraidedCategory.hexagon_reverse _ _ _).trans
        (congrArg₂ (fun a b => a ≫ _ ≫ b) (id_tensorHom _ _) (tensorHom_id _ _)).symm
    | unit_counit =>
      exact (congrArg₂ (fun a b => a ≫ _ ≫ b) (id_tensorHom _ _) (tensorHom_id _ _)).trans
        (ExactPairing.coevaluation_evaluation _ _)
    | counit_unit =>
      exact (congrArg₂ (fun a b => a ≫ _ ≫ b) (tensorHom_id _ _) (id_tensorHom _ _)).trans
        (ExactPairing.evaluation_coevaluation _ _)

end Eval

/-! ### The free compact closed category -/

/-- The object terms, as the objects of the free compact closed category. -/
def Free (S : Signature.{u, v}) : Type u := Obj S.Ob

namespace Free

  variable {S : Signature.{u, v}}

  /-- Terms up to the axioms. -/
  instance setoid (X Y : Obj S.Ob) : Setoid (Term S X Y) := ⟨Follows, .refl, .symm, .trans⟩

  instance : Category (Free S) where
    Hom X Y := Quotient (setoid (S := S) X Y)
    id X := ⟦.id X⟧
    comp := Quotient.map₂ .comp fun _ _ h _ _ h' => .comp h h'
    id_comp := by rintro _ _ ⟨f⟩; exact Quotient.sound (.id_comp f)
    comp_id := by rintro _ _ ⟨f⟩; exact Quotient.sound (.comp_id f)
    assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (.comp_assoc f g h)

  /-- The object of an object term. -/
  abbrev ob (X : Obj S.Ob) : Free S := X

  /-- The morphism of a term. -/
  def of {X Y : Obj S.Ob} (f : Term S X Y) : ob X ⟶ ob Y := ⟦f⟧

  theorem of_eq {X Y : Obj S.Ob} {f g : Term S X Y} : of f = of g ↔ Follows f g :=
    ⟨Quotient.exact, fun h => Quotient.sound h⟩

  instance : MonoidalCategoryStruct (Free S) where
    tensorObj := Obj.tensor
    tensorUnit := Obj.unit
    tensorHom := Quotient.map₂ .tensor fun _ _ h _ _ h' => .tensor h h'
    whiskerLeft X _ _ := Quotient.map (.tensor (.id X)) fun _ _ h => .tensor (.refl _) h
    whiskerRight f Y := Quotient.map (fun f => .tensor f (.id Y)) (fun _ _ h => .tensor h (.refl _)) f
    associator X Y Z := ⟨of (.assoc X Y Z), of (.assocInv X Y Z),
      Quotient.sound (.assoc_inv X Y Z), Quotient.sound (.inv_assoc X Y Z)⟩
    leftUnitor X := ⟨of (.leftUnitor X), of (.leftUnitorInv X),
      Quotient.sound (.leftUnitor_inv X), Quotient.sound (.inv_leftUnitor X)⟩
    rightUnitor X := ⟨of (.rightUnitor X), of (.rightUnitorInv X),
      Quotient.sound (.rightUnitor_inv X), Quotient.sound (.inv_rightUnitor X)⟩

  instance : MonoidalCategory (Free S) := .ofTensorHom
    (id_tensorHom_id := fun X Y => Quotient.sound (.tensor_id X Y))
    (id_tensorHom := by rintro _ _ _ ⟨f⟩; rfl)
    (tensorHom_id := by rintro _ _ ⟨f⟩ _; rfl)
    (tensorHom_comp_tensorHom := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨f'⟩ ⟨g⟩ ⟨g'⟩; exact Quotient.sound (.tensor_comp f g f' g'))
    (associator_naturality := by
      rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (.assoc_natural f g h))
    (leftUnitor_naturality := by rintro _ _ ⟨f⟩; exact Quotient.sound (.leftUnitor_natural f))
    (rightUnitor_naturality := by rintro _ _ ⟨f⟩; exact Quotient.sound (.rightUnitor_natural f))
    (pentagon := fun W X Y Z => Quotient.sound (.pentagon W X Y Z))
    (triangle := fun X Y => Quotient.sound (.triangle X Y))

  instance : SymmetricCategory (Free S) where
    braiding X Y := ⟨of (.braid X Y), of (.braid Y X),
      Quotient.sound (.braid_braid X Y), Quotient.sound (.braid_braid Y X)⟩
    braiding_naturality_right := by
      rintro X _ _ ⟨f⟩; exact Quotient.sound (.braid_natural (.id X) f)
    braiding_naturality_left := by
      rintro _ _ ⟨f⟩ Z; exact Quotient.sound (.braid_natural f (.id Z))
    hexagon_forward X Y Z := Quotient.sound (.hexagon X Y Z)
    hexagon_reverse X Y Z := Quotient.sound (.hexagon_inv X Y Z)
    symmetry X Y := Quotient.sound (.braid_braid X Y)

  /-- The dual of an object term, with its unit and counit. -/
  instance (X : Free S) : HasLeftDual X where
    leftDual := Obj.dual X
    exact :=
      { coevaluation' := of (.unit X)
        evaluation' := of (.counit X)
        coevaluation_evaluation' := Quotient.sound (.unit_counit X)
        evaluation_coevaluation' := Quotient.sound (.counit_unit X) }

  instance : LeftRigidCategory (Free S) where

end Free

end DisCoLean.Graphical.Compact
