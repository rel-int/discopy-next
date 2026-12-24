import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tensor products of lists of objects

For a family `o : L → D` of objects of a monoidal category, `listObj o l` is the right-nested
tensor product of the objects `o x` for `x` in the list `l`.  The isomorphism `appIso` compares the
product of a concatenation with the tensor product of the two products, and it is associative and
unital up to the transport along the equalities of lists.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- The right-nested tensor product of the objects `o x`, for `x` in a list. -/
@[reducible]
def listObj : List L → D
  | [] => 𝟙_ D
  | x :: l => o x ⊗ listObj l

/-- Transport of list tensor products along an equality of lists. -/
def castIso {X Y : List L} (h : X = Y) : listObj o X ≅ listObj o Y :=
  eqToIso (congrArg (listObj o) h)

/-- Transport along the trivial equality of lists is the identity isomorphism. -/
@[simp] theorem castIso_refl (X : List L) : castIso o (rfl : X = X) = Iso.refl _ := rfl

/-- Transports along two equalities of lists compose to the transport along their composite. -/
@[simp] theorem castIso_trans {X Y Z : List L} (h : X = Y) (h' : Y = Z) :
    castIso o h ≪≫ castIso o h' = castIso o (h.trans h') := by
  subst h; subst h'; simp

/-- The morphisms of the transports along two equalities of lists compose to that of the transport
along their composite. -/
@[reassoc (attr := simp)]
theorem castIso_hom_trans {X Y Z : List L} (h : X = Y) (h' : Y = Z) :
    (castIso o h).hom ≫ (castIso o h').hom = (castIso o (h.trans h')).hom := by
  subst h; subst h'; simp

/-- The inverse of a transport is the transport along the inverse equality. -/
@[simp] theorem castIso_symm {X Y : List L} (h : X = Y) :
    (castIso o h).symm = castIso o h.symm := by
  subst h; rfl

/-- The inverse morphism of a transport is the morphism of the transport along the inverse equality.
-/
@[simp] theorem castIso_inv {X Y : List L} (h : X = Y) :
    (castIso o h).inv = (castIso o h.symm).hom := by
  subst h; rfl

/-- Transport along an equality of the tails of two lists with the same first entry is a left
whiskering. -/
theorem castIso_cons (x : L) {X Y : List L} (h : X = Y) :
    (castIso o (congrArg (x :: ·) h)).hom = o x ◁ (castIso o h).hom := by
  subst h; simp

/-- The tensor product of a concatenation is the tensor product of the two products. -/
def appIso : (X Y : List L) → (listObj o (X ++ Y) ≅ listObj o X ⊗ listObj o Y)
  | [], _ => (λ_ _).symm
  | x :: X, Y => whiskerLeftIso (o x) (appIso X Y) ≪≫ (α_ _ _ _).symm

/-- For the empty first list, `appIso` is the inverse of the left unitor. -/
@[simp] theorem appIso_nil (Y : List L) : appIso o [] Y = (λ_ _).symm := rfl

/-- The recursion for `appIso`: whisker the comparison for the tail on the left, then reassociate.
-/
@[simp] theorem appIso_cons (x : L) (X Y : List L) :
    appIso o (x :: X) Y = whiskerLeftIso (o x) (appIso o X Y) ≪≫ (α_ _ _ _).symm := rfl

/-- The morphism of `appIso` at the empty first list is the inverse of the left unitor. -/
@[simp] theorem appIso_nil_hom (Y : List L) : (appIso o [] Y).hom = (λ_ _).inv := rfl

/-- The inverse of `appIso` at the empty first list is the left unitor. -/
@[simp] theorem appIso_nil_inv (Y : List L) : (appIso o [] Y).inv = (λ_ _).hom := rfl

/-- The morphism of `appIso` at a list with a first entry: whisker the morphism for the tail, then
reassociate. -/
theorem appIso_cons_hom (x : L) (X Y : List L) :
    (appIso o (x :: X) Y).hom = o x ◁ (appIso o X Y).hom ≫ (α_ _ _ _).inv := rfl

/-- The inverse of `appIso` at a list with a first entry: reassociate, then whisker the inverse for
the tail. -/
theorem appIso_cons_inv (x : L) (X Y : List L) :
    (appIso o (x :: X) Y).inv = (α_ _ _ _).hom ≫ o x ◁ (appIso o X Y).inv := rfl

/-- Associativity of `appIso`. -/
theorem appIso_assoc (X Y Z : List L) :
    (appIso o (X ++ Y) Z).hom ≫ (appIso o X Y).hom ▷ listObj o Z ≫ (α_ _ _ _).hom =
      (castIso o (List.append_assoc X Y Z)).hom ≫ (appIso o X (Y ++ Z)).hom ≫
        listObj o X ◁ (appIso o Y Z).hom := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have h : (castIso o (List.append_assoc (x :: X) Y Z)).hom =
        o x ◁ (castIso o (List.append_assoc X Y Z)).hom :=
      castIso_cons o x (List.append_assoc X Y Z)
    rw [h]
    simp only [List.cons_append, appIso_cons, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      comp_whiskerRight, Category.assoc]
    have ih' := congrArg
      (fun f => o x ◁ f ≫ (α_ (o x) (listObj o X) (listObj o Y ⊗ listObj o Z)).inv) ih
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at ih'
    have e : o x ◁ (castIso o (List.append_assoc X Y Z)).hom ≫
        o x ◁ (appIso o X (Y ++ Z)).hom ≫
          (α_ (o x) (listObj o X) (listObj o (Y ++ Z))).inv ≫
            (o x ⊗ listObj o X) ◁ (appIso o Y Z).hom =
        o x ◁ (castIso o (List.append_assoc X Y Z)).hom ≫ o x ◁ (appIso o X (Y ++ Z)).hom ≫
          o x ◁ listObj o X ◁ (appIso o Y Z).hom ≫
            (α_ (o x) (listObj o X) (listObj o Y ⊗ listObj o Z)).inv := by
      simp
    rw [e, ← ih']
    monoidal

/-- Associativity of `appIso`, solved for the product of `X ++ (Y ++ Z)`. -/
theorem appIso_eq (X Y Z : List L) :
    appIso o X (Y ++ Z) = castIso o (List.append_assoc X Y Z).symm ≪≫ appIso o (X ++ Y) Z ≪≫
      whiskerRightIso (appIso o X Y) (listObj o Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (listObj o X) (appIso o Y Z).symm := by
  ext
  have h := appIso_assoc o X Y Z
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [reassoc_of% h]
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- Right unitality of `appIso`. -/
theorem appIso_nil_right (X : List L) :
    (appIso o X []).hom = (castIso o (List.append_nil X)).hom ≫ (ρ_ _).inv := by
  induction X with
  | nil => simp [unitors_inv_equal]
  | cons x X ih =>
    have h : (castIso o (List.append_nil (x :: X))).hom =
        o x ◁ (castIso o (List.append_nil X)).hom :=
      castIso_cons o x (List.append_nil X)
    rw [h]
    change o x ◁ (appIso o X []).hom ≫ (α_ (o x) (listObj o X) (𝟙_ D)).inv =
      o x ◁ (castIso o (List.append_nil X)).hom ≫ (ρ_ (o x ⊗ listObj o X)).inv
    rw [ih]
    change o x ◁ ((castIso o (List.append_nil X)).hom ≫ (ρ_ (listObj o X)).inv) ≫
      (α_ (o x) (listObj o X) (𝟙_ D)).inv =
      o x ◁ (castIso o (List.append_nil X)).hom ≫ (ρ_ (o x ⊗ listObj o X)).inv
    monoidal

/-- Right unitality of `appIso`, for the inverse. -/
theorem appIso_nil_right_inv (X : List L) :
    (appIso o X []).inv ≫ (castIso o (List.append_nil X)).hom = (ρ_ (listObj o X)).hom := by
  refine (Iso.inv_comp_eq _).2 ?_
  have h := appIso_nil_right o X
  exact ((congrArg (· ≫ (ρ_ (listObj o X)).hom) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).symm

/-- Transport along an equality of lists with the same head is left whiskering. -/
theorem castIso_cons' (x : L) {X Y : List L} (h : x :: X = x :: Y) :
    (castIso o h).hom = o x ◁ (castIso o (List.tail_eq_of_cons_eq h)).hom :=
  castIso_cons o x (List.tail_eq_of_cons_eq h)

end Autonomous
