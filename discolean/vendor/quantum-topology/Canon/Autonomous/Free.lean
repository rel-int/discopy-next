/-
Interpretations of an autonomous signature and free autonomous categories.
-/
import Canon.Autonomous.Signature
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Free autonomous categories over a signature

An autonomous category is a monoidal category in which every object has a left and a right
dual: Mathlib's `RigidCategory`.  An interpretation of an autonomous signature in such a
category assigns objects to the object variables and morphisms to the morphism variables.
An autonomous category with an interpretation is free over the signature when every
interpretation in any autonomous category is its image under a strong monoidal functor, which
is unique up to a unique monoidal isomorphism.
-/

open CategoryTheory MonoidalCategory

namespace Autonomous

universe u u₁ v₁ u₂ v₂

section

variable {α : Type u} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]

/-- The value in `C` of an object term, given objects of `C` for the variables: the unit is the
unit object, `tensor` is the tensor product, and the two duals are the chosen duals of `C`.

Convention: duals are Mathlib's: the right dual `Xᘁ` has its evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C` and the left dual `ᘁX` has `X ⊗ ᘁX ⟶ 𝟙_ C`; a source that evaluates `X ⊗ X* ⟶ I` calls these two the other way round. -/
def ObjTerm.eval (ρ : α → C) : ObjTerm α → C
  | .var a => ρ a
  | .unit => 𝟙_ C
  | .tensor s t => s.eval ρ ⊗ t.eval ρ
  | .leftDual t => (ᘁ(t.eval ρ) : C)
  | .rightDual t => (t.eval ρ)ᘁ

end

/-- An interpretation of the autonomous signature `S` in the rigid monoidal category `C`: an
object for every object variable and, for every morphism variable `f`, a morphism from the value
of the term `S.dom f` to the value of the term `S.cod f`.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1

Convention: duals are Mathlib's: the right dual `Xᘁ` has its evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C`; a source that evaluates `X ⊗ X* ⟶ I` calls the two duals the other way round. -/
structure Interpretation (S : Signature.{u}) (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] where
  /-- The object interpreting an object variable. -/
  obj : S.Obj → C
  /-- The morphism interpreting a morphism variable. -/
  hom : ∀ f : S.Mor, (S.dom f).eval obj ⟶ (S.cod f).eval obj

section

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]

open Functor.LaxMonoidal in
/-- `i.IsComparison F j φ` says that the strong monoidal functor `F` carries the interpretation
`i` to the interpretation `j`, up to the isomorphisms `φ t : F ⟦t⟧ᵢ ≅ ⟦t⟧ⱼ`, one for each object
term `t`.  On the unit and on tensor products `φ` is given by the structure maps of `F`; on the
duals it is the isomorphism that matches the evaluation maps; on the variables it is free; and
it turns `F (i f)` into `j f` for every morphism variable `f`. -/
def Interpretation.IsComparison (i : Interpretation S C) (F : C ⥤ D) [F.Monoidal]
    (j : Interpretation S D) (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj) :
    Prop :=
  φ ObjTerm.unit = (Functor.Monoidal.εIso F).symm ∧
  (∀ s t : ObjTerm S.Obj, φ (ObjTerm.tensor s t) =
    (Functor.Monoidal.μIso F (s.eval i.obj) (t.eval i.obj)).symm ≪≫ tensorIso (φ s) (φ t)) ∧
  (∀ t : ObjTerm S.Obj,
    μ F ((t.eval i.obj)ᘁ) (t.eval i.obj) ≫ F.map (ε_ (t.eval i.obj) ((t.eval i.obj)ᘁ)) =
      ((φ (ObjTerm.rightDual t)).hom ⊗ₘ (φ t).hom) ≫
        ε_ (t.eval j.obj) ((t.eval j.obj)ᘁ) ≫ ε F) ∧
  (∀ t : ObjTerm S.Obj,
    μ F (t.eval i.obj) (ᘁ(t.eval i.obj) : C) ≫
        F.map (ε_ (ᘁ(t.eval i.obj) : C) (t.eval i.obj)) =
      ((φ t).hom ⊗ₘ (φ (ObjTerm.leftDual t)).hom) ≫
        ε_ (ᘁ(t.eval j.obj) : D) (t.eval j.obj) ≫ ε F) ∧
  ∀ f, F.map (i.hom f) ≫ (φ (S.cod f)).hom = (φ (S.dom f)).hom ≫ j.hom f

end

/-- The rigid monoidal category `C` with the interpretation `i` of the signature `S` is a free
autonomous category over `S`: for every rigid monoidal category `D` and every interpretation `j`
of `S` in `D` there is a strong monoidal functor `F : C ⥤ D` carrying `i` to `j`, and any two
such functors are related by exactly one monoidal natural isomorphism that is compatible with
the isomorphisms on the object variables.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1

Convention: `F ∘ i = j` is read up to an isomorphism of interpretations (Joyal and Street's form of the universal property), and the monoidal isomorphism between two such functors is unique among those compatible with these isomorphisms; without that condition uniqueness fails. -/
def IsFree {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RigidCategory C] (i : Interpretation S C) : Prop :=
  ∀ (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
    (j : Interpretation S D),
    (∃ (F : C ⥤ D) (_ : F.Monoidal) (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj),
      i.IsComparison F j φ) ∧
    ∀ (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]
      (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj)
      (ψ : ∀ t : ObjTerm S.Obj, G.obj (t.eval i.obj) ≅ t.eval j.obj),
      i.IsComparison F j φ → i.IsComparison G j ψ →
      ∃! θ : F ≅ G, NatTrans.IsMonoidal θ.hom ∧
        ∀ a : S.Obj, θ.hom.app (i.obj a) ≫ (ψ (ObjTerm.var a)).hom = (φ (ObjTerm.var a)).hom

end Autonomous
