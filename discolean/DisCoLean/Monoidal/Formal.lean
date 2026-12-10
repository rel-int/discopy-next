import DisCoLean.Mathlib
import DisCoLean.Mathlib.CategoryTheory.Monoidal.Free.Generators
import DisCoLean.Monoidal.Coherence

/-!
# Monoidal diagrams and the free monoidal category of Mathlib

`monoidal.Diagram` is a `MonoidalCategory` of `discopy.abc` up to
interchange, hence presents a strict monoidal category of Mathlib,
`Extrinsic.Cat (Diagram S (Ty S))`. The free monoidal category on a
signature in the style of Mathlib, `FreeMonoidalCategory.On S.V`, has formal
objects, e.g. `(x ⊗ y) ⊗ z` and `x ⊗ (y ⊗ z)` are different and isomorphic,
and its morphisms are a quotient. Its universal property gives the functor
`Formal.eval S` to diagrams, and the coherence theorem is that it is an
equivalence of categories.

## Main statements

* `Formal.eval_essSurj`: every type is the image of a formal object, proved.
* `Formal.eval_full_faithful`: admitted. It is the theorem of Joyal and
  Street, *The geometry of tensor calculus I* (1991), Theorem 1.2, with Mac
  Lane's strictification, *Categories for the Working Mathematician*, XI.3.
  `Monoidal.free` proves it of the strict terms of `Monoidal.Free`, with no
  `sorry`; what is left is that formal objects can be made strict.
* `Formal.coherence`: `(Formal.eval S).IsEquivalence`, from the two.
-/

namespace DisCoLean.Monoidal

open CategoryTheory (ExtrinsicCategory ExtrinsicMonoidalCategory FreeMonoidalCategory eqToHom
  eqToIso)
open CategoryTheory.Extrinsic (Hom Cat)
open CategoryTheory.FreeMonoidalCategory (On projectObj)
open scoped CategoryTheory CategoryTheory.MonoidalCategory

attribute [local instance] Free.Axioms.none

variable {S : Signature} [DecidableEq S.Ob]

namespace Diagram

  variable {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P] [Congruence S P]

  /-- `monoidal.Diagram` is a `MonoidalCategory` of `discopy.abc` up to the
  steps of its level: the laws of a premonoidal category hold on the nose and
  `bifunctoriality` is the interchange law. -/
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
    left_whiskering X _ _ _ f g :=
      Setoid.trans (ExtrinsicMonoidalCategory.tensor_congr
          (Setoid.symm (ExtrinsicCategory.id_comp (ExtrinsicCategory.id X.val))) (Setoid.refl _))
        (ExtrinsicMonoidalCategory.tensor_comp _ _ f g)
    right_whiskering X _ _ _ f g :=
      Setoid.trans (ExtrinsicMonoidalCategory.tensor_congr (Setoid.refl _)
          (Setoid.symm (ExtrinsicCategory.id_comp (ExtrinsicCategory.id X.val))))
        (ExtrinsicMonoidalCategory.tensor_comp f g _ _)
    tensor_whiskering f g :=
      Setoid.trans (ExtrinsicMonoidalCategory.tensor_congr
          (Setoid.symm (ExtrinsicCategory.comp_id f)) (Setoid.symm (ExtrinsicCategory.id_comp g)))
        (ExtrinsicMonoidalCategory.tensor_comp f _ _ g)
    tensor_congruence := ExtrinsicMonoidalCategory.tensor_congr
    bifunctoriality f g h k := Setoid.symm (ExtrinsicMonoidalCategory.tensor_comp f h g k)

end Diagram

namespace Formal

  /-- A type as a formal object, its wires tensored from the right:
  `x ⊗ (y ⊗ (z ⊗ 𝟙))`. -/
  def ty (A : Ty S) : FreeMonoidalCategory S.Ob :=
    A.toList.foldr (fun x X => (FreeMonoidalCategory.of x).tensor X) .unit

  /-- The generating morphisms of a signature: a box, between its domain and
  its codomain as formal objects. -/
  inductive V (S : Signature) : FreeMonoidalCategory S.Ob → FreeMonoidalCategory S.Ob → Type
    | box (b : S.Box) : V S (ty (S.dom b)) (ty (S.cod b))

  /-- A wire, as an object of the category of diagrams. -/
  abbrev wire (x : S.Ob) : Cat (Diagram S (Ty S)) := ⟨FreeMonoid.of x⟩

  /-- The formal object of a type is sent to that type. -/
  theorem projectObj_ty (A : Ty S) : projectObj (wire (S := S)) (ty A) = ⟨A⟩ := by
    induction A using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul x A ih =>
      show wire x ⊗ projectObj wire (ty A) = _
      rw [ih]
      rfl

  /-- A generator as a diagram: the box, between the types of its formal
  boundaries. -/
  def box : ∀ {X Y : FreeMonoidalCategory S.Ob}, V S X Y →
      (projectObj (wire (S := S)) X ⟶ projectObj wire Y)
    | _, _, .box b => eqToHom (projectObj_ty _) ≫
        Cat.homMk (Monoidal.box b) ≫ eqToHom (projectObj_ty _).symm

  /-- The functor from the free monoidal category on a signature to its
  diagrams, by the universal property: a generator goes to its box. -/
  def eval (S : Signature) [DecidableEq S.Ob] : On (V S) ⥤ Cat (Diagram S (Ty S)) :=
    On.project wire box

  /-- It is a monoidal functor. -/
  instance : (eval S).Monoidal := inferInstanceAs (On.project wire box).Monoidal

  /-- Every type is the image of a formal object. -/
  theorem eval_essSurj : (eval S).EssSurj :=
    ⟨fun Y => ⟨⟨ty Y.as⟩, ⟨eqToIso (projectObj_ty Y.as)⟩⟩⟩

  /-- Every diagram is the image of a morphism of the free monoidal category,
  and two morphisms with the same diagram up to interchange are equal: Joyal
  and Street (1991), Theorem 1.2, on formal objects. Admitted. -/
  theorem eval_full_faithful : (eval S).Full ∧ (eval S).Faithful := sorry

  /-- The coherence theorem of monoidal categories: the free monoidal
  category on a signature is equivalent to its diagrams up to interchange. -/
  theorem coherence : (eval S).IsEquivalence where
    faithful := eval_full_faithful.2
    full := eval_full_faithful.1
    essSurj := eval_essSurj

end Formal

end DisCoLean.Monoidal
