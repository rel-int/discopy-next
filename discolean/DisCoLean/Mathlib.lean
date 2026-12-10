import DisCoLean.ABC.Category

/-!
# Compiled categories are categories of Mathlib

A `Category` of `discopy.abc` is an `ExtrinsicCategory`: raw arrows with a
typing judgement, composed where they are typed and compared up to a
`Setoid`. It then presents the category of Mathlib `Extrinsic.Cat C1`, whose
morphisms from `A` to `B` are the arrows typed so, up to the relation.
-/

namespace DisCoLean.ABC

universe u v

variable {C0 : Type u} {C1 : Type v}

/-- A category of `discopy.abc` as an extrinsically typed category. -/
instance Category.toExtrinsicCategory [Category C0 C1] :
    CategoryTheory.ExtrinsicCategory C0 C1 where
  id := Category.id
  comp := Category.comp
  comp_congr := Category.comp_congruence
  id_comp f := (Category.unitality f).1
  comp_id f := Setoid.symm (Category.unitality f).2
  assoc := Category.associativity

end DisCoLean.ABC
