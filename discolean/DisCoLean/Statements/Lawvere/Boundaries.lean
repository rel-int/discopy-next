import DisCoLean.Lawvere.Simplicial

/-! # Intrinsic co-Heyting boundaries and the Leibniz rule in certain toposes

The statements of Lawvere, *Intrinsic co-Heyting boundaries and the Leibniz rule in certain
toposes* (1991), for the subobjects of presheaves, i.e. their subfunctors. -/

open CategoryTheory Opposite DisCoLean.Lawvere.Boundaries

open scoped Heyting

universe w v u

namespace DisCoLean.Statements.Lawvere.Boundaries

variable {C : Type u} [Category.{v} C] {X Y : Cᵒᵖ ⥤ Type w}

/-- In a presheaf topos, the elements of `non A` are the `x = z u` with `z ∉ A`, and `non A` is the
co-Heyting negation of the subobjects of `X`: the least `B` whose join with `A` is the top. -/
theorem non_least (A B : Subfunctor X) :
    (∀ c x, x ∈ (non A).obj c ↔
      ∃ (d : C) (u : c.unop ⟶ d) (z : X.obj (op d)), z ∉ A.obj (op d) ∧ X.map u.op z = x) ∧
    (non A ≤ B ↔ A ⊔ B = ⊤) ∧ ￢A = non A :=
  ⟨fun _ _ => Iff.rfl, non_le_iff, hnot_eq_non A⟩

/-- Any subobject is the join of its boundary and its core `non non A`. -/
theorem core_sup_boundary (A : Subfunctor X) : ￢￢A ⊔ ∂ A = A :=
  Coheyting.hnot_hnot_sup_boundary A

/-- Lax substitution: `non (f* A) ≤ f* (non A)`. -/
theorem lax (A : Subfunctor Y) (f : X ⟶ Y) : non (A.preimage f) ≤ (non A).preimage f :=
  non_preimage_le A f

/-- Hence, unless the category is a groupoid, `non` is not induced by an endomap `ν` of the
truth-value object: `χ_{non A} = ν ∘ χ_A` fails for some subobject `A`. -/
theorem not_induced {C : Type u} [SmallCategory C] (h : ¬ ∀ (c d : C) (u : c ⟶ d), IsIso u) :
    ¬ ∃ ν : Functor.sieves C ⟶ Functor.sieves C,
      ∀ (X : Cᵒᵖ ⥤ Type u) (A : Subfunctor X), Presheaf.χ (non A).ι = Presheaf.χ A.ι ≫ ν :=
  DisCoLean.Lawvere.Boundaries.not_induced h

open Limits WalkingParallelPair WalkingParallelPairHom in
/-- In directed graphs, presheaves on `source, target : zero ⟶ one`, the boundary of a subgraph
`A` has no arrows, and its nodes are those of `A` that are the source or the target of an arrow
not in `A`. -/
theorem boundary_graph {X : WalkingParallelPairᵒᵖ ⥤ Type w} (A : Subfunctor X) :
    (∂ A).obj (op one) = ∅ ∧
    ∀ x : X.obj (op zero), x ∈ (∂ A).obj (op zero) ↔ x ∈ A.obj (op zero) ∧
      ∃ z ∉ A.obj (op one), X.map (show (zero : WalkingParallelPair) ⟶ one from left).op z = x ∨
        X.map (show (zero : WalkingParallelPair) ⟶ one from right).op z = x :=
  DisCoLean.Lawvere.Boundaries.boundary_graph A

/-- Proposition: `non` is preserved by substitution along all maps iff the category is a
groupoid. -/
theorem groupoid :
    (∀ (X Y : Cᵒᵖ ⥤ Type v) (f : X ⟶ Y) (A : Subfunctor Y),
      non (A.preimage f) = (non A).preimage f) ↔ ∀ (c d : C) (u : c ⟶ d), IsIso u :=
  non_preimage_iff_isGroupoid

/-- Theorem: if every map factors as a split mono followed by a split epi, `non` is preserved by
substitution along the product projections, and the Leibniz product rule holds. -/
theorem leibniz (hC : SplitFactorisation C) (A : Subfunctor X) (B : Subfunctor Y) :
    non (A.preimage (FunctorToTypes.prod.fst (G := Y))) =
      (non A).preimage FunctorToTypes.prod.fst ∧
    non (B.preimage (FunctorToTypes.prod.snd (F := X))) =
      (non B).preimage FunctorToTypes.prod.snd ∧
    ∂ (prod A B) = prod (∂ A) B ⊔ prod A (∂ B) :=
  ⟨non_preimage_fst hC A, non_preimage_snd hC B, boundary_prod hC A B⟩

/-- First corollary: all hom-sets nonempty and binary products, or binary coproducts, give the
factorisation, hence the Leibniz product rule. -/
theorem leibniz_of_prod_or_coprod (h : ∀ c d : C, Nonempty (c ⟶ d))
    (hp : Limits.HasBinaryProducts C ∨ Limits.HasBinaryCoproducts C)
    (A : Subfunctor X) (B : Subfunctor Y) : ∂ (prod A B) = prod (∂ A) B ⊔ prod A (∂ B) := by
  rcases hp with hp | hp
  · exact boundary_prod (splitFactorisation_of_prod h) A B
  · exact boundary_prod (splitFactorisation_of_coprod h) A B

/-- Second corollary: the Leibniz product rule in simplicial sets. -/
theorem leibniz_simplicial {X Y : SimplexCategoryᵒᵖ ⥤ Type w} (A : Subfunctor X)
    (B : Subfunctor Y) : ∂ (prod A B) = prod (∂ A) B ⊔ prod A (∂ B) :=
  DisCoLean.Lawvere.Simplicial.boundary_prod A B

end DisCoLean.Statements.Lawvere.Boundaries
