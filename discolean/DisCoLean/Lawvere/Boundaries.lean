import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Heyting.Boundary
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Intrinsic co-Heyting boundaries and the Leibniz rule in certain toposes

Lawvere, *Intrinsic co-Heyting boundaries and the Leibniz rule in certain toposes* (1991), for
the subobjects of a presheaf `X : Cᵒᵖ ⥤ Type w`, i.e. its subfunctors.

The subfunctors of a functor to types form a coframe, a complete co-Heyting algebra, whose
negation `￢A`, the least `B` with `A ⊔ B = ⊤`, is the subfunctor `non A` of the elements
`x = z u` for some `u : c ⟶ d` and some `z ∈ X(d)` not in `A(d)`. Mathlib's `boundary_inf` is the
Leibniz rule `∂(A ⊓ B) = ∂A ⊓ B ⊔ A ⊓ ∂B` of any co-Heyting algebra; the paper goes further:

* `non` is only laxly preserved by substitution, `non (f* A) ≤ f* (non A)`, so that unless `C` is
  a groupoid it is not induced by an endomap of the truth-value object `Ω`, Mathlib's
  `Functor.sieves C`;
* in directed graphs, the boundary of a subgraph is the nodes of it that are the source or the
  target of an arrow not in it;
* the proposition: it is preserved along all maps iff `C` is a groupoid;
* the theorem: when every map of `C` factors as a split mono followed by a split epi, it is preserved
  along the projections of a product, whence the Leibniz rule for a cartesian product
  `∂(A × B) = ∂A × B ⊔ A × ∂B`;
* the first corollary: categories with all hom-sets nonempty and binary products or coproducts
  have the factorisation.

The second corollary, for simplicial sets, is in `DisCoLean.Lawvere.Simplicial`. The opening
example, on subtoposes of a presheaf topos as a co-Heyting algebra, is not formalised. -/

open CategoryTheory Opposite

open scoped Heyting

universe w v u

namespace DisCoLean.Lawvere.Boundaries

section Coframe

variable {D : Type u} [Category.{v} D] {F : D ⥤ Type w}

/-- The subfunctors of a functor to types form a coframe: `⊔` distributes over `⨅`, as unions
distribute over intersections. -/
instance : Order.Coframe (Subfunctor F) :=
  Order.Coframe.ofMinimalAxioms ⟨fun a s c x hx => by
    simp only [Subfunctor.iInf_obj, Subfunctor.max_obj, Set.mem_iInter,
      Set.mem_union] at hx
    by_cases ha : x ∈ a.obj c
    · exact Or.inl ha
    · refine Or.inr ?_
      simp only [Subfunctor.sInf_obj, Set.sInf_eq_sInter, Set.sInter_image, Set.mem_iInter]
      exact fun b hb => (hx b hb).resolve_left ha⟩

end Coframe

variable {C : Type u} [Category.{v} C]

/-- `non A`, the elements `x = z u` for some `u : c ⟶ d` and some `z ∈ X(d)` not in `A(d)`. -/
def non {X : Cᵒᵖ ⥤ Type w} (A : Subfunctor X) : Subfunctor X where
  obj c := {x | ∃ (d : C) (u : c.unop ⟶ d) (z : X.obj (op d)), z ∉ A.obj (op d) ∧ X.map u.op z = x}
  map {c c'} f := by
    rintro x ⟨d, u, z, hz, rfl⟩
    refine ⟨d, f.unop ≫ u, z, hz, ?_⟩
    simp

variable {X Y : Cᵒᵖ ⥤ Type w}

/-- The join of `A` and `non A` is the whole of `X`. -/
theorem sup_non (A : Subfunctor X) : A ⊔ non A = ⊤ := by
  ext c x
  simp only [Subfunctor.max_obj, Subfunctor.top_obj, Set.mem_univ, iff_true]
  by_cases hx : x ∈ A.obj c
  · exact Or.inl hx
  · exact Or.inr ⟨c.unop, 𝟙 _, x, hx, by simp⟩

/-- `non A` is below every `B` whose join with `A` is the whole of `X`. -/
theorem non_le {A B : Subfunctor X} (h : A ⊔ B = ⊤) : non A ≤ B := by
  rintro c x ⟨d, u, z, hz, rfl⟩
  have : z ∈ (A ⊔ B).obj (op d) := h ▸ Set.mem_univ z
  exact B.map u.op (this.resolve_left hz)

/-- `non A` is the least `B` with `A ⊔ B = ⊤`. -/
theorem non_le_iff {A B : Subfunctor X} : non A ≤ B ↔ A ⊔ B = ⊤ :=
  ⟨fun h => top_le_iff.1 ((sup_non A).symm.le.trans (sup_le_sup_left h A)), non_le⟩

/-- `non A` is the co-Heyting negation `￢A = ⊤ \ A` of the coframe of subfunctors. -/
theorem hnot_eq_non (A : Subfunctor X) : ￢A = non A :=
  le_antisymm (hnot_le_iff_codisjoint_right.2 (codisjoint_iff.2 (sup_non A)))
    (non_le (sup_hnot_self A))

@[simp]
theorem mem_preimage_obj {A : Subfunctor Y} {f : X ⟶ Y} {c : Cᵒᵖ} {x : X.obj c} :
    x ∈ (A.preimage f).obj c ↔ f.app c x ∈ A.obj c :=
  Iff.rfl

/-- Lax substitution: `non (f* A) ≤ f* (non A)`. -/
theorem non_preimage_le (A : Subfunctor Y) (f : X ⟶ Y) :
    non (A.preimage f) ≤ (non A).preimage f := by
  rintro c x ⟨d, u, z, hz, rfl⟩
  exact ⟨d, u, f.app _ z, hz, (NatTrans.naturality_apply f u.op z).symm⟩

theorem preimage_inf (A B : Subfunctor Y) (f : X ⟶ Y) :
    (A ⊓ B).preimage f = A.preimage f ⊓ B.preimage f :=
  rfl

/-- In a groupoid, `non A` is the complement of `A`. -/
theorem mem_non_iff [∀ (c d : C) (u : c ⟶ d), IsIso u] (A : Subfunctor X) {c : Cᵒᵖ}
    {x : X.obj c} : x ∈ (non A).obj c ↔ x ∉ A.obj c := by
  constructor
  · rintro ⟨d, u, z, hz, rfl⟩ hx
    apply hz
    have := A.map (inv u).op hx
    simpa [← Functor.map_comp_apply, ← op_comp] using this
  · exact fun hx => ⟨c.unop, 𝟙 _, x, hx, by simp⟩

/-- A map of `C` that has a section in every way it can is invertible. -/
theorem isIso_of_sections (h : ∀ {c d : C} (u : c ⟶ d), ∃ t : d ⟶ c, t ≫ u = 𝟙 d)
    {c d : C} (u : c ⟶ d) : IsIso u := by
  obtain ⟨t, ht⟩ := h u
  obtain ⟨t', ht'⟩ := h t
  have : u = t' := by rw [← Category.id_comp u, ← ht', Category.assoc, ht, Category.comp_id]
  exact ⟨t, by rw [this, ht'], ht⟩

/-- Proposition: `non` is preserved by substitution along all maps of presheaves iff the small
category is a groupoid. -/
theorem non_preimage_iff_isGroupoid :
    (∀ (X Y : Cᵒᵖ ⥤ Type v) (f : X ⟶ Y) (A : Subfunctor Y),
      non (A.preimage f) = (non A).preimage f) ↔ ∀ (c d : C) (u : c ⟶ d), IsIso u := by
  constructor
  · intro h
    apply isIso_of_sections
    intro c d u
    by_contra hs
    push Not at hs
    -- the sieve on `d` generated by `u`, pulled back along `u`
    let A : Subfunctor (yoneda.obj d) :=
      { obj e := {g | ∃ t, t ≫ u = g}
        map f := by
          rintro g ⟨t, rfl⟩
          exact ⟨f.unop ≫ t, by simp⟩ }
    have hu : (𝟙 c : c ⟶ c) ∈ ((non A).preimage (yoneda.map u)).obj (op c) :=
      ⟨d, u, 𝟙 d, fun ⟨t, ht⟩ => hs t ht, by simp⟩
    rw [← h] at hu
    obtain ⟨e, v, z, hz, -⟩ := hu
    exact hz ⟨z, by simp⟩
  · intro hC X Y f A
    ext c x
    simp only [mem_preimage_obj, mem_non_iff]

/-- Every map factors as a split mono followed by a split epi. -/
def SplitFactorisation (C : Type u) [Category.{v} C] : Prop :=
  ∀ {c d : C} (u : c ⟶ d), ∃ (e : C) (m : c ⟶ e) (p : e ⟶ d), IsSplitMono m ∧ IsSplitEpi p ∧
    m ≫ p = u

/-- Theorem: if every map factors as a split mono followed by a split epi, `non` is preserved by
substitution along the first projection of a product. -/
theorem non_preimage_fst (hC : SplitFactorisation C) (A : Subfunctor X) :
    non (A.preimage (FunctorToTypes.prod.fst (G := Y))) =
      (non A).preimage FunctorToTypes.prod.fst := by
  refine le_antisymm (non_preimage_le A _) ?_
  rintro c ⟨x, y⟩ ⟨d, u, z, hz, hx⟩
  obtain ⟨e, m, p, hm, hp, rfl⟩ := hC u
  refine ⟨e, m, (X.map p.op z, Y.map (retraction m).op y), fun h => hz ?_, ?_⟩
  · have := A.map (section_ p).op h
    simpa [← Functor.map_comp_apply, ← op_comp] using this
  · change X.map (m ≫ p).op z = x at hx
    change (X.map m.op (X.map p.op z), Y.map m.op (Y.map (retraction m).op y)) = (x, y)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      IsSplitMono.id, op_id, Functor.map_id_apply, hx]

/-- The same for the second projection. -/
theorem non_preimage_snd (hC : SplitFactorisation C) (B : Subfunctor Y) :
    non (B.preimage (FunctorToTypes.prod.snd (F := X))) =
      (non B).preimage FunctorToTypes.prod.snd := by
  refine le_antisymm (non_preimage_le B _) ?_
  rintro c ⟨x, y⟩ ⟨d, u, z, hz, hy⟩
  obtain ⟨e, m, p, hm, hp, rfl⟩ := hC u
  refine ⟨e, m, (X.map (retraction m).op x, Y.map p.op z), fun h => hz ?_, ?_⟩
  · have := B.map (section_ p).op h
    simpa [← Functor.map_comp_apply, ← op_comp] using this
  · change Y.map (m ≫ p).op z = y at hy
    change (X.map m.op (X.map (retraction m).op x), Y.map m.op (Y.map p.op z)) = (x, y)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      IsSplitMono.id, op_id, Functor.map_id_apply, hy]

/-- The cartesian product `A × B ⊆ X × Y` of `A ⊆ X` and `B ⊆ Y`, the meet of their inverse
images along the projections. -/
def prod (A : Subfunctor X) (B : Subfunctor Y) : Subfunctor (FunctorToTypes.prod X Y) :=
  A.preimage FunctorToTypes.prod.fst ⊓ B.preimage FunctorToTypes.prod.snd

/-- Theorem: if every map factors as a split mono followed by a split epi, the co-Heyting boundary
of a cartesian product obeys the Leibniz rule `∂(A × B) = ∂A × B ⊔ A × ∂B`. -/
theorem boundary_prod (hC : SplitFactorisation C) (A : Subfunctor X) (B : Subfunctor Y) :
    ∂ (prod A B) = prod (∂ A) B ⊔ prod A (∂ B) := by
  rw [prod, Coheyting.boundary_inf]
  simp only [Coheyting.boundary, hnot_eq_non, ← non_preimage_fst hC, ← non_preimage_snd hC, prod,
    preimage_inf]

/-- First corollary: a category with all hom-sets nonempty and binary products has the
factorisation, by the graph `⟨1, u⟩` of `u` and that of any map back. -/
theorem splitFactorisation_of_prod [Limits.HasBinaryProducts C]
    (h : ∀ c d : C, Nonempty (c ⟶ d)) : SplitFactorisation C := by
  intro c d u
  obtain ⟨w⟩ := h d c
  refine ⟨Limits.prod c d, Limits.prod.lift (𝟙 c) u, Limits.prod.snd,
    IsSplitMono.mk' ⟨Limits.prod.fst, by simp⟩, IsSplitEpi.mk' ⟨Limits.prod.lift w (𝟙 d), by simp⟩,
    by simp⟩

/-- First corollary, with binary coproducts. -/
theorem splitFactorisation_of_coprod [Limits.HasBinaryCoproducts C]
    (h : ∀ c d : C, Nonempty (c ⟶ d)) : SplitFactorisation C := by
  intro c d u
  obtain ⟨w⟩ := h d c
  refine ⟨Limits.coprod c d, Limits.coprod.inl, Limits.coprod.desc u (𝟙 d),
    IsSplitMono.mk' ⟨Limits.coprod.desc (𝟙 c) w, by simp⟩,
    IsSplitEpi.mk' ⟨Limits.coprod.inr, by simp⟩, by simp⟩

section Classifier

variable {C : Type u} [SmallCategory C] {X Y : Cᵒᵖ ⥤ Type u}

/-- `g` is in the sieve the classifying map of `A` sends `x` to iff `x g ∈ A`. -/
theorem mem_χ (A : Subfunctor X) {c : Cᵒᵖ} (x : X.obj c) {d : C} (g : d ⟶ c.unop) :
    ((Presheaf.χ A.ι).app c x).arrows g ↔ X.map g.op x ∈ A.obj (op d) := by
  simp only [Presheaf.χ_app]
  constructor
  · rintro ⟨a, ha⟩
    rw [ha]
    exact a.2
  · intro hx
    exact ⟨⟨_, hx⟩, rfl⟩

theorem χ_injective {A B : Subfunctor X} (h : Presheaf.χ A.ι = Presheaf.χ B.ι) : A = B := by
  ext c x
  have := mem_χ A x (𝟙 c.unop)
  rw [h, mem_χ] at this
  simpa using this.symm

/-- The classifying map of an inverse image is the composite. -/
theorem χ_preimage (A : Subfunctor Y) (f : X ⟶ Y) :
    Presheaf.χ (A.preimage f).ι = f ≫ Presheaf.χ A.ι := by
  ext c x
  apply Sieve.ext
  intro d g
  change ((Presheaf.χ (A.preimage f).ι).app c x).arrows g ↔
    ((Presheaf.χ A.ι).app c (f.app c x)).arrows g
  rw [mem_χ, mem_χ, mem_preimage_obj, NatTrans.naturality_apply]

/-- The remark after the lax substitution: unless `C` is a groupoid, `non` is not induced by an
endomap `ν` of the truth-value object `Ω`, i.e. it is not `χ_{non A} = ν ∘ χ_A` for every
subobject `A`. -/
theorem not_induced (h : ¬ ∀ (c d : C) (u : c ⟶ d), IsIso u) :
    ¬ ∃ ν : Functor.sieves C ⟶ Functor.sieves C,
      ∀ (X : Cᵒᵖ ⥤ Type u) (A : Subfunctor X), Presheaf.χ (non A).ι = Presheaf.χ A.ι ≫ ν := by
  rintro ⟨ν, hν⟩
  apply h
  rw [← non_preimage_iff_isGroupoid]
  intro X Y f A
  apply χ_injective
  rw [hν, χ_preimage, χ_preimage, Category.assoc, hν]

end Classifier

section Graphs

open Limits

variable {X : WalkingParallelPairᵒᵖ ⥤ Type w}

open WalkingParallelPair WalkingParallelPairHom

/-- The example of directed graphs, presheaves on the two maps `source, target : zero ⟶ one`: the
boundary of a subgraph `A` has no arrows, and its nodes are the nodes of `A` that are the source or
the target of an arrow of the ambient graph that is not in `A`. -/
theorem boundary_graph (A : Subfunctor X) :
    (∂ A).obj (op one) = ∅ ∧
    ∀ x : X.obj (op zero), x ∈ (∂ A).obj (op zero) ↔ x ∈ A.obj (op zero) ∧
      ∃ z ∉ A.obj (op one), X.map (show (zero : WalkingParallelPair) ⟶ one from left).op z = x ∨ X.map (show (zero : WalkingParallelPair) ⟶ one from right).op z = x := by
  simp only [Coheyting.boundary, hnot_eq_non]
  refine ⟨?_, fun x => ?_⟩
  · ext z
    simp only [Subfunctor.min_obj, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hz ⟨d, u, z', hz', rfl⟩
    cases u
    simp at hz
    exact hz' hz
  · simp only [Subfunctor.min_obj, Set.mem_inter_iff, and_congr_right_iff]
    intro hx
    constructor
    · rintro ⟨d, u, z, hz, rfl⟩
      cases u with
      | id => exact absurd hx (by simpa using hz)
      | left => exact ⟨z, hz, Or.inl rfl⟩
      | right => exact ⟨z, hz, Or.inr rfl⟩
    · rintro ⟨z, hz, rfl | rfl⟩
      · exact ⟨one, left, z, hz, rfl⟩
      · exact ⟨one, right, z, hz, rfl⟩

end Graphs

end DisCoLean.Lawvere.Boundaries
