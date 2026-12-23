import DisCoLean.LawvereAdjointness
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-! # Adjointness in foundations

The definite mathematical statements of F. William Lawvere, *Adjointness in foundations*
(Dialectica 23, 1969, [TAC Reprints 16](http://www.tac.mta.ca/tac/reprints/articles/16/tr16.pdf)),
by the page of the reprint, the paper having no numbered statements.

Not formalised: section 1 and the end of section 4, which are philosophical; the theory of a
higher-order language as a hyperdoctrine and models as its morphisms (pages 12 and 13), which need
a syntax; sheaves on Kelley spaces (page 12); the hyperdoctrine of permutation representations
and induced representations (page 14); the adjunctions of `l¹` spaces and almost-periodic
functions (page 9); the Galois adjunction `Alg_kᵒᵖ ⇄ Sets^Gal` (page 14); the claim that groups
are not "compact" (page 9); the cartesian closed categories of finite sets and of posets
(page 11); and the claim that a cartesian closed category with the recursion adjoint has a term
for every higher-type primitive recursive function (page 13), which needs Gödel's system T. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open DisCoLean.LawvereAdjointness

universe w v u

namespace DisCoLean.Statements.LawvereAdjointness

/-! ## Section 2: adjointness in the meta-category of categories -/

section Adjoint

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]

/-- The arrows `F X ⟶ Y` are the objects of `(F, B)` over `(X, Y)`. -/
def fibreLeft (F : A ⥤ B) (X : A) (Y : B) :
    (F.obj X ⟶ Y) ≃
      {c : Comma F (𝟭 B) // ((Comma.fst _ _).prod' (Comma.snd _ _)).obj c = (X, Y)} where
  toFun g := ⟨⟨X, Y, g⟩, rfl⟩
  invFun c := F.map (eqToHom (congrArg Prod.fst c.2).symm) ≫ c.1.hom ≫
    eqToHom (congrArg Prod.snd c.2)
  left_inv g := by simp
  right_inv := by
    rintro ⟨⟨l, r, h⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp

/-- The arrows `X ⟶ U Y` are the objects of `(A, U)` over `(X, Y)`. -/
def fibreRight (U : B ⥤ A) (X : A) (Y : B) :
    (X ⟶ U.obj Y) ≃
      {d : Comma (𝟭 A) U // ((Comma.fst _ _).prod' (Comma.snd _ _)).obj d = (X, Y)} where
  toFun g := ⟨⟨X, Y, g⟩, rfl⟩
  invFun d := eqToHom (congrArg Prod.fst d.2).symm ≫ d.1.hom ≫
    U.map (eqToHom (congrArg Prod.snd d.2))
  left_inv g := by simp
  right_inv := by
    rintro ⟨⟨l, r, h⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp

/-- Page 8, one direction: an adjunction gives the isomorphism of comma categories, by its
hom-set bijection on each arrow. -/
theorem commaIso_of_adjunction (F : A ⥤ B) (U : B ⥤ A) (adj : F ⊣ U) :
    ∃ (Q : Comma F (𝟭 B) ⥤ Comma (𝟭 A) U)
      (Q' : Comma (𝟭 A) U ⥤ Comma F (𝟭 B)), Q ⋙ Q' = 𝟭 _ ∧ Q' ⋙ Q = 𝟭 _ ∧
      Q ⋙ (Comma.fst _ _).prod' (Comma.snd _ _) = (Comma.fst _ _).prod' (Comma.snd _ _) := by
  let Q : Comma F (𝟭 B) ⥤ Comma (𝟭 A) U :=
    { obj c := ⟨c.left, c.right, adj.homEquiv _ _ c.hom⟩
      map {c d} φ := ⟨φ.left, φ.right, by
        simp only [Functor.id_map, Functor.id_obj]
        rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
        congr 1
        simp⟩ }
  let Q' : Comma (𝟭 A) U ⥤ Comma F (𝟭 B) :=
    { obj d := ⟨d.left, d.right, (adj.homEquiv _ _).symm d.hom⟩
      map {c d} φ := ⟨φ.left, φ.right, by
        simp only [Functor.id_map, Functor.id_obj]
        rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
        congr 1
        simpa using φ.w⟩ }
  refine ⟨Q, Q', ?_, ?_, rfl⟩
  · refine CategoryTheory.Functor.ext (fun c => ?_) (fun c d φ => ?_)
    · simp [Q, Q']
    · ext <;> simp [Q, Q', Comma.eqToHom_left, Comma.eqToHom_right]
  · refine CategoryTheory.Functor.ext (fun c => ?_) (fun c d φ => ?_)
    · simp [Q, Q']
    · ext <;> simp [Q, Q', Comma.eqToHom_left, Comma.eqToHom_right]

/-- Page 8, the other direction: an isomorphism of comma categories over `A × B` restricts to
bijections of the fibres over each `(X, Y)`, natural because it is a functor. -/
theorem adjunction_of_commaIso (F : A ⥤ B) (U : B ⥤ A) (Q : Comma F (𝟭 B) ⥤ Comma (𝟭 A) U)
    (Q' : Comma (𝟭 A) U ⥤ Comma F (𝟭 B)) (h₁ : Q ⋙ Q' = 𝟭 _) (h₂ : Q' ⋙ Q = 𝟭 _)
    (h₃ : Q ⋙ (Comma.fst _ _).prod' (Comma.snd _ _) = (Comma.fst _ _).prod' (Comma.snd _ _)) :
    Nonempty (F ⊣ U) := by
  have h₃' : Q' ⋙ (Comma.fst _ _).prod' (Comma.snd _ _) =
      (Comma.fst (𝟭 A) U).prod' (Comma.snd _ _) := by
    rw [← h₃, ← Functor.assoc, h₂, Functor.id_comp]
  let restrict : ∀ X Y,
      {c : Comma F (𝟭 B) // ((Comma.fst _ _).prod' (Comma.snd _ _)).obj c = (X, Y)} ≃
      {d : Comma (𝟭 A) U // ((Comma.fst _ _).prod' (Comma.snd _ _)).obj d = (X, Y)} := fun X Y =>
    { toFun c := ⟨Q.obj c.1, (Functor.congr_obj h₃ c.1).trans c.2⟩
      invFun d := ⟨Q'.obj d.1, (Functor.congr_obj h₃' d.1).trans d.2⟩
      left_inv c := Subtype.ext (Functor.congr_obj h₁ c.1)
      right_inv d := Subtype.ext (Functor.congr_obj h₂ d.1) }
  let e : ∀ X Y, (F.obj X ⟶ Y) ≃ (X ⟶ U.obj Y) := fun X Y =>
    (fibreLeft F X Y).trans ((restrict X Y).trans (fibreRight U X Y).symm)
  have nat : ∀ {c₁ c₂ : Comma F (𝟭 B)} (m : c₁ ⟶ c₂),
      m.left ≫ e c₂.left c₂.right c₂.hom = e c₁.left c₁.right c₁.hom ≫ U.map m.right := by
    rintro ⟨l₁, r₁, k₁⟩ ⟨l₂, r₂, k₂⟩ m
    have hm := Functor.congr_hom h₃ m
    have hl := congrArg Prod.fst hm
    have hr := congrArg Prod.snd hm
    simp only [Functor.comp_map, Functor.prod'_map, Comma.fst_map, Comma.snd_map,
      prod_comp, eqToHom_fst, eqToHom_snd] at hl hr
    have hw := (Q.map m).w
    rw [hl, hr] at hw
    simp only [e, fibreLeft, fibreRight, restrict, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    simp only [Functor.id_map, Functor.map_comp, Category.assoc] at hw ⊢
    rw [eqToHom_comp_iff] at hw
    rw [reassoc_of% hw]
    simp [← Functor.map_comp]
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {X' X Y} f g => ?_
      homEquiv_naturality_right := fun {X Y Y'} g k => ?_ }⟩
  · apply (e X' Y).injective
    simpa using (nat (c₁ := ⟨X', Y, F.map f ≫ (e X Y).symm g⟩) (c₂ := ⟨X, Y, (e X Y).symm g⟩)
      ⟨f, 𝟙 Y, by simp⟩)
  · simpa using nat (c₁ := ⟨X, Y, g⟩) (c₂ := ⟨X, Y', g ≫ k⟩) ⟨𝟙 X, k, by simp⟩

/-- Page 8: an adjoint situation `F ⊣ U` is the same as an isomorphism `Q : (F, B) ≅ (A, U)` of
comma categories over `A × B`. The isomorphism is one of categories, with an inverse up to equality
of functors, as in the paper. Weaker than the paper: it states that both exist, not that they
correspond one to one. -/
theorem adjunction_iff_commaIso (F : A ⥤ B) (U : B ⥤ A) :
    Nonempty (F ⊣ U) ↔ ∃ (Q : Comma F (𝟭 B) ⥤ Comma (𝟭 A) U)
      (Q' : Comma (𝟭 A) U ⥤ Comma F (𝟭 B)), Q ⋙ Q' = 𝟭 _ ∧ Q' ⋙ Q = 𝟭 _ ∧
      Q ⋙ (Comma.fst _ _).prod' (Comma.snd _ _) = (Comma.fst _ _).prod' (Comma.snd _ _) :=
  ⟨fun ⟨adj⟩ => commaIso_of_adjunction F U adj,
    fun ⟨Q, Q', h₁, h₂, h₃⟩ => adjunction_of_commaIso F U Q Q' h₁ h₂ h₃⟩

/-- Page 8: `F ⊣ U` exactly when there are bijections `(AF, B) ≅ (A, BU)` natural in `A` and
`B`. -/
theorem adjunction_iff_homEquiv (F : A ⥤ B) (U : B ⥤ A) :
    Nonempty (F ⊣ U) ↔ Nonempty (Adjunction.CoreHomEquiv F U) := by
  exact ⟨fun ⟨h⟩ => ⟨⟨h.homEquiv, fun _ _ => h.homEquiv_naturality_left_symm _ _,
      fun _ _ => h.homEquiv_naturality_right _ _⟩⟩,
    fun ⟨e⟩ => ⟨Adjunction.mkOfHomEquiv e⟩⟩

/-- Page 8: adjoints are unique: two right adjoints of the same `F` are isomorphic. Weaker than the
paper, which says uniquely isomorphic: the isomorphism is not shown unique or compatible with the
units. -/
theorem rightAdjoint_unique {F : A ⥤ B} {U U' : B ⥤ A} (h : F ⊣ U) (h' : F ⊣ U') :
    Nonempty (U ≅ U') :=
  ⟨h.rightAdjointUniq h'⟩

/-- Page 8: adjoints are unique: two left adjoints of the same `U` are isomorphic. Weaker than the
paper in the same way as `rightAdjoint_unique`. -/
theorem leftAdjoint_unique {F F' : A ⥤ B} {U : B ⥤ A} (h : F ⊣ U) (h' : F' ⊣ U) :
    Nonempty (F ≅ F') :=
  ⟨h.leftAdjointUniq h'⟩

/-- Page 8: given `F ⊣ U` and `F' ⊣ U'`, natural transformations `F' ⟶ F` correspond to natural
transformations `U ⟶ U'`, by Mathlib's `conjugateEquiv`. -/
theorem conjugate {F F' : A ⥤ B} {U U' : B ⥤ A} (h : F ⊣ U) (h' : F' ⊣ U') :
    Nonempty ((F' ⟶ F) ≃ (U ⟶ U')) :=
  ⟨conjugateEquiv h h'⟩

/-- Page 8: adjoints compose, `F ⊣ U` and `F̃ ⊣ Ũ` give `FF̃ ⊣ ŨU`. -/
theorem comp {C : Type u} [Category.{v} C] {F : A ⥤ B} {U : B ⥤ A} {F' : B ⥤ C} {U' : C ⥤ B}
    (h : F ⊣ U) (h' : F' ⊣ U') : Nonempty (F ⋙ F' ⊣ U' ⋙ U) :=
  ⟨h.comp h'⟩

/-- Page 8: `F ⊣ U` gives `F^D ⊣ U^D` on the functor categories `A^D` and `B^D`, postcomposing
with `F` and `U`. -/
theorem whiskerRight (D : Type u) [Category.{v} D] {F : A ⥤ B} {U : B ⥤ A} (h : F ⊣ U) :
    Nonempty ((Functor.whiskeringRight D A B).obj F ⊣ (Functor.whiskeringRight D B A).obj U) :=
  ⟨h.whiskerRight (C := D)⟩

/-- Page 8: a right adjoint preserves limits and a left adjoint colimits. The paper says
generalised limits, Kan extensions; this is ordinary limits. -/
theorem preservesLimits {F : A ⥤ B} {U : B ⥤ A} (h : F ⊣ U) :
    PreservesLimitsOfSize.{v, v} U ∧ PreservesColimitsOfSize.{v, v} F :=
  ⟨h.rightAdjoint_preservesLimits, h.leftAdjoint_preservesColimits⟩

/-- Page 8: generalised limits and colimits along `L : D' ⥤ D`, when they exist, are right and
left adjoint to precomposition `A^L`. -/
theorem kan {D D' : Type u} [Category.{v} D] [Category.{v} D'] (L : D' ⥤ D)
    [∀ G : D' ⥤ A, L.HasRightKanExtension G] [∀ G : D' ⥤ A, L.HasLeftKanExtension G] :
    Nonempty ((Functor.whiskeringLeft D' D A).obj L ⊣ L.ran) ∧
      Nonempty (L.lan ⊣ (Functor.whiskeringLeft D' D A).obj L) :=
  ⟨⟨L.ranAdjunction A⟩, ⟨L.lanAdjunction A⟩⟩

/-- Pages 8 and 9: a small category has all small limits exactly when it is a preorder in which
every family of objects has a meet. The paper says generalised limits along every `L`; this is
ordinary limits, which are generalised limits along functors to `1`. -/
theorem hasLimits_iff_thin (C : Type u) [SmallCategory C] :
    HasLimitsOfSize.{u, u} C ↔ Quiver.IsThin C ∧ ∀ (J : Type u) (x : J → C), ∃ m : C,
      (∀ j, Nonempty (m ⟶ x j)) ∧ ∀ y : C, (∀ j, Nonempty (y ⟶ x j)) → Nonempty (y ⟶ m) := by
  constructor
  · intro _
    refine ⟨inferInstance, fun J x => ⟨∏ᶜ x, fun j => ⟨Pi.π x j⟩, fun y h =>
      ⟨Pi.lift fun j => (h j).some⟩⟩⟩
  · rintro ⟨thin, meet⟩
    refine ⟨fun J _ => ⟨fun {F} => ?_⟩⟩
    obtain ⟨m, hm, hy⟩ := meet J F.obj
    exact HasLimit.mk ⟨⟨m, ⟨fun j => (hm j).some, fun _ _ _ => (thin _ _).elim _ _⟩⟩,
      ⟨fun s => (hy s.pt fun j => ⟨s.π.app j⟩).some, fun _ _ => (thin _ _).elim _ _,
        fun _ _ _ => (thin _ _).elim _ _⟩⟩

/-- The set of truth values is a coseparator of sets: two functions that agree after every
predicate are equal. -/
theorem isCoseparator_prop : IsCoseparator (ULift.{u} Prop) := by
  refine (isCoseparator_def _).2 fun X Y f g h => ?_
  ext x
  have := congrArg (fun k => (k.hom x).down) (h (TypeCat.ofHom fun y => ⟨y = f x⟩))
  simp at this
  exact this.symm

/-- Page 9, Freyd's special adjoint functor theorem for sets: every functor from sets to sets that
preserves limits has a left adjoint. -/
theorem sets_compact (U : Type u ⥤ Type u) [PreservesLimits U] : U.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_isCoseparating.{u}
    (P := ObjectProperty.singleton (ULift.{u} Prop)) isCoseparator_prop U

/-! Examples of adjoint situations, page 9. -/

/-- The diagonal `Top ⥤ Top × Top` has a right adjoint, which forces the product topology: the
product space is the product in `Top`. -/
theorem product_topology (X Y : TopCat.{u}) : Nonempty (IsLimit (TopCat.prodBinaryFan X Y)) :=
  ⟨TopCat.prodBinaryFanIsLimit X Y⟩

/-- For `A` the unit interval, `( ) × A` has a right adjoint on spaces, the compact-open topology
on paths: continuous maps `X × A ⟶ Y` are continuous maps `X ⟶ Y ^ A`, with `Y ^ A` carrying the
compact-open topology. Weaker than the paper: a bijection without its naturality, not an
adjunction in `TopCat`. -/
theorem compact_open (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    Nonempty (C(X × unitInterval, Y) ≃ C(X, C(unitInterval, Y))) := by
  exact ⟨⟨ContinuousMap.curry, ContinuousMap.uncurry, fun f => by ext; rfl,
    fun f => by ext; rfl⟩⟩

/-- The inclusion of compact (Hausdorff) spaces into spaces has a left adjoint, the Stone-Čech
compactification. -/
theorem stone_cech : compHausToTop.{u}.IsRightAdjoint := inferInstance

/-- The forgetful functor from groups to sets has a left adjoint: free groups. -/
theorem free_groups : Nonempty (GrpCat.free ⊣ forget GrpCat.{u}) := ⟨GrpCat.adj⟩

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- The commutator bracket from associative algebras to Lie algebras has a left adjoint, the
universal enveloping algebra, as a bijection. Weaker than the paper: a bijection, without its
naturality. -/
theorem universal_enveloping (R : Type u) (L : Type v) (A : Type w) [CommRing R] [LieRing L]
    [LieAlgebra R L] [Ring A] [Algebra R A] :
    Nonempty ((L →ₗ⁅R⁆ A) ≃ (UniversalEnvelopingAlgebra R L →ₐ[R] A)) :=
  ⟨UniversalEnvelopingAlgebra.lift R⟩

/-- Abelianization is left adjoint to the inclusion of commutative groups into groups. -/
theorem abelianization : Nonempty (GrpCat.abelianize ⊣ forget₂ CommGrpCat.{u} GrpCat.{u}) :=
  ⟨GrpCat.abelianizeAdj⟩

/-- The monoid ring is left adjoint to the multiplicative monoid of an algebra, as a
bijection. Weaker than the paper: a bijection, without its naturality. -/
theorem monoid_ring (k G A : Type u) [CommSemiring k] [Monoid G] [Semiring A] [Algebra k A] :
    Nonempty ((G →* A) ≃ (MonoidAlgebra k G →ₐ[k] A)) :=
  ⟨MonoidAlgebra.lift k A G⟩

/-- The symmetric algebra is left adjoint to the underlying module of a commutative algebra, as a
bijection. Weaker than the paper: a bijection, without its naturality. -/
theorem symmetric_algebra (R M A : Type u) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [CommSemiring A] [Algebra R A] :
    Nonempty ((M →ₗ[R] A) ≃ (SymmetricAlgebra R M →ₐ[R] A)) :=
  ⟨SymmetricAlgebra.lift⟩

end Adjoint

/-! ## Section 3: cartesian closed categories -/

section CartesianClosed

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Page 10, (1): the terminal object is right adjoint to `C ⥤ 1`. -/
theorem terminal_adjoint : Nonempty (Functor.star C ⊣ Functor.fromPUnit (𝟙_ C)) := by
  exact ⟨Adjunction.mkOfHomEquiv
    { homEquiv X _ := ⟨fun _ => toUnit X, fun _ => 𝟙 _, fun _ => rfl, fun _ => toUnit_unique _ _⟩
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => toUnit_unique _ _ }⟩

/-- Page 10, (2): the product is right adjoint to the diagonal functor `C ⥤ C × C`. -/
theorem product_adjoint : Nonempty ((𝟭 C).prod' (𝟭 C) ⊣ tensor C) := by
  exact ⟨Adjunction.mkOfHomEquiv
    { homEquiv X Y := ⟨fun g => lift g.1 g.2, fun g => (g ≫ fst _ _, g ≫ snd _ _),
        fun g => by ext <;> simp,
        fun g => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
      homEquiv_naturality_left_symm := fun _ _ => by ext <;> simp
      homEquiv_naturality_right := fun _ _ =>
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }⟩

/-- Page 10, (2): the projection `A × 1 ⟶ A` is an isomorphism. -/
theorem fst_unit_isIso (A : C) : IsIso (fst A (𝟙_ C)) := by
  rw [← rightUnitor_hom]
  infer_instance

/-- Page 10, (3): every point `1 ⟶ Y ^ A` is the name `⌜f⌝` of a unique `f : A ⟶ Y`. -/
theorem name_bijective (A Y : C) [Closed A] : Function.Bijective (name : (A ⟶ Y) → _) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g => (ρ_ A).inv ≫ MonoidalClosed.uncurry g, fun f => ?_, fun g => ?_⟩
  · simp [name, MonoidalClosed.uncurry_curry, ← rightUnitor_hom]
  · simp [name, ← rightUnitor_hom]

/-- Page 10, (3): evaluation at a point, `⟨a, ⌜f⌝⟩.ε = a.f`. -/
theorem ev_name {A Y : C} [Closed A] (a : 𝟙_ C ⟶ A) (f : A ⟶ Y) :
    lift a (name f) ≫ (ihom.ev A).app Y = a ≫ f := by
  have : lift a (𝟙 (𝟙_ C)) ≫ A ◁ name f = lift a (name f) := by simp
  rw [← this, Category.assoc, ← MonoidalClosed.uncurry_eq, name, MonoidalClosed.uncurry_curry]
  simp

/-- Page 10: any two exponentiations by `A` are isomorphic, by the uniqueness of adjoints. Weaker
than the paper, which says uniquely isomorphic. -/
theorem exponential_unique (A : C) {G G' : C ⥤ C} (h : tensorLeft A ⊣ G)
    (h' : tensorLeft A ⊣ G') : Nonempty (G ≅ G') :=
  ⟨h.rightAdjointUniq h'⟩

/-- Page 11: a category with finite products has at most one morphism between two objects
exactly when every diagonal `X ⟶ X × X` is an isomorphism. -/
theorem thin_iff_isIso_diag : Quiver.IsThin C ↔ ∀ X : C, IsIso (lift (𝟙 X) (𝟙 X)) := by
  constructor
  · intro h X
    exact ⟨⟨fst X X, (h _ _).elim _ _, (h _ _).elim _ _⟩⟩
  · intro h X Y
    have := h Y
    refine ⟨fun f g => ?_⟩
    have e : fst Y Y = snd Y Y := by
      rw [← cancel_epi (lift (𝟙 Y) (𝟙 Y))]
      simp
    calc f = lift f g ≫ fst Y Y := by simp
      _ = lift f g ≫ snd Y Y := by rw [e]
      _ = g := by simp

/-- Page 11: a Brouwerian semilattice, here a generalised Heyting algebra, is a cartesian closed
category with at most one morphism between two objects. Weaker than the paper: one direction.
The paper says the two are essentially co-extensive; the converse, that a thin cartesian closed
category is, up to equivalence, a Brouwerian semilattice, is not proved. -/
theorem heyting_cartesianClosed (α : Type u) [GeneralizedHeytingAlgebra α] :
    Quiver.IsThin α ∧ Nonempty (letI := SemilatticeInf.cartesianMonoidalCategory α
      MonoidalClosed α) :=
  ⟨inferInstance, ⟨GeneralizedHeytingAlgebra.monoidalClosed α⟩⟩

/-- Pages 12 and 13: a cartesian closed category with a left adjoint to the forgetful functor from
endomorphisms `X ⟶ X` to objects has infinitely many points `1 ⟶ ω`, `ω` the free endomorphism on
`1`, as soon as it has an endomorphism that is not an identity. The paper's left adjoint is
`ω × ( )`, any left adjoint is assumed here. -/
theorem infinite_numerals [MonoidalClosed C] (F : C ⥤ Endofunctor.Algebra (𝟭 C))
    (h : F ⊣ Endofunctor.Algebra.forget (𝟭 C)) {B : C} (e : B ⟶ B) (he : e ≠ 𝟙 B) :
    Infinite (𝟙_ C ⟶ (F.obj (𝟙_ C)).a) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let ω := F.obj (𝟙_ C)
  let η : 𝟙_ C ⟶ ω.a := h.unit.app (𝟙_ C)
  obtain ⟨n, m, hnm, he'⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => η ≫ iter ω.str k)
  have free : ∀ (Aa : Endofunctor.Algebra (𝟭 C)) (b : 𝟙_ C ⟶ Aa.a) (k : ℕ),
      (η ≫ iter ω.str k) ≫ ((h.homEquiv _ _).symm b).f = b ≫ iter Aa.str k := by
    intro Aa b k
    have hH : ω.str ≫ ((h.homEquiv _ _).symm b).f = ((h.homEquiv _ _).symm b).f ≫ Aa.str :=
      ((h.homEquiv _ _).symm b).h.symm
    have hb : η ≫ ((h.homEquiv _ _).symm b).f = b := by
      have := (h.homEquiv _ _).apply_symm_apply b
      rwa [Adjunction.homEquiv_unit] at this
    rw [Category.assoc, iter_comm hH, ← Category.assoc, hb]
  have all : ∀ (A : C) (t : A ⟶ A), iter t n = iter t m := by
    intro A t
    apply (name_bijective A A).1
    have key : ∀ k, (η ≫ iter ω.str k) ≫ ((h.homEquiv _ ⟨(ihom A).obj A, (ihom A).map t⟩).symm
        (name (𝟙 A))).f = name (iter t k) := by
      intro k
      rw [free]
      change name (𝟙 A) ≫ iter ((ihom A).map t) k = _
      rw [← map_iter]
      simp [name, MonoidalClosed.curry_natural_right]
    rw [← key n, ← key m]
    exact congrArg (· ≫ _) he'
  have thin : ∀ {X Y : C} (f g : X ⟶ Y), f = g := by
    rcases Nat.lt_or_gt_of_ne hnm with hlt | hlt
    · exact thin_of_iter (d := m - n) (by omega) fun A t => by
        rw [all A t]; congr 1; omega
    · exact thin_of_iter (d := n - m) (by omega) fun A t => by
        rw [← all A t]; congr 1; omega
  exact he (thin e (𝟙 B))

end CartesianClosed

/-! ## Section 3: hyperdoctrines -/

section Hyperdoctrine

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]

/-- Page 12: `ϕΣ(f.g) = (ϕΣf)Σg` up to an invertible deduction. -/
theorem exists_comp (D : ExistentialDoctrine T) {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (D.exists (f ≫ g) ≅ D.exists f ⋙ D.exists g) :=
  ⟨D.existsComp f g⟩

/-- Page 12: `ϕΠ(f.g) = (ϕΠf)Πg` up to an invertible deduction. -/
theorem forall_comp [MonoidalClosed T] (D : Hyperdoctrine T) {X Y Z : T} (f : X ⟶ Y)
    (g : Y ⟶ Z) : Nonempty (D.forall (f ≫ g) ≅ D.forall f ⋙ D.forall g) :=
  ⟨D.forallComp f g⟩

/-- Page 12: existential quantification makes substitution commute with conjunction and truth. -/
theorem subst_conj (D : ExistentialDoctrine T) {X Y : T} (f : X ⟶ Y) (α ψ : D.Attr Y) :
    IsIso (CartesianMonoidalCategory.prodComparison (D.subst f) α ψ) ∧
      IsIso (CartesianMonoidalCategory.terminalComparison (D.subst f)) := by
  have : (D.subst f).IsRightAdjoint := ⟨_, ⟨D.existsAdj f⟩⟩
  exact ⟨inferInstance, inferInstance⟩

/-- Page 12: the graph of the identity on `X`, an attribute of type `X × X`, is reflexive: there
is a proof of its substitution along the diagonal. -/
theorem graph_id_refl (D : ExistentialDoctrine T) (X : T) :
    Nonempty (𝟙_ _ ⟶ (D.subst (lift (𝟙 X) (𝟙 X))).obj (graph D (𝟙 X))) :=
  ⟨(D.existsAdj _).unit.app _⟩

/-- Page 13: in a doctrine whose attributes are subsets and whose substitution is inverse
image, existential quantification is forced to be the direct image. -/
theorem exists_eq_image {X Y : Type u} (f : X → Y) (E : Set X ⥤ Set Y)
    (h : E ⊣ (show Monotone (f ⁻¹' ·) from fun _ _ h => Set.preimage_mono h).functor)
    (φ : Set X) : E.obj φ = f '' φ := by
  apply le_antisymm
  · exact leOfHom ((h.homEquiv _ _).symm (homOfLE (Set.subset_preimage_image f φ)))
  · exact Set.image_subset_iff.2 (leOfHom (h.unit.app φ))

/-- Page 13: in the same way universal quantification is forced to be `kernImage`: `y` has the
attribute `ϕΠf` when every `x` with `xf = y` has `ϕ`. -/
theorem forall_eq_kernImage {X Y : Type u} (f : X → Y) (E : Set X ⥤ Set Y)
    (h : (show Monotone (f ⁻¹' ·) from fun _ _ h => Set.preimage_mono h).functor ⊣ E)
    (φ : Set X) : E.obj φ = Set.kernImage f φ := by
  apply le_antisymm
  · exact Set.subset_kernImage_iff.2 (leOfHom (h.counit.app φ))
  · exact leOfHom (h.homEquiv _ _ (homOfLE (Set.subset_kernImage_iff.1 le_rfl)))

/-! The hyperdoctrine of families of sets, pages 13 and 14. -/

open Hyperdoctrine

/-- Page 13: a proof of `ϕ` over `X`, a deduction `1_X ⟶ ϕ`, assigns to each `x` a proof of
`x · ϕ`, an element of its set. -/
theorem families_proof {X : Type u} (φ : families.Attr X) :
    Nonempty ((𝟙_ _ ⟶ φ) ≃ ∀ x : X, φ.obj ⟨x⟩) :=
  ⟨{ toFun := fun η x => η.app ⟨x⟩ PUnit.unit
     invFun := fun s => Discrete.natTrans fun x => TypeCat.ofHom fun _ => s x.as
     left_inv := fun η => by apply NatTrans.ext; funext ⟨x⟩; ext ⟨⟩; rfl
     right_inv := fun s => rfl }⟩

/-- Page 13: the fibre `x · ϕ` of `ϕ` over a point `x`, its substitution along `x : 1 ⟶ X`, is
the set of `ϕ` at `x`. -/
theorem families_fibre {X : Type u} (φ : families.Attr X) (x : X) :
    ((families.subst (TypeCat.ofHom fun _ : PUnit => x)).obj φ).obj ⟨⟨⟩⟩ = φ.obj ⟨x⟩ := rfl

/-- Page 13: the set of `ϕΣf` at `y` is the sum of the sets of `ϕ` at the `x` with `xf = y`, so
that a proof of `ϕΣf` assigns to each `y` an `x` with `xf = y` and a proof of `x · ϕ`. -/
theorem families_exists {X Y : Type u} (f : X ⟶ Y) (φ : families.Attr X) (y : Y) :
    ((families.exists f).obj φ).obj ⟨y⟩ = Σ x : {x // f x = y}, φ.obj ⟨x.1⟩ := rfl

/-- Page 13: the set of `ϕΠf` at `y` is the product of the sets of `ϕ` at the `x` with
`xf = y`. -/
theorem families_forall {X Y : Type u} (f : X ⟶ Y) (φ : families.Attr X) (y : Y) :
    ((families.forall f).obj φ).obj ⟨y⟩ = ∀ x : {x // f x = y}, φ.obj ⟨x.1⟩ := rfl

/-- Page 13: with the axiom of choice, taking the support, the direct image of a set over `X`,
commutes with substitution, truth, conjunction, implication and both quantifiers: it is a
morphism from the families hyperdoctrine to the subsets hyperdoctrine. -/
theorem support_preserves {X Y : Type u} (f : X ⟶ Y) (φ φ' : families.Attr X)
    (ψ : families.Attr Y) :
    support ((families.subst f).obj ψ) = f ⁻¹' support ψ ∧
    support (𝟙_ (families.Attr X)) = Set.univ ∧
    support (φ ⊗ φ') = support φ ∩ support φ' ∧
    support ((ihom φ).obj φ') = support φ ⇨ support φ' ∧
    support ((families.exists f).obj φ) = f '' support φ ∧
    support ((families.forall f).obj φ) = Set.kernImage f (support φ) := by
  refine ⟨rfl, Set.eq_univ_of_forall fun _ => ⟨PUnit.unit⟩, ?_, ?_, ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨p⟩ => ⟨⟨p.1⟩, ⟨p.2⟩⟩, fun ⟨⟨a⟩, ⟨b⟩⟩ => ⟨(a, b)⟩⟩
  · ext x
    simp only [himp_eq, Set.sup_eq_union, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨θ⟩
      by_cases ha : x ∈ support φ
      · exact Or.inl ⟨θ.app ⟨x⟩ (𝟙 _) ha.some⟩
      · exact Or.inr ha
    · rintro (hb | ha)
      · exact ⟨⟨fun d u => TypeCat.ofHom fun _ => φ'.map u hb.some, fun v w => by
          ext
          change (φ'.map (w ≫ v)) _ = _
          erw [Functor.map_comp]
          rfl⟩⟩
      · exact ⟨⟨fun d u => TypeCat.ofHom fun a =>
          (ha ⟨φ.map (eqToHom (Discrete.ext (Discrete.eq_of_hom u)).symm) a⟩).elim,
          fun v u => by
            ext z
            exact (ha ⟨φ.map (eqToHom (Discrete.ext (Discrete.eq_of_hom u)).symm) z⟩).elim⟩⟩
  · ext y
    exact ⟨fun ⟨⟨⟨x, hx⟩, a⟩⟩ => ⟨x, ⟨a⟩, hx⟩, fun ⟨x, ⟨a⟩, hx⟩ => ⟨⟨⟨x, hx⟩, a⟩⟩⟩
  · ext y
    exact ⟨fun ⟨g⟩ x hx => ⟨g ⟨x, hx⟩⟩, fun h => ⟨fun x => (h x.2).some⟩⟩

/-- Page 13: every family `ψ` over `Y` is `1_X Σf` for some `f : X ⟶ Y`, up to isomorphism. Weaker
than the paper, which says `X` and `f` are unique: the paper's uniqueness is up to isomorphism over
`Y`, and that is not stated. -/
theorem families_exists_one {Y : Type u} (ψ : families.Attr Y) :
    ∃ (X : Type u) (f : X ⟶ Y), Nonempty ((families.exists f).obj (𝟙_ _) ≅ ψ) :=
  ⟨Σ y : Y, ψ.obj ⟨y⟩, TypeCat.ofHom Sigma.fst, ⟨Discrete.natIso fun ⟨y⟩ => Equiv.toIso
    { toFun := fun p => ψ.map (Discrete.eqToHom p.1.2) p.1.1.2
      invFun := fun a => ⟨⟨⟨y, a⟩, rfl⟩, PUnit.unit⟩
      left_inv := by
        rintro ⟨⟨⟨y', a⟩, h⟩, ⟨⟩⟩
        obtain rfl : y' = y := h
        exact Sigma.ext (Subtype.ext (Sigma.ext rfl
          (heq_of_eq (Families.map_eqToHom_self ψ _ _ a)))) HEq.rfl
      right_inv := fun a => Families.map_eqToHom_self ψ _ _ a }⟩⟩

/-- Page 14: conjunction is not idempotent, the diagonal `ϕ ⟶ ϕ ∧ ϕ` need not be invertible. -/
theorem families_conj_not_idempotent :
    ∃ φ : families.Attr PUnit.{u + 1}, ¬IsIso (lift (𝟙 φ) (𝟙 φ)) := by
  let φ : families.Attr PUnit.{u + 1} := (Functor.const _).obj (ULift.{u} Bool)
  refine ⟨φ, fun h => ?_⟩
  have h1 := @IsIso.inv_hom_id _ _ _ _ (lift (𝟙 φ) (𝟙 φ)) h
  have e : fst φ φ = snd φ φ := by
    calc fst φ φ = (inv (lift (𝟙 φ) (𝟙 φ)) ≫ lift (𝟙 φ) (𝟙 φ)) ≫ fst φ φ := by
          rw [h1, Category.id_comp]
      _ = (inv (lift (𝟙 φ) (𝟙 φ)) ≫ lift (𝟙 φ) (𝟙 φ)) ≫ snd φ φ := by simp
      _ = snd φ φ := by rw [h1, Category.id_comp]
  have := congrArg (fun g => g.app ⟨⟨⟩⟩ ((⟨false⟩, ⟨true⟩) : ULift.{u} Bool × ULift.{u} Bool)) e
  change (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ at this
  simp at this

/-- Page 14: in the hyperdoctrine of small categories, the implication `α ⇒ ψ` of two functors
`B ⥤ Type` is at `A` the set of natural transformations `h^A × α ⟶ ψ`, with `h^A` the functor
represented by `A`. -/
theorem categories_implication {B : Cat.{u, u}} (α ψ : categories.Attr B) (A : B) :
    Nonempty (((ihom α).obj ψ).obj A ≃ (α ⊗ coyoneda.obj (op A) ⟶ ψ)) :=
  ⟨Functor.homObjEquiv α ψ (coyoneda.obj (op A))⟩

/-! ## Section 4: globalized Galois connections -/

/-- Page 14: a Galois connection between two posets is an adjoint situation between them as
categories, Mathlib's `GaloisConnection.adjunction` and `Adjunction.gc`. The paper's Galois
connections are contravariant: take `α` to be an order dual. -/
theorem galoisConnection_iff {α β : Type u} [Preorder α] [Preorder β] {l : α → β} {r : β → α}
    (hl : Monotone l) (hr : Monotone r) :
    GaloisConnection l r ↔ Nonempty (hl.functor ⊣ hr.functor) := by
  exact ⟨fun gc => ⟨gc.adjunction⟩, fun ⟨h⟩ => h.gc⟩

/-- Page 15: global sections and `Spec` are adjoint, `Γ ⊣ Spec` between schemes and the opposite of
commutative rings. The paper has algebras over a field `k`; this is over `ℤ`. This is the absolute
analogue, not the theorem relative to a field. -/
theorem spec_adjunction :
    Nonempty (AlgebraicGeometry.Scheme.Γ.rightOp ⊣ AlgebraicGeometry.Scheme.Spec.{u}) :=
  ⟨AlgebraicGeometry.ΓSpec.adjunction⟩

end Hyperdoctrine

end DisCoLean.Statements.LawvereAdjointness
