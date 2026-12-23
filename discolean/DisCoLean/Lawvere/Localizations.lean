import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Retract
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! # Ideals of a category and essential localizations

The definitions of G. M. Kelly and F. W. Lawvere, *On the complete lattice of essential
localizations* (Bull. Soc. Math. Belg. 41, 1989), §2 and §4, which the later papers on graphic
toposes use: an essential localization of a category, an ideal of a small category, an idempotent
ideal, and the ideal of the morphisms that factor through a set of objects.

The paper's `[Aᵒᵖ, Set]` is `Cᵒᵖ ⥤ Type v` here, for a small category `C`. A subcategory is an
`ObjectProperty`, full by construction, and replete when it is closed under isomorphisms.
-/

open CategoryTheory Limits

universe w v u

namespace DisCoLean.Lawvere.Localizations

/-- §2: the full replete subcategory `B` of `A` is an essential localization when its inclusion
has a left adjoint `R` that is left exact and has a left adjoint itself. -/
structure IsEssentialLocalization {A : Type u} [Category.{v} A] (B : ObjectProperty A) : Prop where
  replete : B.IsClosedUnderIsomorphisms
  reflective : B.ι.IsRightAdjoint
  leftExact : PreservesFiniteLimits (Functor.leftAdjoint B.ι)
  essential : (Functor.leftAdjoint B.ι).IsRightAdjoint

/-- §4: an ideal of `C`, a class of morphisms closed under composition with any morphism on either
side. The paper builds it as a right ideal, a sieve on each object, that is also a left one. -/
structure Ideal (C : Type u) [Category.{v} C] where
  /-- The morphisms of the ideal. -/
  mem : MorphismProperty C
  comp_left : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), mem g → mem (f ≫ g)
  comp_right : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), mem f → mem (f ≫ g)

variable {C : Type u} [Category.{v} C]

instance : PartialOrder (Ideal C) :=
  PartialOrder.lift Ideal.mem fun I J h => by cases I; cases J; cases h; rfl

/-- §4: the ideal `I` is idempotent, `I = I²`, when every morphism of `I` is a composite of two
morphisms of `I`. -/
def Ideal.Idempotent (I : Ideal C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), I.mem f →
    ∃ (Z : C) (g : X ⟶ Z) (h : Z ⟶ Y), I.mem g ∧ I.mem h ∧ g ≫ h = f

/-- Theorem 4.6: the ideal of the morphisms that factor through some object of `B`. -/
def ofObjects (B : ObjectProperty C) : Ideal C where
  mem _ _ f := ∃ (Z : C) (g : _ ⟶ Z) (h : Z ⟶ _), B Z ∧ g ≫ h = f
  comp_left f _ := fun ⟨Z, g, h, hZ, e⟩ => ⟨Z, f ≫ g, h, hZ, by simp [e]⟩
  comp_right _ k := fun ⟨Z, g, h, hZ, e⟩ => ⟨Z, g, h ≫ k, hZ, by simp [← e]⟩

/-- The ideal of the morphisms that factor through an object of `B` is idempotent. -/
theorem ofObjects_idempotent (B : ObjectProperty C) : (ofObjects B).Idempotent :=
  fun _ _ _ ⟨Z, g, h, hZ, e⟩ =>
    ⟨Z, g, h, ⟨Z, g, 𝟙 Z, hZ, by simp⟩, ⟨Z, 𝟙 Z, h, hZ, by simp⟩, e⟩

/-- The objects whose identity lies in `I`, written `1_A ∈ I` in the proof of Proposition 4.10. -/
def Ideal.objects (I : Ideal C) : ObjectProperty C := fun X => I.mem (𝟙 X)

/-- The ideal of the morphisms that factor through an object whose identity lies in `I` is
contained in `I`. -/
theorem ofObjects_objects_le (I : Ideal C) : ofObjects I.objects ≤ I :=
  fun _ _ _ ⟨_, g, h, hZ, e⟩ => e ▸ I.comp_right g h (by simpa using I.comp_left g _ hZ)

/-- Remark 4.7: two classes of objects give the same ideal exactly when each object of either is a
retract of an object of the other. -/
theorem ofObjects_eq_iff (B B' : ObjectProperty C) :
    ofObjects B = ofObjects B' ↔
      (∀ X, B X → ∃ Y, B' Y ∧ Nonempty (Retract X Y)) ∧
        ∀ Y, B' Y → ∃ X, B X ∧ Nonempty (Retract Y X) := by
  have retract : ∀ {B B' : ObjectProperty C}, (ofObjects B).mem ≤ (ofObjects B').mem →
      ∀ X, B X → ∃ Y, B' Y ∧ Nonempty (Retract X Y) := fun h X hX => by
    obtain ⟨Y, g, k, hY, e⟩ := h (𝟙 X) ⟨X, 𝟙 X, 𝟙 X, hX, by simp⟩
    exact ⟨Y, hY, ⟨⟨g, k, by simpa using e⟩⟩⟩
  have le : ∀ {B B' : ObjectProperty C}, (∀ X, B X → ∃ Y, B' Y ∧ Nonempty (Retract X Y)) →
      (ofObjects B).mem ≤ (ofObjects B').mem := fun h _ _ _ ⟨Z, g, k, hZ, e⟩ => by
    obtain ⟨Y, hY, ⟨r⟩⟩ := h Z hZ
    exact ⟨Y, g ≫ r.i, r.r ≫ k, hY, by simp [← e]⟩
  refine ⟨fun h => ⟨retract (le_of_eq (congrArg Ideal.mem h)),
    retract (le_of_eq (congrArg Ideal.mem h.symm))⟩, fun ⟨h, h'⟩ => le_antisymm (le h) (le h')⟩

/-- An element of a finite monoid has an idempotent power with a positive exponent. -/
theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  wlog lt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 lt) hij.symm)
  have period : ∀ t k, i ≤ k → x ^ (k + t * (j - i)) = x ^ k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro k hk
      have : k + (t + 1) * (j - i) = (k - i) + j + t * (j - i) := by
        rw [Nat.succ_mul]; omega
      rw [this, ih _ (by omega), pow_add, ← e, ← pow_add, Nat.sub_add_cancel hk]
  refine ⟨(i + 1) * (j - i), Nat.mul_pos (Nat.succ_pos i) (by omega), ?_⟩
  rw [← pow_add, period _ _ (le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_right _ (by omega)))]

/-- Theorem 4.4, the sheaf side: a presheaf `X` is an `I`-sheaf when it is orthogonal to the
subpresheaf `I(-, A)` of each representable, i.e. when each family `x_f ∈ X(dom f)`, indexed by
the `f : Z ⟶ A` of `I` and compatible with precomposition, is the restriction of a unique
`x ∈ X(A)`. -/
def Ideal.IsSheaf (I : Ideal C) (X : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ (A : C) (x : ∀ ⦃Z : C⦄ (f : Z ⟶ A), I.mem f → X.obj (Opposite.op Z)),
    (∀ ⦃Z Z' : C⦄ (g : Z' ⟶ Z) (f : Z ⟶ A) (hf : I.mem f),
      x (g ≫ f) (I.comp_left g f hf) = X.map g.op (x f hf)) →
    ∃! a : X.obj (Opposite.op A), ∀ ⦃Z : C⦄ (f : Z ⟶ A) (hf : I.mem f), X.map f.op a = x f hf

/-- The sieve `I(-, A)` of the morphisms of `I` into `A`. -/
def Ideal.sieve (I : Ideal C) (A : C) : Sieve A where
  arrows _ f := I.mem f
  downward_closed hf g := I.comp_left g _ hf

/-- Theorem 4.4, its proof: the Grothendieck topology whose covering sieves on `A` are those that
contain `I(-, A)`. The conditions GT1 and GT2 hold for any ideal; GT3, transitivity, is exactly
the idempotence `I = I²`. -/
def Ideal.topology (I : Ideal C) (hI : I.Idempotent) : GrothendieckTopology C where
  sieves A := {R | I.sieve A ≤ R}
  top_mem' A := (le_top : I.sieve A ≤ ⊤)
  pullback_stable' _ _ _ f hR _ g hg := hR _ (I.comp_right g f hg)
  transitive' _ _ hS R hR _ h hh := by
    obtain ⟨_, g, k, hg, hk, rfl⟩ := hI h hh
    exact hR (hS _ hk) _ hg

/-- A presheaf is a sheaf for the single sieve `I(-, A)` iff each compatible family indexed by
`I(-, A)` comes from a unique element of `X(A)`. -/
theorem Ideal.isSheafFor_sieve_iff (I : Ideal C) (X : Cᵒᵖ ⥤ Type w) (A : C) :
    Presieve.IsSheafFor X (I.sieve A : Presieve A) ↔
      ∀ (x : ∀ ⦃Z : C⦄ (f : Z ⟶ A), I.mem f → X.obj (Opposite.op Z)),
        (∀ ⦃Z Z' : C⦄ (g : Z' ⟶ Z) (f : Z ⟶ A) (hf : I.mem f),
          x (g ≫ f) (I.comp_left g f hf) = X.map g.op (x f hf)) →
        ∃! a : X.obj (Opposite.op A), ∀ ⦃Z : C⦄ (f : Z ⟶ A) (hf : I.mem f),
          X.map f.op a = x f hf := by
  constructor
  · intro h x hx
    exact h (fun _ f hf => x f hf)
      ((Presieve.compatible_iff_sieveCompatible _).2 fun _ _ f g hf => hx g f hf)
  · intro h x hx
    rw [Presieve.compatible_iff_sieveCompatible] at hx
    exact h (fun _ f hf => x f hf) fun _ _ g f hf => hx f g hf

/-- Theorem 4.4, its proof: the `I`-sheaves are exactly the sheaves for the topology of `I`. -/
theorem Ideal.isSheaf_iff (I : Ideal C) (hI : I.Idempotent) (X : Cᵒᵖ ⥤ Type w) :
    I.IsSheaf X ↔ Presieve.IsSheaf (I.topology hI) X := by
  constructor
  · intro h A R hR
    have hS : ∀ B, Presieve.IsSheafFor X (I.sieve B : Presieve B) :=
      fun B => (I.isSheafFor_sieve_iff X B).2 (h B)
    have hR' : I.sieve A ≤ R := hR
    refine Presieve.isSheafFor_subsieve_aux X (S := I.sieve A) (fun _ f hf => hR' f hf) (hS A)
      fun Y f _ => ?_
    intro x t₁ t₂ h₁ h₂
    refine (hS Y).isSeparatedFor.ext fun Z g hg => ?_
    have hgf : (I.sieve A).pullback f g := I.comp_right g f hg
    rw [h₁ g hgf, h₂ g hgf]
  · intro h A
    exact (I.isSheafFor_sieve_iff X A).1 (h (I.sieve A) (le_rfl : I.sieve A ≤ I.sieve A))

/-- The `I`-sheaves are the sheaves, in Mathlib's sense, of the topology of `I`. -/
theorem Ideal.isSheaf_eq {C : Type v} [SmallCategory C] (I : Ideal C) (hI : I.Idempotent) :
    (fun X => I.IsSheaf X : ObjectProperty (Cᵒᵖ ⥤ Type v)) = Presheaf.IsSheaf (I.topology hI) := by
  funext X
  rw [isSheaf_iff_isSheaf_of_type, I.isSheaf_iff hI]

/-- Theorem 4.4, first half without essentiality: the `I`-sheaves of an idempotent ideal form a
localization, a full replete reflective subcategory whose reflector, sheafification, is left
exact. -/
theorem Ideal.isLocalization {C : Type v} [SmallCategory C] (I : Ideal C) (hI : I.Idempotent) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : Cᵒᵖ ⥤ Type v => I.IsSheaf X) ∧
      ∃ _ : (ObjectProperty.ι (fun X : Cᵒᵖ ⥤ Type v => I.IsSheaf X)).IsRightAdjoint,
      PreservesFiniteLimits (Functor.leftAdjoint
        (ObjectProperty.ι (fun X : Cᵒᵖ ⥤ Type v => I.IsSheaf X))) := by
  rw [I.isSheaf_eq hI]
  exact ⟨⟨fun e h => (Presheaf.isSheaf_of_iso_iff e).1 h⟩,
    inferInstanceAs (sheafToPresheaf (I.topology hI) (Type v)).IsRightAdjoint,
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (I.topology hI) (Type v)).leftAdjoint)⟩

/-- Theorem 4.4, the order: for idempotent ideals, `I ≤ J` iff every `I`-sheaf is a `J`-sheaf,
through the topologies, `I ≤ J` iff `J_J ≤ J_I`, and the classifier of `J_I`-closed sieves. -/
theorem Ideal.le_iff_sheaves_le' {C : Type v} [SmallCategory C] (I J : Ideal C)
    (hI : I.Idempotent) (hJ : J.Idempotent) :
    I ≤ J ↔ ∀ X : Cᵒᵖ ⥤ Type v, I.IsSheaf X → J.IsSheaf X := by
  constructor
  · intro hIJ X hX
    rw [J.isSheaf_iff hJ]
    refine Presieve.isSheaf_of_le X (fun A R hR => ?_) ((I.isSheaf_iff hI X).1 hX)
    have hR' : J.sieve A ≤ R := hR
    exact (fun _ f hf => hR' f (hIJ f hf) : I.sieve A ≤ R)
  · intro h
    have hc := classifier_isSheaf (I.topology hI)
    have hc' : Presieve.IsSheaf (J.topology hJ) (Functor.closedSieves (I.topology hI)).toFunctor :=
      (J.isSheaf_iff hJ _).1 (h _ ((I.isSheaf_iff hI _).2 hc))
    have hle := le_topology_of_closedSieves_isSheaf hc'
    intro A B f hf
    exact (hle B (le_rfl : J.sieve B ≤ J.sieve B) : I.sieve B ≤ J.sieve B) f hf

/-- Theorem 4.4, uniqueness: an idempotent ideal is determined by its sheaves. -/
theorem Ideal.eq_of_sheaves_eq {C : Type v} [SmallCategory C] {I J : Ideal C} (hI : I.Idempotent)
    (hJ : J.Idempotent) (h : (fun X : Cᵒᵖ ⥤ Type v => I.IsSheaf X) = fun X => J.IsSheaf X) :
    I = J :=
  le_antisymm ((I.le_iff_sheaves_le' J hI hJ).2 fun X hX => (congrFun h X).mp hX)
    ((J.le_iff_sheaves_le' I hJ hI).2 fun X hX => (congrFun h X).mpr hX)

end DisCoLean.Lawvere.Localizations

namespace DisCoLean.Lawvere.Localizations

open Opposite

variable {C : Type v} [SmallCategory C]

/-- The functor `A ↦ I(-, A)`, the subpresheaf of the representable made of the morphisms of `I`. -/
@[simps]
def Ideal.sieveFunctor (I : Ideal C) : C ⥤ Cᵒᵖ ⥤ Type v where
  obj A := (I.sieve A).functor
  map {A A'} f :=
    { app := fun Z => ↾fun g => ⟨g.1 ≫ f, I.comp_right _ _ g.2⟩
      naturality := fun Z Z' h => by ext g; exact Subtype.ext (Category.assoc _ _ _) }
  map_id A := by ext Z g; exact Subtype.ext (Category.comp_id _)
  map_comp f g := by ext Z h; exact Subtype.ext (Category.assoc _ _ _).symm

instance (I : Ideal C) : (Presheaf.restrictedULiftYoneda.{v} I.sieveFunctor).IsRightAdjoint :=
  ⟨_, ⟨Presheaf.uliftYonedaAdjunction.{v}
    (uliftYoneda.{v}.leftKanExtension I.sieveFunctor) (uliftYoneda.leftKanExtensionUnit _)⟩⟩

/-- If `F ⋙ i` is a right adjoint for a fully faithful `i`, so is `F`. -/
theorem isRightAdjoint_of_comp {A B : Type*} [Category A] [Category B] (F : A ⥤ B) (i : B ⥤ A)
    (hi : i.FullyFaithful) [(F ⋙ i).IsRightAdjoint] : F.IsRightAdjoint :=
  ⟨_, ⟨Adjunction.restrictFullyFaithful (Adjunction.ofIsRightAdjoint (F ⋙ i)) hi
    (Functor.FullyFaithful.id A) (L := i ⋙ (F ⋙ i).leftAdjoint) (Iso.refl _) (Iso.refl _)⟩⟩

section Plus

variable (I : Ideal C) (hI : I.Idempotent)

/-- `I(-, A)`, the least cover of `A` for the topology of `I`. -/
def Ideal.cover (A : C) : (I.topology hI).Cover A := ⟨I.sieve A, (le_rfl : I.sieve A ≤ I.sieve A)⟩

theorem Ideal.cover_le {A : C} (S : (I.topology hI).Cover A) : I.cover hI A ≤ S := S.2

variable {I hI}

/-- A map `I(-, A) ⟶ X` as a matching family on the least cover. -/
def Ideal.toMeq {X : Cᵒᵖ ⥤ Type v} {A : C} (φ : I.sieveFunctor.obj A ⟶ X) :
    Meq X (I.cover hI A) :=
  ⟨fun i => φ.app (op i.Y) ⟨i.f, i.hf⟩, fun r => by
    have h₁ := NatTrans.naturality_apply φ r.r.g₁.op ⟨r.fst.f, r.fst.hf⟩
    have h₂ := NatTrans.naturality_apply φ r.r.g₂.op ⟨r.snd.f, r.snd.hf⟩
    rw [← h₁, ← h₂]
    congr 1
    exact Subtype.ext r.r.w⟩

/-- A matching family on the least cover as a map `I(-, A) ⟶ X`. -/
def Ideal.ofMeq {X : Cᵒᵖ ⥤ Type v} {A : C} (x : Meq X (I.cover hI A)) :
    I.sieveFunctor.obj A ⟶ X where
  app Z := ↾fun g => x ⟨Z.unop, g.1, g.2⟩
  naturality Z Z' h := by
    ext g
    have e : X.map (𝟙 Z'.unop).op (x ⟨Z'.unop, h.unop ≫ g.1, I.comp_left _ _ g.2⟩) =
        X.map h.unop.op (x ⟨Z.unop, g.1, g.2⟩) :=
      x.condition (GrothendieckTopology.Cover.Relation.mk'
        (fst := ⟨Z'.unop, h.unop ≫ g.1, I.comp_left _ _ g.2⟩) (snd := ⟨Z.unop, g.1, g.2⟩)
        ⟨Z'.unop, 𝟙 _, h.unop, by simp⟩)
    rw [op_id, X.map_id] at e
    exact e

theorem Ideal.toMeq_ofMeq {X : Cᵒᵖ ⥤ Type v} {A : C} (x : Meq X (I.cover hI A)) :
    Ideal.toMeq (Ideal.ofMeq x) = x := rfl

theorem Ideal.ofMeq_toMeq {X : Cᵒᵖ ⥤ Type v} {A : C} (φ : I.sieveFunctor.obj A ⟶ X) :
    Ideal.ofMeq (Ideal.toMeq (hI := hI) φ) = φ := rfl

theorem Ideal.mk_injective {X : Cᵒᵖ ⥤ Type v} {A : C} {x y : Meq X (I.cover hI A)}
    (h : GrothendieckTopology.Plus.mk x = GrothendieckTopology.Plus.mk y) : x = y := by
  obtain ⟨W, h₁, h₂, e⟩ := (GrothendieckTopology.Plus.eq_mk_iff_exists x y).1 h
  ext i
  have := congrArg (fun z : Meq X W => z ⟨i.Y, i.f, I.cover_le hI W _ i.hf⟩) e
  exact this

theorem Ideal.mk_surjective {X : Cᵒᵖ ⥤ Type v} {A : C}
    (z : ToType (((I.topology hI).plusObj X).obj (op A))) :
    ∃ x : Meq X (I.cover hI A), z = GrothendieckTopology.Plus.mk x := by
  obtain ⟨S, y, rfl⟩ := GrothendieckTopology.Plus.exists_rep (J := I.topology hI) z
  refine ⟨y.refine (homOfLE (I.cover_le hI S)),
    (GrothendieckTopology.Plus.eq_mk_iff_exists _ _).2 ?_⟩
  exact ⟨I.cover hI A, homOfLE (I.cover_le hI S), 𝟙 _, rfl⟩

theorem Ideal.res_mk {X : Cᵒᵖ ⥤ Type v} {A A' : C} (f : A' ⟶ A) (φ : I.sieveFunctor.obj A ⟶ X) :
    ((I.topology hI).plusObj X).map f.op (GrothendieckTopology.Plus.mk (Ideal.toMeq (hI := hI) φ)) =
      GrothendieckTopology.Plus.mk (Ideal.toMeq (hI := hI) (I.sieveFunctor.map f ≫ φ)) := by
  rw [GrothendieckTopology.Plus.res_mk_eq_mk_pullback, GrothendieckTopology.Plus.eq_mk_iff_exists]
  exact ⟨I.cover hI A', homOfLE (I.cover_le hI _), 𝟙 _, rfl⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem Ideal.plusMap_mk {X Y : Cᵒᵖ ⥤ Type v} {A : C} (η : X ⟶ Y) (x : Meq X (I.cover hI A)) :
    ((I.topology hI).plusMap η).app (op A) (GrothendieckTopology.Plus.mk x) =
      GrothendieckTopology.Plus.mk (Ideal.toMeq (hI := hI) (Ideal.ofMeq x ≫ η)) := by
  dsimp [GrothendieckTopology.Plus.mk, GrothendieckTopology.plusMap]
  erw [← CategoryTheory.comp_apply, ι_colimMap, CategoryTheory.comp_apply]
  congr 1
  refine (Meq.equiv Y (I.cover hI A)).injective ?_
  rw [Equiv.apply_symm_apply]
  ext i
  rw [Meq.equiv_apply]
  have h : ((I.topology hI).diagramNatTrans η A).app (op (I.cover hI A)) ≫
      Multiequalizer.ι ((I.cover hI A).index Y) i =
      Multiequalizer.ι ((I.cover hI A).index X) i ≫ η.app (op i.Y) := by
    simp [GrothendieckTopology.diagramNatTrans_app]
  have := ConcreteCategory.congr_hom h ((Meq.equiv X (I.cover hI A)).symm x)
  erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at this
  erw [this, Meq.equiv_symm_eq_apply]
  rfl

variable (I hI) in
/-- At each presheaf `X`, `X⁺(A) = Hom(I(-, A), X)`: `I(-, A)` is the least cover of `A`, so the
colimit over the covers is the value at it. -/
noncomputable def Ideal.plusIsoApp (X : Cᵒᵖ ⥤ Type v) :
    (Presheaf.restrictedULiftYoneda.{v} I.sieveFunctor).obj X ≅ (I.topology hI).plusObj X :=
  NatIso.ofComponents
    (fun A => (Equiv.ofBijective
      (fun u : ULift.{v} (I.sieveFunctor.obj A.unop ⟶ X) =>
        (GrothendieckTopology.Plus.mk (Ideal.toMeq (hI := hI) u.down) :
          ToType (((I.topology hI).plusObj X).obj A)))
      ⟨fun u u' h => ULift.ext (congrArg Ideal.ofMeq (Ideal.mk_injective h)),
        fun z => by
          obtain ⟨x, hx⟩ := Ideal.mk_surjective z
          exact ⟨⟨Ideal.ofMeq x⟩, hx.symm⟩⟩).toIso)
    (fun {A A'} f => by
      ext u
      exact (Ideal.res_mk f.unop u.down).symm)

theorem Ideal.plusIsoApp_hom {X : Cᵒᵖ ⥤ Type v} {A : Cᵒᵖ}
    (u : ((Presheaf.restrictedULiftYoneda.{v} I.sieveFunctor).obj X).obj A) :
    (I.plusIsoApp hI X).hom.app A u = GrothendieckTopology.Plus.mk (Ideal.toMeq (hI := hI) u.down) :=
  rfl

theorem Ideal.plusIsoApp_hom' {X : Cᵒᵖ ⥤ Type v} {A : Cᵒᵖ}
    (u : ULift.{v} (I.sieveFunctor.obj A.unop ⟶ X)) :
    (I.plusIsoApp hI X).hom.app A u = GrothendieckTopology.Plus.mk (Ideal.toMeq (hI := hI) u.down) :=
  rfl

variable (I hI) in
/-- The plus construction of the topology of `I` is `X ↦ Hom(I(-, ·), X)`. -/
noncomputable def Ideal.plusIso :
    Presheaf.restrictedULiftYoneda.{v} I.sieveFunctor ≅ (I.topology hI).plusFunctor (Type v) :=
  NatIso.ofComponents (I.plusIsoApp hI) (fun {X Y} η => by
    ext A u
    simp only [NatTrans.comp_app, Presheaf.restrictedULiftYoneda_map_app]
    change (I.plusIsoApp hI Y).hom.app A ⟨u.down ≫ η⟩ =
      ((I.topology hI).plusMap η).app A ((I.plusIsoApp hI X).hom.app A u)
    rw [Ideal.plusIsoApp_hom', Ideal.plusIsoApp_hom, Ideal.plusMap_mk, Ideal.ofMeq_toMeq])

variable (I hI) in
/-- Sheafification for the topology of an idempotent ideal has a left adjoint. -/
theorem Ideal.presheafToSheaf_isRightAdjoint :
    (presheafToSheaf (I.topology hI) (Type v)).IsRightAdjoint := by
  have : ((I.topology hI).plusFunctor (Type v)).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (I.plusIso hI)
  have : ((I.topology hI).sheafification (Type v)).IsRightAdjoint := by
    unfold GrothendieckTopology.sheafification; infer_instance
  have : (presheafToSheaf (I.topology hI) (Type v) ⋙
      sheafToPresheaf (I.topology hI) (Type v)).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (plusPlusFunctorIsoSheafification (I.topology hI) (Type v))
  exact isRightAdjoint_of_comp _ _ (fullyFaithfulSheafToPresheaf _ _)

end Plus

end DisCoLean.Lawvere.Localizations

namespace DisCoLean.Lawvere.Localizations

variable {C : Type u} [Category.{v} C]

/-- Theorem 4.4: an idempotent ideal `I` of a small category `C` gives the essential localization
of `Cᵒᵖ ⥤ Type v` made of its sheaves: a localization (`Ideal.isLocalization`) whose reflector,
sheafification, has a further left adjoint (`Ideal.presheafToSheaf_isRightAdjoint`), since
`I(-, A)` is the least cover of `A` and the plus construction is `X ↦ Hom(I(-, ·), X)`. -/
theorem Ideal.isEssentialLocalization {C : Type v} [SmallCategory C] (I : Ideal C)
    (hI : I.Idempotent) : IsEssentialLocalization (fun X : Cᵒᵖ ⥤ Type v => I.IsSheaf X) := by
  obtain ⟨h₁, h₂, h₃⟩ := I.isLocalization hI
  refine { replete := h₁, reflective := h₂, leftExact := h₃, essential := ?_ }
  have := I.presheafToSheaf_isRightAdjoint hI
  revert h₂ h₃ h₁
  rw [I.isSheaf_eq hI]
  intro h₁ h₂ h₃
  exact Functor.isRightAdjoint_of_iso
    ((Adjunction.ofIsRightAdjoint _).leftAdjointUniq (sheafificationAdjunction _ _)).symm

end DisCoLean.Lawvere.Localizations

namespace DisCoLean.Lawvere.Localizations

open Opposite

/-! The ideal of an essential localization `B`, with reflector `L ⊣ ι` and `M ⊣ L`: `f : X ⟶ A` is
in it when `f = φ(x)` for some `φ : M Q ⟶ C(-, A)` with `Q` in `B`. Then `L` inverts a sieve on
`A` iff the sieve contains `I(-, A)`, which is Kelly and Lawvere's Theorem 4.2 that each `J(A)` has
a least sieve. -/

variable {C : Type v} [SmallCategory C] (B : ObjectProperty (Cᵒᵖ ⥤ Type v))
  [B.ι.IsRightAdjoint] [B.ι.leftAdjoint.IsRightAdjoint]

namespace Essential

/-- The adjunction `M ⊣ L`, for the reflector `L` and its left adjoint `M`. -/
noncomputable abbrev adjM := Adjunction.ofIsRightAdjoint B.ι.leftAdjoint

/-- If `L` inverts `f`, then composing with `f` is a bijection on maps out of `M Q`. -/
theorem comp_bijective {Y Z : Cᵒᵖ ⥤ Type v} (f : Y ⟶ Z) [IsIso (B.ι.leftAdjoint.map f)]
    (Q : B.FullSubcategory) :
    Function.Bijective fun ψ : B.ι.leftAdjoint.leftAdjoint.obj Q ⟶ Y => ψ ≫ f := by
  have e : (fun ψ : B.ι.leftAdjoint.leftAdjoint.obj Q ⟶ Y => ψ ≫ f) =
      ((adjM B).homEquiv Q Z).symm ∘ (fun φ => φ ≫ B.ι.leftAdjoint.map f) ∘
        (adjM B).homEquiv Q Y := by
    funext ψ
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right_symm,
      Equiv.symm_apply_apply]
  rw [e]
  refine ((adjM B).homEquiv Q Z).symm.bijective.comp
    (Function.Bijective.comp ?_ ((adjM B).homEquiv Q Y).bijective)
  exact (Function.bijective_iff_has_inverse).2 ⟨fun φ => φ ≫ inv (B.ι.leftAdjoint.map f),
    fun φ => by simp, fun φ => by simp⟩

/-- The least covering sieves: `f : X ⟶ A` is in the ideal when it is `φ(x)` for some
`φ : M Q ⟶ C(-, A)`. -/
def ideal : Ideal C where
  mem X A f := ∃ (Q : B.FullSubcategory)
    (φ : B.ι.leftAdjoint.leftAdjoint.obj Q ⟶ yoneda.obj A)
    (x : (B.ι.leftAdjoint.leftAdjoint.obj Q).obj (op X)), φ.app (op X) x = f
  comp_left g f := fun ⟨Q, φ, x, e⟩ => ⟨Q, φ, (B.ι.leftAdjoint.leftAdjoint.obj Q).map g.op x, by
    rw [NatTrans.naturality_apply φ, e]; rfl⟩
  comp_right f g := fun ⟨Q, φ, x, e⟩ => ⟨Q, φ ≫ yoneda.map g, x, by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, e]; rfl⟩

/-- `L` inverts the inclusion of a sieve `S` on `A` iff `S` contains the least sieve `I(-, A)`. -/
theorem isIso_iff_le {A : C} (S : Sieve A) :
    IsIso (B.ι.leftAdjoint.map S.functorInclusion) ↔ (ideal B).sieve A ≤ S := by
  constructor
  · intro _ X f ⟨Q, φ, x, e⟩
    obtain ⟨ψ, rfl⟩ := (comp_bijective B S.functorInclusion Q).2 φ
    rw [← e]
    exact (ψ.app (op X) x).2
  · intro h
    refine isIso_of_yoneda_map_bijective _ fun Q => ?_
    have e : (fun x : Q ⟶ B.ι.leftAdjoint.obj S.functor =>
        x ≫ B.ι.leftAdjoint.map S.functorInclusion) =
        (adjM B).homEquiv Q _ ∘ (fun ψ => ψ ≫ S.functorInclusion) ∘
          ((adjM B).homEquiv Q _).symm := by
      funext x
      simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right,
        Equiv.apply_symm_apply]
    rw [e]
    refine ((adjM B).homEquiv Q _).bijective.comp
      (Function.Bijective.comp ⟨fun ψ ψ' h => (cancel_mono _).1 h, fun φ => ?_⟩
        ((adjM B).homEquiv Q _).symm.bijective)
    refine ⟨{ app X := ↾fun x => ⟨φ.app X x, h _ ⟨Q, φ, x, rfl⟩⟩
              naturality X Y g := by
                ext x
                exact Subtype.ext (by exact NatTrans.naturality_apply φ g x) }, ?_⟩
    ext X x
    rfl

/-- The adjunction `L ⊣ ι` of the localization. -/
noncomputable abbrev adjL := Adjunction.ofIsRightAdjoint B.ι

omit [B.ι.leftAdjoint.IsRightAdjoint] in
/-- Every object of `B` is a sheaf for the sieve `S` iff `L` inverts its inclusion. -/
theorem forall_isSheafFor_iff {A : C} (S : Sieve A) :
    (∀ P, B P → Presieve.IsSheafFor P (S : Presieve A)) ↔
      IsIso (B.ι.leftAdjoint.map S.functorInclusion) := by
  have key : ∀ T : B.FullSubcategory,
      Function.Bijective (fun x : B.ι.leftAdjoint.obj (yoneda.obj A) ⟶ T =>
        B.ι.leftAdjoint.map S.functorInclusion ≫ x) ↔ Presieve.IsSheafFor T.obj (S : Presieve A) := by
    intro T
    have e : (fun x : B.ι.leftAdjoint.obj (yoneda.obj A) ⟶ T =>
        B.ι.leftAdjoint.map S.functorInclusion ≫ x) =
        ((adjL B).homEquiv _ T).symm ∘ (fun h : yoneda.obj A ⟶ B.ι.obj T =>
          S.functorInclusion ≫ h) ∘ (adjL B).homEquiv _ T := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, ← Adjunction.homEquiv_naturality_left,
        Equiv.symm_apply_apply]
    rw [e, Equiv.comp_bijective, Equiv.bijective_comp,
      Presieve.isSheafFor_iff_yonedaSheafCondition, Function.bijective_iff_existsUnique]
    rfl
  rw [isIso_iff_coyoneda_map_bijective]
  exact ⟨fun h T => (key T).2 (h _ T.property), fun h P hP => (key ⟨P, hP⟩).1 (h _)⟩

/-- The finest topology for which every object of `B` is a sheaf covers `A` by the sieves that
contain `I(-, A)`. -/
theorem mem_finestTopology_iff {A : C} (S : Sieve A) :
    S ∈ Sheaf.finestTopology {P | B P} A ↔ (ideal B).sieve A ≤ S := by
  constructor
  · intro h
    exact (isIso_iff_le B S).1 ((forall_isSheafFor_iff B S).1 fun P hP =>
      Sheaf.sheaf_for_finestTopology _ hP S h)
  · intro h
    refine Sheaf.mem_finestTopology_of_forall_isSheafFor fun P hP Y f => ?_
    refine (forall_isSheafFor_iff B _).2 ((isIso_iff_le B _).2 fun Z g hg => ?_) P hP
    exact h _ ((ideal B).comp_right g f hg)

/-- The ideal of least covering sieves is idempotent, by the transitivity of the finest topology. -/
theorem ideal_idempotent : (ideal B).Idempotent := by
  intro X Y f hf
  let S : Sieve Y :=
    { arrows Z f := ∃ (W : C) (g : Z ⟶ W) (h : W ⟶ Y), (ideal B).mem g ∧ (ideal B).mem h ∧
        g ≫ h = f
      downward_closed := fun ⟨W, g, h, hg, hh, e⟩ k =>
        ⟨W, k ≫ g, h, (ideal B).comp_left k g hg, hh, by rw [Category.assoc, e]⟩ }
  have hS : S ∈ Sheaf.finestTopology {P | B P} Y := by
    refine (Sheaf.finestTopology {P | B P}).transitive
      ((mem_finestTopology_iff B _).2 le_rfl) S fun Z h hh => ?_
    exact (mem_finestTopology_iff B _).2 fun W g hg => ⟨Z, g, h, hg, hh, rfl⟩
  exact (mem_finestTopology_iff B S).1 hS f hf

/-- The topology of the ideal is the finest topology for which every object of `B` is a sheaf. -/
theorem topology_eq : (ideal B).topology (ideal_idempotent B) = Sheaf.finestTopology {P | B P} :=
  GrothendieckTopology.ext (funext fun _ => Set.ext fun S => (mem_finestTopology_iff B S).symm)

/-- A sheaf for the finest topology for which every object of `B` is a sheaf lies in `B`: the unit
`X ⟶ ι L X` is inverted by `L`, hence locally bijective, hence an isomorphism of sheaves. -/
theorem mem_of_isSheaf [B.IsClosedUnderIsomorphisms] (X : Cᵒᵖ ⥤ Type v)
    (hX : Presieve.IsSheaf (Sheaf.finestTopology {P | B P}) X) : B X := by
  let J := Sheaf.finestTopology {P | B P}
  let η : X ⟶ B.ι.obj (B.ι.leftAdjoint.obj X) := (adjL B).unit.app X
  have hY : Presieve.IsSheaf J (B.ι.obj (B.ι.leftAdjoint.obj X)) :=
    Sheaf.sheaf_for_finestTopology _ (B.ι.leftAdjoint.obj X).property
  let F : Sheaf J (Type v) := ⟨X, (isSheaf_iff_isSheaf_of_type J X).2 hX⟩
  let G : Sheaf J (Type v) := ⟨_, (isSheaf_iff_isSheaf_of_type J _).2 hY⟩
  let φ : F ⟶ G := (fullyFaithfulSheafToPresheaf J _).preimage (X := F) (Y := G) η
  have hφ : (sheafToPresheaf J _).map φ = η := (fullyFaithfulSheafToPresheaf J _).map_preimage (X := F) (Y := G) η
  have inj : Presheaf.IsLocallyInjective J ((sheafToPresheaf J _).map φ) := by
    rw [hφ]
    refine ⟨fun {U} x y h => (mem_finestTopology_iff B _).2 fun V f ⟨Q, ψ, z, e⟩ => ?_⟩
    have := (comp_bijective B η Q).1 (a₁ := ψ ≫ yonedaEquiv.symm x)
      (a₂ := ψ ≫ yonedaEquiv.symm y) (by
        simp only [Category.assoc, yonedaEquiv_symm_naturality_right]
        exact congrArg (fun t => ψ ≫ yonedaEquiv.symm t) h)
    have := congrArg (fun t => t.app (op V) z) this
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, e] at this
    erw [yonedaEquiv_symm_app_apply, yonedaEquiv_symm_app_apply] at this
    exact this
  have surj : Presheaf.IsLocallySurjective J ((sheafToPresheaf J _).map φ) := by
    rw [hφ]
    refine ⟨fun {U} s => (mem_finestTopology_iff B _).2 fun V f ⟨Q, ψ, z, e⟩ => ?_⟩
    obtain ⟨χ, hχ⟩ := (comp_bijective B η Q).2 (ψ ≫ yonedaEquiv.symm s)
    refine ⟨χ.app (op V) z, ?_⟩
    have := congrArg (fun t => t.app (op V) z) hχ
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, e] at this
    exact this
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨inj, surj⟩
  have : IsIso η := hφ ▸ inferInstance
  exact B.prop_of_iso (asIso η).symm (B.ι.leftAdjoint.obj X).property

end Essential

omit [B.ι.IsRightAdjoint] [B.ι.leftAdjoint.IsRightAdjoint] in
/-- Theorem 4.4, existence: every essential localization of `Cᵒᵖ ⥤ Type v` is made of the sheaves
of an idempotent ideal, the least covering sieves of `Essential.ideal`. -/
theorem IsEssentialLocalization.exists_ideal (hB : IsEssentialLocalization B) :
    ∃ I : Ideal C, I.Idempotent ∧ B = fun X => I.IsSheaf X := by
  have := hB.reflective
  have := hB.essential
  have := hB.replete
  refine ⟨Essential.ideal B, Essential.ideal_idempotent B, funext fun X => propext ?_⟩
  rw [Ideal.isSheaf_iff _ (Essential.ideal_idempotent B), Essential.topology_eq]
  exact ⟨fun h => Sheaf.sheaf_for_finestTopology _ h, Essential.mem_of_isSheaf B X⟩

end DisCoLean.Lawvere.Localizations

namespace DisCoLean.Lawvere.Localizations

variable {C : Type u} [Category.{v} C]

/-- Theorem 4.4: every essential localization of `Cᵒᵖ ⥤ Type v` is made of the sheaves of exactly
one idempotent ideal: existence from `IsEssentialLocalization.exists_ideal`, uniqueness from
`Ideal.eq_of_sheaves_eq`. -/
theorem IsEssentialLocalization.exists_unique_ideal {C : Type v} [SmallCategory C]
    (B : ObjectProperty (Cᵒᵖ ⥤ Type v)) (hB : IsEssentialLocalization B) :
    ∃! I : Ideal C, I.Idempotent ∧ B = fun X => I.IsSheaf X := by
  obtain ⟨I, hI, hIB⟩ := hB.exists_ideal
  exact ⟨I, ⟨hI, hIB⟩, fun J ⟨hJ, hJB⟩ => Ideal.eq_of_sheaves_eq hJ hI (hJB.symm.trans hIB)⟩

/-- Theorem 4.4: the bijection preserves the order. -/
theorem Ideal.le_iff_sheaves_le {C : Type v} [SmallCategory C] (I J : Ideal C) (hI : I.Idempotent)
    (hJ : J.Idempotent) :
    I ≤ J ↔ ∀ X : Cᵒᵖ ⥤ Type v, I.IsSheaf X → J.IsSheaf X :=
  I.le_iff_sheaves_le' J hI hJ

/-- Proposition 4.10: in a finite category whose idempotents split, every idempotent ideal is the
ideal of the morphisms that factor through an object whose identity lies in it. -/
theorem Ideal.eq_ofObjects {C : Type v} [SmallCategory C] [FinCategory C] [IsIdempotentComplete C]
    (I : Ideal C) (hI : I.Idempotent) : I = ofObjects I.objects := by
  refine le_antisymm (fun X Y f hf => ?_) (ofObjects_objects_le I)
  -- the left factors `p` of `f = p ≫ q` with `p` and `q` in `I`
  let good : (Σ Z : C, X ⟶ Z) → Prop := fun a => I.mem a.2 ∧ ∃ q : a.1 ⟶ Y, I.mem q ∧ a.2 ≫ q = f
  let R : (Σ Z : C, X ⟶ Z) → (Σ Z : C, X ⟶ Z) → Prop :=
    fun a b => ∃ w : a.1 ⟶ b.1, I.mem w ∧ a.2 ≫ w = b.2
  have next : ∀ a, good a → ∃ b, good b ∧ R a b := fun a ⟨hp, q, hq, e⟩ => by
    obtain ⟨Z, u, q', hu, hq', e'⟩ := hI q hq
    exact ⟨⟨Z, a.2 ≫ u⟩, ⟨I.comp_left _ _ hu, q', hq', by simp [e', e]⟩, u, hu, rfl⟩
  have trans : ∀ a b c, R a b → R b c → R a c := fun _ _ _ ⟨w, hw, e⟩ ⟨w', _, e'⟩ =>
    ⟨w ≫ w', I.comp_right _ _ hw, by simp [← e', ← e]⟩
  obtain ⟨Z, u, q, hu, hq, e⟩ := hI f hf
  choose! succ hsucc using next
  let seq : ℕ → Σ Z : C, X ⟶ Z := fun n => succ^[n] ⟨Z, u⟩
  have hgood : ∀ n, good (seq n) := fun n => by
    induction n with
    | zero => exact ⟨hu, q, hq, e⟩
    | succ n ih => simpa [seq, Function.iterate_succ_apply'] using (hsucc _ ih).1
  have hR : ∀ n k, R (seq n) (seq (n + k + 1)) := fun n k => by
    induction k with
    | zero => simpa [seq, Function.iterate_succ_apply'] using (hsucc _ (hgood n)).2
    | succ k ih =>
      refine trans _ _ _ ih ?_
      simpa [seq, Function.iterate_succ_apply', show n + (k + 1) + 1 = n + k + 1 + 1 by omega]
        using (hsucc _ (hgood (n + k + 1))).2
  obtain ⟨i, j, hij, eij⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog lt : i < j generalizing i j
  · exact this j i hij.symm eij.symm (lt_of_le_of_ne (not_lt.1 lt) hij.symm)
  obtain ⟨a, ha⟩ : ∃ a, a = seq i := ⟨_, rfl⟩
  have Raa : R a a := by
    have := hR i (j - i - 1)
    rw [show i + (j - i - 1) + 1 = j by omega, ← eij] at this
    exact ha ▸ this
  obtain ⟨-, q₀, hq₀, e₀⟩ := ha ▸ hgood i
  obtain ⟨w, hw, ew⟩ := Raa
  -- an idempotent power of the loop `w`
  have : Finite (End a.1) := Finite.of_equiv _ End.homEquiv.symm
  obtain ⟨n, hn, idem⟩ := exists_idempotent_pow (End.of w)
  have hpow : ∀ m, 0 < m → I.mem ((End.of w) ^ m).asHom ∧ a.2 ≫ ((End.of w) ^ m).asHom = a.2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simpa using ⟨hw, ew⟩
      · obtain ⟨h1, h2⟩ := ih hm'
        rw [pow_succ, End.mul_asHom]
        exact ⟨I.comp_left _ _ h1, by rw [← Category.assoc, ew, h2]⟩
  obtain ⟨hmem, hfix⟩ := hpow n hn
  set p := ((End.of w) ^ n).asHom
  have pp : p ≫ p = p := by
    have := congrArg End.asHom idem
    simpa [p] using this
  obtain ⟨B, i', e', hie, hei⟩ := IsIdempotentComplete.idempotents_split a.1 p pp
  refine ⟨B, a.2 ≫ e', i' ≫ q₀, ?_, ?_⟩
  · have : i' ≫ p ≫ e' = 𝟙 B := by rw [← hei]; simp [hie]
    change I.mem (𝟙 B)
    exact this ▸ I.comp_left _ _ (I.comp_right _ _ hmem)
  · rw [Category.assoc, reassoc_of% hei, ← Category.assoc, hfix, e₀]

end DisCoLean.Lawvere.Localizations
