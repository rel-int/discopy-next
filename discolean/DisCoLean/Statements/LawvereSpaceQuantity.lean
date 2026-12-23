import DisCoLean.LawvereSpaceQuantity
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Preadditive.OfBiproducts
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! # Categories of space and of quantity

The statements of F. William Lawvere, *Categories of space and of quantity* (1992), by page. The
paper states three facts outright (linear categories carry an addition, toposes are distributive,
the isomorphism classes of a distributive category form a rig) and otherwise defines notions in
prose; the remaining statements are the consequences it draws from them. Left out, as having no
definite mathematical reading in the paper: the philosophical section 0 and the identifications of
non-being and being, the gros/petit distinction, the second (proper) doctrine of quantity, affine
categories, homology and cohomology as quantity types on the homotopy category, the claim that the
truth-value object of a topos with a parameteriser is contractible, and the Aufhebung of dimension
zero.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open DisCoLean DisCoLean.LawvereSpaceQuantity

universe w' w v' v u' u

namespace DisCoLean.Statements.LawvereSpaceQuantity

/-! ## 1. Distributive and linear categories -/

section Distributive

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasBinaryCoproducts C]
  [HasInitial C]

/-- p. 17: "All toposes are distributive", here any cartesian closed category with finite
coproducts, which includes every topos. -/
theorem cartesianClosed_distributive [MonoidalClosed C] : IsDistributive C := by
  have := IsCartesianDistributive.of_isMonoidalLeftDistrib C
  refine { mul_zero := fun X => ?_ }
  have := (ihom.adjunction X).leftAdjoint_preservesColimits
  have h : IsInitial ((tensorLeft X).obj (⊥_ C)) := initialIsInitial.isInitialObj (tensorLeft X)
  exact ⟨⟨h.to _, initial.hom_ext _ _, h.hom_ext _ _⟩⟩

/-- p. 17: the category of sets is distributive. -/
theorem types_distributive : IsDistributive (Type u) := cartesianClosed_distributive

/-- p. 16: the two classes are "mutually exclusive": in a category both distributive and linear,
every object is zero. -/
theorem distributive_linear_trivial [HasBinaryProducts C] [IsDistributive C] [IsLinear C]
    (X : C) : IsZero X := by
  obtain ⟨t⟩ := IsLinear.terminal (C := C)
  have h0 : IsInitial (X ⊗ ⊥_ C) :=
    IsInitial.ofIso initialIsInitial (@asIso _ _ _ _ _ (IsDistributive.mul_zero X))
  have hX : IsInitial X := IsInitial.ofIso h0 ⟨fst X (⊥_ C), lift (𝟙 X) (t.from X), by
    ext
    · simp
    · exact t.hom_ext _ _, by simp⟩
  exact IsLinear.isZero.of_iso (hX.uniqueUpToIso initialIsInitial)

/-- p. 17, the Burnside rig: the isomorphism classes of a distributive category form a
commutative rig under coproduct and product. -/
theorem burnside_rig [IsDistributive C] :
    ∃ _ : CommSemiring (Burnside C),
      (∀ X Y : C, Burnside.mk X + Burnside.mk Y = Burnside.mk (X ⨿ Y))
      ∧ (∀ X Y : C, Burnside.mk X * Burnside.mk Y = Burnside.mk (X ⊗ Y))
      ∧ (0 : Burnside C) = Burnside.mk (⊥_ C) ∧ (1 : Burnside C) = Burnside.mk (𝟙_ C) :=
  ⟨Burnside.commSemiring, Burnside.mk_add, Burnside.mk_mul, Burnside.zero_def, Burnside.one_def⟩

end Distributive

section Linear

variable {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C] [HasBinaryProducts C]

/-- p. 17, after Mac Lane (1950): in a linear category the maps with given domain and codomain
carry a commutative and associative addition over which composition distributes, the zero maps
included. -/
theorem linear_addition [IsLinear C] : ∃ A : ∀ X Y : C, AddCommMonoid (X ⟶ Y),
    IsBilinearAddition A := by
  letI := IsLinear.zeroMorphisms (C := C)
  haveI := IsLinear.hasBinaryBiproducts (C := C)
  exact ⟨fun X Y => SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts X Y,
    fun f g h => SemiadditiveOfBinaryBiproducts.add_comp f g h,
    fun f g h => SemiadditiveOfBinaryBiproducts.comp_add f g h,
    fun h => zero_comp, fun f => comp_zero⟩

/-- p. 17, after Mac Lane: the addition is unique among commutative monoid structures on the
hom-sets over which composition distributes on both sides. Nothing is asked of the zeros:
Eckmann–Hilton makes each unit the zero map (`unique_add`). -/
theorem linear_addition_unique [IsLinear C] (A B : ∀ X Y : C, AddCommMonoid (X ⟶ Y))
    (hA : Distributes (addOf A)) (hB : Distributes (addOf B)) : A = B := by
  letI := IsLinear.zeroMorphisms (C := C)
  haveI := IsLinear.hasBinaryBiproducts (C := C)
  have key : ∀ (A : ∀ X Y : C, AddCommMonoid (X ⟶ Y)), Distributes (addOf A) → ∀ X Y : C,
      addOf A X Y = SemiadditiveOfBinaryBiproducts.leftAdd X Y := fun A hA X Y =>
    (unique_add (addOf A) (fun X Y => (A X Y).zero)
      (fun X Y => letI := A X Y; EckmannHilton.AddZeroClass.IsUnital) hA X Y).1
  funext X Y
  exact AddCommMonoid.ext ((key A hA X Y).trans (key B hB X Y).symm)

/-- p. 17 read literally: the paper asks the addition only to be "commutative and associative",
leaving its unit implicit. Without a unit it is not unique as soon as some map is not zero: the
constant zero operation is commutative, associative and distributes too. -/
theorem linear_addition_needs_unit [IsLinear C] {X Y : C} (f : X ⟶ Y)
    (hf : f ≠ zeroMap (IsLinear.terminal (C := C)).some X Y) :
    ∃ op₁ op₂ : ∀ X Y : C, (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y),
      (∀ X Y (a b : X ⟶ Y), op₁ X Y a b = op₁ X Y b a) ∧
      (∀ X Y (a b c : X ⟶ Y), op₁ X Y (op₁ X Y a b) c = op₁ X Y a (op₁ X Y b c)) ∧
      Distributes op₁ ∧
      (∀ X Y (a b : X ⟶ Y), op₂ X Y a b = op₂ X Y b a) ∧
      (∀ X Y (a b c : X ⟶ Y), op₂ X Y (op₂ X Y a b) c = op₂ X Y a (op₂ X Y b c)) ∧
      Distributes op₂ ∧ op₁ ≠ op₂ := by
  set t := (IsLinear.terminal (C := C)).some
  obtain ⟨A, hac, hca, -, hcz⟩ := linear_addition (C := C)
  have zm : zeroMap t X Y = (A X Y).zero := by
    rw [zeroMap, initial.hom_ext (initial.to Y) (A (⊥_ C) Y).zero]
    exact hcz _
  refine ⟨addOf A, fun X Y _ _ => zeroMap t X Y, fun X Y a b => (A X Y).add_comm a b,
    fun X Y a b c => (A X Y).add_assoc a b c, ⟨fun f g h => hac f g h, fun f g h => hca f g h⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    ⟨fun {X Y Z} _ _ h => show zeroMap t X Y ≫ h = zeroMap t X Z by
        rw [zeroMap, zeroMap, Category.assoc]; congr 1; exact initial.hom_ext _ _,
      fun {X Y Z} f _ _ => show f ≫ zeroMap t Y Z = zeroMap t X Z by
        rw [zeroMap, zeroMap, ← Category.assoc]; congr 1; exact t.hom_ext _ _⟩,
    fun h => hf ?_⟩
  have := congrFun (congrFun (congrFun (congrFun h X) Y) f) (zeroMap t X Y)
  rw [← this, zm]
  exact ((A X Y).add_zero f).symm

end Linear

/-! ## Extensive and intensive quantities -/

section Quantity

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [HasBinaryCoproducts D]
  [HasInitial D] [IsDistributive D] {L : Type u'} [Category.{v'} L] [HasInitial L]
  [HasBinaryCoproducts L] [HasBinaryProducts L] [IsLinear L]

/-- p. 19: a distribution of an extensive type on a sum of two spaces is an arbitrary pair of
distributions, one on each: by coproducts in the domain and the linearity of the codomain. -/
theorem extensive_sum (E : ExtensiveType D L) (X Y : D) :
    Nonempty (E.F.obj (X ⨿ Y) ≅ E.F.obj X ⨯ E.F.obj Y) :=
  ⟨(PreservesColimitPair.iso E.F X Y).symm ≪≫
    @asIso _ _ _ _ (identityMatrix _ _ _) (IsLinear.isIso _ _)⟩

/-- p. 19: the total of the Dirac measure of a weight at a point is the weight. -/
theorem total_dirac (E : ExtensiveType D L) {X : D} (x : 𝟙_ D ⟶ X) :
    E.dirac x ≫ E.total X = 𝟙 _ := by
  rw [ExtensiveType.dirac, ExtensiveType.total, ← E.F.map_comp, toUnit_unique (x ≫ toUnit X) (𝟙 _),
    E.F.map_id]

/-- p. 21: a commutative rig `R` represents an intensive quantity type on sets, the functions to
`R` with substitution by precomposition. -/
theorem represented_intensive (R : Type u) [CommSemiring R] :
    haveI := types_distributive.{u}
    ∃ I : IntensiveType (Type u), I.G = represented R := by
  have := types_distributive.{u}
  refine ⟨⟨represented R, fun X Y => ⟨fun r s h => ?_, fun ab =>
    ⟨fun z => (coprod.desc (TypeCat.ofHom ab.1) (TypeCat.ofHom ab.2) : X ⨿ Y ⟶ R) z, ?_⟩⟩,
    ⟨fun r s => ?_⟩⟩, rfl⟩
  · unfold represented at r s h
    have e := coprod.hom_ext (f := TypeCat.ofHom (show (X ⨿ Y) → R from r))
      (g := TypeCat.ofHom (show (X ⨿ Y) → R from s))
      (TypeCat.homEquiv.injective (funext fun x => congrFun (congrArg Prod.fst h) x))
      (TypeCat.homEquiv.injective (funext fun x => congrFun (congrArg Prod.snd h) x))
    exact funext fun z => congrArg (fun g : X ⨿ Y ⟶ R => g z) e
  · refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · change (coprod.inl ≫ coprod.desc (TypeCat.ofHom ab.1) (TypeCat.ofHom ab.2)) x = ab.1 x
      rw [coprod.inl_desc]; rfl
    · change (coprod.inr ≫ coprod.desc (TypeCat.ofHom ab.1) (TypeCat.ofHom ab.2)) y = ab.2 y
      rw [coprod.inr_desc]; rfl
  · unfold represented at r s
    have e := initial.hom_ext (TypeCat.ofHom (show (⊥_ (Type u)) → R from r))
      (TypeCat.ofHom (show (⊥_ (Type u)) → R from s))
    exact funext fun z => congrArg (fun g : (⊥_ (Type u)) ⟶ R => g z) e

/-- p. 24, the concrete doctrine of quantity: in any category with pullbacks, with extensive
quantities on a space as objects over it pushed forward by composition, and intensive ones acting
by pullback, the projection formula `f_* (f^* φ · μ) = φ · f_* μ` holds, as "simple general
lemmas about composition and pullback". Here `μ : M ⟶ X` and `φ : Φ ⟶ Y` over `f : X ⟶ Y`: the
object over `Y` on the left is isomorphic to that on the right, over `M`. -/
theorem projection_formula {C : Type u} [Category.{v} C] [HasPullbacks C] {X Y M Φ : C}
    (f : X ⟶ Y) (φ : Φ ⟶ Y) (μ : M ⟶ X) :
    ∃ e : pullback (pullback.snd φ f) μ ≅ pullback φ (μ ≫ f),
      e.hom ≫ pullback.snd φ (μ ≫ f) = pullback.snd (pullback.snd φ f) μ :=
  ⟨pullbackLeftPullbackSndIso φ f μ, by simp⟩

/-- p. 22: in subjective logic the projection formula is the side condition of the rule for an
existential quantifier applied to a conjunction, Frobenius reciprocity: for a doctrine with
existential quantification, it holds along `f` at `A` exactly when substitution along `f`
preserves implication by `A`. -/
theorem frobenius_iff {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]
    (P : ExistentialDoctrine.{w, w} T) {X Y : T} (f : X ⟶ Y) (A : P.Attr Y) :
    haveI := (P.existsAdj f).rightAdjoint_preservesLimits
    IsIso (frobeniusMorphism (P.subst f) (P.existsAdj f) A) ↔
      IsIso (expComparison (P.subst f) A) := by
  have := (P.existsAdj f).rightAdjoint_preservesLimits
  exact ⟨fun h => expComparison_iso_of_frobeniusMorphism_iso _ (P.existsAdj f) A,
    fun h => frobeniusMorphism_iso_of_expComparison_iso _ (P.existsAdj f) A⟩

/-- p. 22, the case of subsets: `∃_f (f^* A ∧ B) = A ∧ ∃_f B`. -/
theorem frobenius_sets {X Y : Type u} (f : X → Y) (A : Set Y) (B : Set X) :
    f '' (f ⁻¹' A ∩ B) = A ∩ f '' B := by
  rw [Set.inter_comm, Set.image_inter_preimage, Set.inter_comm]

end Quantity

/-! ## 2. Homotopy negates yet retains spatiality -/

/-- p. 27: a space contractible by a connected parameteriser is connected, when the components
functor preserves finite products (p. 27): "a much stronger requirement than connectedness". -/
theorem contractible_connected {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (π₀ : C ⥤ Type w)
    (hprod : ∀ A B : C, Function.Bijective fun z : π₀.obj (A ⊗ B) =>
      (π₀.map (fst A B) z, π₀.map (snd A B) z))
    (hunit : Connected π₀ (𝟙_ C)) {X : C} (hX : Contractible π₀ X) : Connected π₀ X := by
  obtain ⟨I, i₀, i₁, hI, -, h, x, h0, h1⟩ := hX
  obtain ⟨uI⟩ := hI
  obtain ⟨u1⟩ := hunit
  have comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (z : π₀.obj A),
      π₀.map g (π₀.map f z) = π₀.map (f ≫ g) z := fun f g z => by
    rw [CategoryTheory.Functor.map_comp, types_comp_apply]
  have key : ∀ z : π₀.obj X, z = π₀.map x default := by
    intro z
    have e0 : π₀.map (lift (toUnit X ≫ i₀) (𝟙 X)) z = π₀.map (lift (toUnit X ≫ i₁) (𝟙 X)) z := by
      apply (hprod I X).1
      refine Prod.ext (Subsingleton.elim _ _) ?_
      change π₀.map (snd I X) _ = π₀.map (snd I X) _
      rw [comp, comp, lift_snd, lift_snd]
    have c0 := comp (lift (toUnit X ≫ i₀) (𝟙 X)) h z
    have c1 := comp (lift (toUnit X ≫ i₁) (𝟙 X)) h z
    rw [h0, CategoryTheory.Functor.map_id, types_id_apply] at c0
    rw [h1, ← comp, Subsingleton.elim (π₀.map (toUnit X) z) default] at c1
    rw [← c0, e0, c1]
  exact ⟨⟨⟨π₀.map x default⟩, key⟩⟩

/-! ## 3. Levels -/

section Levels

variable {C : Type u} [Category.{v} C]

/-- p. 28: the two sections are sections, `p iL ≅ 1` and `p iR ≅ 1`. -/
theorem level_sections (l : Level.{w', w} C) :
    Nonempty (l.iL ⋙ l.p ≅ 𝟭 l.L) ∧ Nonempty (l.iR ⋙ l.p ≅ 𝟭 l.L) :=
  l.sections

/-- p. 28: the skeleton and coskeleton of a level are idempotent functors, ... -/
theorem level_idempotent (l : Level.{w', w} C) :
    Nonempty (l.sk ⋙ l.sk ≅ l.sk) ∧ Nonempty (l.cosk ⋙ l.cosk ≅ l.cosk) :=
  l.idempotent

/-- ... and the skeleton is left adjoint to the coskeleton. The paper does not say so; it follows
from the two adjunctions and is what makes the two subcategories "opposite". -/
theorem level_sk_adj_cosk (l : Level.{w', w} C) : Nonempty (l.sk ⊣ l.cosk) := ⟨l.skAdjCosk⟩

/-- p. 28: dimension minus infinity, the level onto the terminal category, has the initial and
terminal objects as its two inclusions ... -/
theorem level_minusInfinity [HasInitial C] [HasTerminal C] :
    ∃ l : Level.{0, 0} C, ∀ a, l.iL.obj a = (⊥_ C) ∧ l.iR.obj a = (⊤_ C) :=
  ⟨Level.minusInfinity, fun _ => ⟨rfl, rfl⟩⟩

/-- ... and a level onto the terminal category has no other inclusions. -/
theorem level_initial_terminal_of_unique (l : Level.{w', w} C) [Unique l.L]
    [∀ a b : l.L, Subsingleton (a ⟶ b)] (a : l.L) :
    Nonempty (IsInitial (l.iL.obj a)) ∧ Nonempty (IsTerminal (l.iR.obj a)) :=
  l.initial_terminal_of_unique a

end Levels

end DisCoLean.Statements.LawvereSpaceQuantity
