import Mathlib.CategoryTheory.Distributive.Cartesian
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.OfBiproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.Pi
import DisCoLean.Hyperdoctrine
import DisCoLean.Level

/-! # Categories of space and of quantity

The definitions of F. William Lawvere, *Categories of space and of quantity*, in J. Echeverria,
A. Ibarra and T. Mormann (eds.), *The Space of Mathematics* (de Gruyter, 1992), pp. 14–30, cited by
its page numbers. The paper is an essay: it states few theorems and defines its notions in prose.
Each definition below says what it reads, and the ones the paper leaves informal are marked as an
interpretation.

Section 1 (pp. 16–25): distributive and linear categories, the Burnside rig, extensive and
intensive quantity types and the action of intensives on extensives. Section 2 (pp. 25–28):
parameterisers of becoming and contractible spaces. Section 3 (pp. 28–30): levels, the "unity and
identity of opposites" of the paper, a functor with left and right adjoint sections.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Distributive

universe w v u

namespace DisCoLean.LawvereSpaceQuantity

noncomputable section

/-! ## Distributive and linear categories (pp. 16–17) -/

/-- A distributive category (p. 16): finite products and coproducts with the natural map from a
sum of products to a product of sums an isomorphism, which includes `X × 0 ≅ 0`. Mathlib's
`IsCartesianDistributive` has the binary law; the nullary one is added. -/
class IsDistributive (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [HasBinaryCoproducts C] [HasInitial C] : Prop extends IsCartesianDistributive C where
  /-- The product of any object by zero is zero. -/
  mul_zero : ∀ X : C, IsIso (initial.to (X ⊗ ⊥_ C))

/-- The zero map `X → 0 → Y` of a category whose initial object is terminal. -/
def zeroMap {C : Type u} [Category.{v} C] [HasInitial C] (t : IsTerminal (⊥_ C)) (X Y : C) :
    X ⟶ Y :=
  t.from X ≫ initial.to Y

/-- The "identity matrix" `X + Y → X × Y` (p. 17). -/
def identityMatrix {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]
    [HasBinaryProducts C] (t : IsTerminal (⊥_ C)) (X Y : C) : X ⨿ Y ⟶ X ⨯ Y :=
  coprod.desc (prod.lift (𝟙 X) (zeroMap t X Y)) (prod.lift (zeroMap t Y X) (𝟙 Y))

/-- A linear category (p. 17): a coterminal object is also terminal, and the identity matrix from
the coproduct of any two objects to their product is an isomorphism. -/
class IsLinear (C : Type u) [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]
    [HasBinaryProducts C] : Prop where
  /-- The initial object is terminal. -/
  terminal : Nonempty (IsTerminal (⊥_ C))
  /-- Coproducts are products. -/
  isIso : ∀ X Y : C, IsIso (identityMatrix terminal.some X Y)

/-- An addition of the maps of each hom-set over which composition distributes on both sides,
the zero included: an enrichment in commutative monoids (p. 17, after Mac Lane 1950). -/
def IsBilinearAddition {C : Type u} [Category.{v} C] (A : ∀ X Y : C, AddCommMonoid (X ⟶ Y)) :
    Prop :=
  letI := A
  (∀ {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z), (f + g) ≫ h = f ≫ h + g ≫ h) ∧
  (∀ {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z), f ≫ (g + h) = f ≫ g + f ≫ h) ∧
  (∀ {X Y Z : C} (h : Y ⟶ Z), (0 : X ⟶ Y) ≫ h = 0) ∧
  ∀ {X Y Z : C} (f : X ⟶ Y), f ≫ (0 : Y ⟶ Z) = 0

theorem identityMatrix_inl {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]
    [HasBinaryProducts C] (t : IsTerminal (⊥_ C)) (X Y : C) :
    coprod.inl ≫ identityMatrix t X Y = prod.lift (𝟙 X) (zeroMap t X Y) := by
  simp [identityMatrix]

theorem identityMatrix_inr {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C]
    [HasBinaryProducts C] (t : IsTerminal (⊥_ C)) (X Y : C) :
    coprod.inr ≫ identityMatrix t X Y = prod.lift (zeroMap t Y X) (𝟙 Y) := by
  simp [identityMatrix]

/-- An operation on each hom-set over which composition distributes on both sides. -/
def Distributes {C : Type u} [Category.{v} C] (op : ∀ X Y : C, (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y)) :
    Prop :=
  (∀ {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z), op X Y f g ≫ h = op X Z (f ≫ h) (g ≫ h)) ∧
  ∀ {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z), f ≫ op Y Z g h = op X Z (f ≫ g) (f ≫ h)

/-- The addition of a commutative monoid structure on each hom-set. -/
def addOf {C : Type u} [Category.{v} C] (A : ∀ X Y : C, AddCommMonoid (X ⟶ Y)) :
    ∀ X Y : C, (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y) :=
  letI := A
  fun _ _ f g => f + g

section Linear

variable {C : Type u} [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C] [HasBinaryProducts C]

/-- The zero object of a linear category, its initial object. -/
theorem IsLinear.isZero [IsLinear C] : IsZero (⊥_ C) :=
  ⟨fun Y => ⟨⟨⟨initial.to Y⟩, fun _ => initial.hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨(IsLinear.terminal (C := C)).some.from Y⟩,
      fun _ => (IsLinear.terminal (C := C)).some.hom_ext _ _⟩⟩⟩

/-- The zero maps of a linear category, through its zero object. -/
def IsLinear.zeroMorphisms [IsLinear C] : HasZeroMorphisms C :=
  @HasZeroObject.zeroMorphismsOfZeroObject C _ ⟨⟨⊥_ C, IsLinear.isZero⟩⟩

theorem IsLinear.zeroMap_eq [IsLinear C] (X Y : C) :
    zeroMap (IsLinear.terminal (C := C)).some X Y = @OfNat.ofNat _ 0
      (@Zero.toOfNat0 _ (@HasZeroMorphisms.zero C _ IsLinear.zeroMorphisms X Y)) := by
  letI := IsLinear.zeroMorphisms (C := C)
  rw [zeroMap, IsLinear.isZero.eq_zero_of_src (initial.to Y), comp_zero]

/-- A linear category has binary biproducts: the products, with the injections through the identity
matrix `m` and the copairing through its inverse. -/
theorem IsLinear.hasBinaryBiproducts [IsLinear C] :
    @HasBinaryBiproducts C _ IsLinear.zeroMorphisms := by
  letI := IsLinear.zeroMorphisms (C := C)
  set t := (IsLinear.terminal (C := C)).some
  refine ⟨fun X Y => ?_⟩
  let m := identityMatrix t X Y
  have hm : IsIso m := IsLinear.isIso (C := C) X Y
  refine HasBinaryBiproduct.mk
    { bicone := { pt := X ⨯ Y, fst := prod.fst, snd := prod.snd, inl := coprod.inl ≫ m,
                  inr := coprod.inr ≫ m
                  inl_fst := by simp [m, identityMatrix_inl]
                  inl_snd := by simp [m, identityMatrix_inl, t, IsLinear.zeroMap_eq]
                  inr_fst := by simp [m, identityMatrix_inr, t, IsLinear.zeroMap_eq]
                  inr_snd := by simp [m, identityMatrix_inr] }
      isBilimit := { isLimit := prodIsProd X Y, isColimit := ?_ } }
  refine BinaryCofan.IsColimit.mk _ (fun f g => @inv _ _ _ _ m hm ≫ coprod.desc f g)
    (fun f g => by simp) (fun f g => by simp) fun {T} f g n hl hr => ?_
  have e : m ≫ (n : X ⨯ Y ⟶ T) = coprod.desc f g :=
    coprod.hom_ext ((Category.assoc _ _ _).symm.trans (by simpa using hl))
      ((Category.assoc _ _ _).symm.trans (by simpa using hr))
  exact (@IsIso.eq_inv_comp _ _ _ _ _ m hm _ _).2 e

end Linear

open SemiadditiveOfBinaryBiproducts in
/-- Eckmann–Hilton for hom-sets (proof by the coordinating thread,
T-a4d59ff8-50b8-4415-99a3-d152b431da5c): an addition with a unit on each hom-set, over which
composition distributes on both sides, is the biproduct addition, and its unit is the zero map. -/
theorem unique_add {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (add : ∀ X Y : C, (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y)) (e : ∀ X Y : C, X ⟶ Y)
    (unit : ∀ X Y, EckmannHilton.IsUnital (add X Y) (e X Y)) (h : Distributes add) (X Y : C) :
    add X Y = leftAdd X Y ∧ e X Y = 0 := by
  obtain ⟨right, left⟩ := h
  have inter : ∀ a b c d : X ⟶ Y,
      add _ _ (leftAdd X Y a b) (leftAdd X Y c d) = leftAdd X Y (add _ _ a c) (add _ _ b d) := by
    intro a b c d
    have : biprod.lift (add _ _ a c) (add _ _ b d) =
        add _ _ (biprod.lift a b) (biprod.lift c d) := by
      apply biprod.hom_ext <;> simp [right]
    simp only [leftAdd, this, right]
  exact ⟨EckmannHilton.mul (unit X Y) (isUnital_leftAdd X Y) inter,
    EckmannHilton.one (unit X Y) (isUnital_leftAdd X Y) inter⟩

/-! ## The Burnside rig (p. 17) -/

/-- The isomorphism classes of objects of a category. -/
def Burnside (C : Type u) [Category.{v} C] : Type u := Quotient (isIsomorphicSetoid C)

/-- The class of an object. -/
def Burnside.mk {C : Type u} [Category.{v} C] (X : C) : Burnside C := Quotient.mk _ X

namespace Burnside

variable {C : Type u} [Category.{v} C]

theorem sound {X Y : C} (e : X ≅ Y) : mk X = mk Y := Quotient.sound ⟨e⟩

theorem ind {P : Burnside C → Prop} (h : ∀ X, P (mk X)) (a : Burnside C) : P a :=
  Quotient.inductionOn a h

variable [CartesianMonoidalCategory C] [HasBinaryCoproducts C] [HasInitial C]

/-- Sum, by coproduct. -/
instance : Add (Burnside C) :=
  ⟨Quotient.map₂ (fun X Y => X ⨿ Y) fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨coprod.mapIso e e'⟩⟩

/-- Product, by product. -/
instance : Mul (Burnside C) :=
  ⟨Quotient.map₂ (fun X Y => X ⊗ Y) fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨tensorIso e e'⟩⟩

instance : Zero (Burnside C) := ⟨mk (⊥_ C)⟩
instance : One (Burnside C) := ⟨mk (𝟙_ C)⟩

theorem mk_add (X Y : C) : mk X + mk Y = mk (X ⨿ Y) := rfl
theorem mk_mul (X Y : C) : mk X * mk Y = mk (X ⊗ Y) := rfl
theorem zero_def : (0 : Burnside C) = mk (⊥_ C) := rfl
theorem one_def : (1 : Burnside C) = mk (𝟙_ C) := rfl

/-- The symmetry of the cartesian product. -/
def swap (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  ⟨lift (snd X Y) (fst X Y), lift (snd Y X) (fst Y X), by ext <;> simp, by ext <;> simp⟩

/-- The Burnside rig of a distributive category (p. 17): isomorphism classes under coproduct and
product. -/
instance commSemiring [IsDistributive C] : CommSemiring (Burnside C) where
  add_assoc := ind fun X => ind fun Y => ind fun Z => sound (coprod.associator X Y Z)
  zero_add := ind fun X => sound (coprod.leftUnitor X)
  add_zero := ind fun X => sound (coprod.rightUnitor X)
  add_comm := ind fun X => ind fun Y => sound (coprod.braiding X Y)
  nsmul := nsmulRec
  mul_assoc := ind fun X => ind fun Y => ind fun Z => sound (α_ X Y Z)
  one_mul := ind fun X => sound (λ_ X)
  mul_one := ind fun X => sound (ρ_ X)
  mul_comm := ind fun X => ind fun Y => sound (swap X Y)
  left_distrib := ind fun X => ind fun Y => ind fun Z => sound (∂L X Y Z).symm
  right_distrib := ind fun X => ind fun Y => ind fun Z => sound
    (swap _ _ ≪≫ (∂L Z X Y).symm ≪≫ coprod.mapIso (swap _ _) (swap _ _))
  mul_zero := ind fun X => sound (@asIso _ _ _ _ _ (IsDistributive.mul_zero X)).symm
  zero_mul := ind fun X => sound (swap _ _ ≪≫ (@asIso _ _ _ _ _ (IsDistributive.mul_zero X)).symm)

end Burnside

/-! ## Extensive and intensive quantity types (pp. 19–21) -/

/-- A type of extensive quantity (p. 19): a covariant coproduct-preserving functor from a
distributive category to a linear category. -/
structure ExtensiveType (D : Type u) [Category.{v} D] [CartesianMonoidalCategory D]
    [HasBinaryCoproducts D] [HasInitial D] [IsDistributive D] (L : Type u) [Category.{v} L]
    [HasInitial L] [HasBinaryCoproducts L] [HasBinaryProducts L] [IsLinear L] where
  /-- The quantities `F X` of the type that vary over each space `X`. -/
  F : D ⥤ L
  /-- A quantity on a sum is a pair of quantities, one on each summand. -/
  [preservesSum : PreservesColimitsOfShape (Discrete WalkingPair) F]
  /-- There are no quantities on the empty space but zero. -/
  [preservesZero : PreservesColimitsOfShape (Discrete PEmpty.{1}) F]

namespace ExtensiveType

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [HasBinaryCoproducts D]
  [HasInitial D] [IsDistributive D] {L : Type u} [Category.{v} L] [HasInitial L]
  [HasBinaryCoproducts L] [HasBinaryProducts L] [IsLinear L] (E : ExtensiveType D L)

attribute [instance] preservesSum preservesZero

/-- The total of a variable extensive quantity, induced by the map to the terminal space. -/
def total (X : D) : E.F.obj X ⟶ E.F.obj (𝟙_ D) := E.F.map (toUnit X)

/-- The Dirac measure at a point, induced by the point. -/
def dirac {X : D} (x : 𝟙_ D ⟶ X) : E.F.obj (𝟙_ D) ⟶ E.F.obj X := E.F.map x

end ExtensiveType

/-- A type of intensive quantity (p. 20), in the form the paper calls frequent: a contravariant
functor to rigs taking coproducts to products, i.e. a rig `G X` of quantities on each space with
`G (X + Y) = G X × G Y` by restriction to the summands and `G 0` the zero rig. The paper's more
adequate form, with values in linear categories, is not formalised. -/
structure IntensiveType (D : Type u) [Category.{v} D] [CartesianMonoidalCategory D]
    [HasBinaryCoproducts D] [HasInitial D] [IsDistributive D] where
  /-- The rig of intensive quantities on each space, with substitution along maps. -/
  G : Dᵒᵖ ⥤ CommSemiRingCat.{w}
  /-- Restriction to the summands of a sum is a bijection. -/
  sum : ∀ X Y : D, Function.Bijective fun r : G.obj (op (X ⨿ Y)) =>
    (G.map (coprod.inl : X ⟶ X ⨿ Y).op r, G.map (coprod.inr : Y ⟶ X ⨿ Y).op r)
  /-- The rig on the empty space is zero. -/
  zero : Subsingleton (G.obj (op (⊥_ D)))

/-- The intensive quantities represented by a commutative rig `R` in the category of types: the
functions `X → R`, with substitution by precomposition (p. 21). -/
def represented (R : Type w) [CommSemiring R] : (Type w)ᵒᵖ ⥤ CommSemiRingCat.{w} where
  obj X := CommSemiRingCat.of (unop X → R)
  map f := CommSemiRingCat.ofHom (RingHom.pi fun x => Pi.evalRingHom (fun _ => R) (f.unop x))

/-! ## Becoming (pp. 25–27) -/

section Becoming

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Connected relative to a components functor `π₀` to sets (p. 26): the set of components is a
point. The paper defines `π₀` as a left adjoint to an inclusion of discrete spaces; the
adjunction is not needed here. -/
def Connected (π₀ : C ⥤ Type w) (X : C) : Prop := Nonempty (Unique (π₀.obj X))

/-- Two points of `X` are strictly distinct (p. 26) when their equaliser is initial. -/
def StrictlyDistinct {X : C} (p q : 𝟙_ C ⟶ X) : Prop :=
  ∃ (E : C) (e : E ⟶ 𝟙_ C) (h : e ≫ p = e ≫ q), Nonempty (IsLimit (Fork.ofι e h)) ∧
    Nonempty (IsInitial E)

/-- `I` with instants `i₀, i₁` contracts `X` when it acts on it with `i₀` acting as the identity
and `i₁` as a constant (p. 27). -/
def Contracts {I : C} (i₀ i₁ : 𝟙_ C ⟶ I) (X : C) : Prop :=
  ∃ (h : I ⊗ X ⟶ X) (x : 𝟙_ C ⟶ X), lift (toUnit X ≫ i₀) (𝟙 X) ≫ h = 𝟙 X ∧
    lift (toUnit X ≫ i₁) (𝟙 X) ≫ h = toUnit X ≫ x

/-- A space is contractible, "quantitative" in the paper's sense (p. 27), when a connected
strictly bipointed space, a parameteriser of becoming, contracts it. -/
def Contractible (π₀ : C ⥤ Type w) (X : C) : Prop :=
  ∃ (I : C) (i₀ i₁ : 𝟙_ C ⟶ I), Connected π₀ I ∧ StrictlyDistinct i₀ i₁ ∧ Contracts i₀ i₁ X

end Becoming

/-! The levels of section 3 (pp. 28–29) are `DisCoLean.Level`, in `DisCoLean/Level.lean`. -/

end

end DisCoLean.LawvereSpaceQuantity
