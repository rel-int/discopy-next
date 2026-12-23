import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Set.Lattice.Image
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Opposites

/-! # Hyperdoctrines

The definition of F. William Lawvere, *Adjointness in foundations* (Dialectica 23, 1969,
[TAC Reprints 16](http://www.tac.mta.ca/tac/reprints/articles/16/tr16.pdf)), pages 11 and 12, and
the elementary existential doctrines of *Equality in hyperdoctrines and comprehension schema as an
adjoint functor* (1970), page 6. Mathlib has no doctrine of any kind; it has the existential
quantifier of subobjects, `Subobject.existsPullbackAdj`, the Grothendieck construction `∫ᶜ P` of
an indexed category, and the Frobenius morphism of an adjunction, `frobeniusMorphism`.

A doctrine on a category `T` of types gives a category of attributes `P(X)` for each type `X`,
cartesian closed, and a substitution functor `f · ( ) : P(Y) ⥤ P(X)` for each term `f : X ⟶ Y`.
The paper asks for substitution to be functorial "at least up to coherent isomorphism", so `P` is a
pseudofunctor `LocallyDiscrete Tᵒᵖ ⥤ᵖ Cat`, the indexed categories of Mathlib's
`Pseudofunctor.CoGrothendieck`. A strict functor `Tᵒᵖ ⥤ Cat` gives one by
`Functor.toPseudofunctor'`.

An elementary existential doctrine adds, for each term `f`, existential quantification along `f`,
a left adjoint `Σf` to substitution. A hyperdoctrine adds universal quantification `Πf`, a right
adjoint, and asks `T` to be cartesian closed. Lawvere 1970 says the adjunctions come with given
units and counits, "so that the theory of hyperdoctrines is a purely equational calculus": they are
data, `Adjunction`, not the property `IsLeftAdjoint`. Lawvere writes `ϕΣf` and `x.f` in diagrammatic
order; here `(D.exists f).obj ϕ` and `x ≫ f`.
-/

open CategoryTheory MonoidalCategory Opposite

universe w₁ w₂ v u

namespace DisCoLean

/-- A doctrine: data 2 and 3 of a hyperdoctrine (1969, page 11). Each type `X` has a cartesian
closed category of attributes `P(X)`, whose morphisms are deductions over `X`, and each term
`f : X ⟶ Y` a substitution functor `P(Y) ⥤ P(X)`, functorial up to coherent isomorphism. -/
structure Doctrine (T : Type u) [Category.{v} T] where
  /-- The attributes of each type and substitution along each term. -/
  P : Pseudofunctor (LocallyDiscrete Tᵒᵖ) Cat.{w₁, w₂}
  /-- The attributes of a type have finite products: truth `1_X` and conjunction `∧_X`. -/
  [cartesian : ∀ X : T, CartesianMonoidalCategory (P.obj ⟨op X⟩)]
  /-- The attributes of a type have implication `⇒_X`, right adjoint to conjunction. -/
  [closed : ∀ X : T, MonoidalClosed (P.obj ⟨op X⟩)]

namespace Doctrine

attribute [instance] cartesian closed

variable {T : Type u} [Category.{v} T] (D : Doctrine.{w₁, w₂} T)

/-- The category `P(X)` of attributes of type `X`. -/
abbrev Attr (X : T) : Type w₂ := D.P.obj ⟨op X⟩

/-- Substitution `f · ( )` of a term `f : X ⟶ Y` in the attributes of type `Y`. -/
abbrev subst {X Y : T} (f : X ⟶ Y) : D.Attr Y ⥤ D.Attr X := (D.P.map f.op.toLoc).toFunctor

end Doctrine

/-- An elementary existential doctrine, an *eed* (1970, page 6): a doctrine on a category with
finite products with, for each term `f`, existential quantification `( )Σf` along `f`, left
adjoint to substitution. Lawvere 1970 defines it as a hyperdoctrine without exponentials of types
or universal quantification. -/
structure ExistentialDoctrine (T : Type u) [Category.{v} T] [CartesianMonoidalCategory T]
    extends Doctrine.{w₁, w₂} T where
  /-- Existential quantification `ϕ ↦ ϕΣf` along a term `f`. -/
  «exists» {X Y : T} (f : X ⟶ Y) : toDoctrine.Attr X ⥤ toDoctrine.Attr Y
  /-- Deductions `ϕΣf ⟶ ψ` over `Y` are deductions `ϕ ⟶ f · ψ` over `X`. -/
  existsAdj {X Y : T} (f : X ⟶ Y) : «exists» f ⊣ toDoctrine.subst f

/-- A hyperdoctrine (1969, pages 11 and 12): an elementary existential doctrine on a cartesian
closed category `T` of types and terms with, for each term `f`, universal quantification `( )Πf`
along `f`, right adjoint to substitution. -/
structure Hyperdoctrine (T : Type u) [Category.{v} T] [CartesianMonoidalCategory T]
    [MonoidalClosed T] extends ExistentialDoctrine.{w₁, w₂} T where
  /-- Universal quantification `ϕ ↦ ϕΠf` along a term `f`. -/
  «forall» {X Y : T} (f : X ⟶ Y) : toDoctrine.Attr X ⥤ toDoctrine.Attr Y
  /-- Deductions `ψ ⟶ ϕΠf` over `Y` are deductions `f · ψ ⟶ ϕ` over `X`. -/
  forallAdj {X Y : T} (f : X ⟶ Y) : toDoctrine.subst f ⊣ «forall» f

namespace Doctrine

variable {T : Type u} [Category.{v} T] (D : Doctrine.{w₁, w₂} T)

/-- Substituting the identity changes nothing, up to isomorphism. -/
def substId (X : T) : D.subst (𝟙 X) ≅ 𝟭 _ :=
  Cat.Hom.toNatIso (D.P.mapId ⟨op X⟩)

/-- Substituting `f ≫ g` is substituting `g`, then `f`, up to isomorphism. -/
def substComp {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.subst (f ≫ g) ≅ D.subst g ⋙ D.subst f :=
  Cat.Hom.toNatIso (D.P.mapComp g.op.toLoc f.op.toLoc)

end Doctrine

section Comp

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]

/-- `ϕΣ(f.g) = (ϕΣf)Σg` up to isomorphism (1969, page 12; 1970, page 2), by the uniqueness of
adjoints. -/
noncomputable def ExistentialDoctrine.existsComp (D : ExistentialDoctrine.{w₁, w₂} T) {X Y Z : T}
    (f : X ⟶ Y) (g : Y ⟶ Z) : D.exists (f ≫ g) ≅ D.exists f ⋙ D.exists g :=
  (D.existsAdj (f ≫ g)).leftAdjointUniq
    (((D.existsAdj f).comp (D.existsAdj g)).ofNatIsoRight (D.substComp f g).symm)

/-- `ϕΠ(f.g) = (ϕΠf)Πg` up to isomorphism (1969, page 12; 1970, page 2). -/
noncomputable def Hyperdoctrine.forallComp [MonoidalClosed T] (D : Hyperdoctrine.{w₁, w₂} T)
    {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) : D.forall (f ≫ g) ≅ D.forall f ⋙ D.forall g :=
  (D.forallAdj (f ≫ g)).rightAdjointUniq
    (((D.forallAdj g).comp (D.forallAdj f)).ofNatIsoLeft (D.substComp f g).symm)

end Comp

/-! ## Examples -/

section Heyting

/-- A Heyting algebra, or more generally a Brouwerian semilattice with joins, is a cartesian
closed category with at most one morphism between two objects (1969, page 11), with Mathlib's
cartesian structure `SemilatticeInf.cartesianMonoidalCategory`, the meet. -/
@[instance_reducible]
noncomputable def GeneralizedHeytingAlgebra.monoidalClosed (α : Type u)
    [GeneralizedHeytingAlgebra α] :
    letI := SemilatticeInf.cartesianMonoidalCategory α
    MonoidalClosed α :=
  letI := SemilatticeInf.cartesianMonoidalCategory α
  { closed A :=
    { rightAdj := (show Monotone (A ⇨ ·) from fun _ _ h => himp_le_himp_left h).functor
      adj := Adjunction.mkOfHomEquiv
        { homEquiv B C :=
          { toFun h := homOfLE (le_himp_iff.2
              (by simpa [inf_comm] using (show A ⊓ B ≤ C from leOfHom h)))
            invFun h := homOfLE (show A ⊓ B ≤ C by simpa [inf_comm] using le_himp_iff.1 (leOfHom h))
            left_inv _ := Subsingleton.elim _ _
            right_inv _ := Subsingleton.elim _ _ } } } }

end Heyting

/-- The subsets hyperdoctrine (1969, page 13): sets as types, functions as terms, and the subsets
of `X` as the attributes of type `X`, with inverse image as substitution. Existential
quantification is then the direct image, and universal quantification `Set.kernImage`. -/
def subsetsFunctor : (Type u)ᵒᵖ ⥤ Cat.{u, u} where
  obj X := Cat.of (Set X.unop)
  map f := (show Monotone (f.unop ⁻¹' ·) from fun _ _ h => Set.preimage_mono h).functor.toCatHom

/-- The subsets hyperdoctrine. -/
noncomputable def Hyperdoctrine.subsets : Hyperdoctrine.{u, u} (Type u) where
  P := subsetsFunctor.toPseudofunctor'
  cartesian X := SemilatticeInf.cartesianMonoidalCategory (Set X)
  closed X := GeneralizedHeytingAlgebra.monoidalClosed (Set X)
  «exists» f := (show Monotone (f '' ·) from fun _ _ h => Set.image_mono h).functor
  existsAdj f := (Set.image_preimage (f := f)).adjunction
  «forall» f := (Set.kernImage_mono : Monotone (Set.kernImage f)).functor
  forallAdj f := (Set.preimage_kernImage (f := f)).adjunction

section Presheaf

variable {T : Type u} [Category.{v} T] (ι : T ⥤ Cat.{w₁, w₁})

/-- Attributes of type `X` are the functors from the category `ι X` to sets, and substitution is
precomposition, Godement multiplication in the paper (1969, page 14). -/
def presheafFunctor : Tᵒᵖ ⥤ Cat.{w₁, w₁ + 1} where
  obj X := Cat.of (ι.obj X.unop ⥤ Type w₁)
  map f := ((Functor.whiskeringLeft _ _ (Type w₁)).obj (ι.map f.unop).toFunctor).toCatHom
  map_id X := by
    rw [unop_id, ι.map_id]
    rfl
  map_comp f g := by
    rw [unop_comp, ι.map_comp]
    rfl

/-- The doctrine of set-valued functors on the categories `ι X`. -/
def Doctrine.presheaf : Doctrine.{w₁, w₁ + 1} T where
  P := (presheafFunctor ι).toPseudofunctor'
  cartesian X := inferInstanceAs (CartesianMonoidalCategory (ι.obj X ⥤ Type w₁))
  closed _ := FunctorToTypes.monoidalClosed.{w₁, w₁, w₁}

/-- Quantification is by left and right Kan extensions, the "generalized limits and colimits" of
1969, page 14. -/
noncomputable def Hyperdoctrine.presheaf [CartesianMonoidalCategory T] [MonoidalClosed T] :
    Hyperdoctrine.{w₁, w₁ + 1} T where
  toDoctrine := Doctrine.presheaf ι
  «exists» f := (ι.map f).toFunctor.lan
  existsAdj f := (ι.map f).toFunctor.lanAdjunction (Type w₁)
  «forall» f := (ι.map f).toFunctor.ran
  forallAdj f := (ι.map f).toFunctor.ranAdjunction (Type w₁)

/-- The hyperdoctrine whose types are small categories and whose attributes of type `B` are the
functors `B ⥤ Type` (1969, page 14, with all small categories and sets instead of finite ones;
1970, pages 4 and 5). -/
noncomputable abbrev Hyperdoctrine.categories : Hyperdoctrine.{w₁, w₁ + 1} Cat.{w₁, w₁} :=
  Hyperdoctrine.presheaf (𝟭 _)

end Presheaf

namespace Families

open TypeCat

variable {X Y : Type u} (f : X → Y)

/-- Existential quantification of families of sets, the disjoint sum over each fibre:
`y · (ϕΣf) = Σ_{xf = y} x · ϕ` (1970, page 4). -/
def sigma : (Discrete X ⥤ Type u) ⥤ (Discrete Y ⥤ Type u) where
  obj φ := Discrete.functor fun y => Σ x : {x // f x = y}, φ.obj ⟨x.1⟩
  map η := Discrete.natTrans fun _ => ↾fun p => ⟨p.1, η.app ⟨p.1.1⟩ p.2⟩

/-- Universal quantification of families of sets, the product over each fibre:
`y · (ϕΠf) = Π_{xf = y} x · ϕ` (1970, page 4). -/
def pi : (Discrete X ⥤ Type u) ⥤ (Discrete Y ⥤ Type u) where
  obj φ := Discrete.functor fun y => ∀ x : {x // f x = y}, φ.obj ⟨x.1⟩
  map η := Discrete.natTrans fun _ => ↾fun p x => η.app ⟨x.1⟩ (p x)

/-- Substitution of families of sets, by precomposition. -/
abbrev subst : (Discrete Y ⥤ Type u) ⥤ (Discrete X ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (Discrete.functor (Discrete.mk ∘ f))

theorem map_eqToHom_self {Z : Type u} (ψ : Discrete Z ⥤ Type u) (z : Discrete Z) (h : z.as = z.as)
    (b : ψ.obj z) : ψ.map (Discrete.eqToHom h) b = b := by
  rw [show Discrete.eqToHom h = 𝟙 z from rfl, ψ.map_id]
  rfl

/-- Sums are left adjoint to substitution. -/
def sigmaAdj : sigma f ⊣ subst f :=
  Adjunction.mkOfHomEquiv
    { homEquiv φ ψ :=
      { toFun η := Discrete.natTrans fun x => ↾fun a => η.app ⟨f x.as⟩ ⟨⟨x.as, rfl⟩, a⟩
        invFun θ := Discrete.natTrans fun y => ↾fun p =>
          ψ.map (Discrete.eqToHom p.1.2) (θ.app ⟨p.1.1⟩ p.2)
        left_inv η := by
          ext y ⟨⟨x, h⟩, a⟩
          obtain rfl : ⟨f x⟩ = y := congrArg Discrete.mk h
          exact map_eqToHom_self ψ _ h _
        right_inv θ := by
          ext x a
          exact map_eqToHom_self ψ _ _ _ }
      homEquiv_naturality_left_symm := by
        intro φ φ' ψ g η
        ext y ⟨⟨x, h⟩, a⟩
        obtain rfl : ⟨f x⟩ = y := congrArg Discrete.mk h
        rfl
      homEquiv_naturality_right := by
        intro φ ψ ψ' η g
        rfl }

/-- Products are right adjoint to substitution. -/
def piAdj : subst f ⊣ pi f :=
  Adjunction.mkOfHomEquiv
    { homEquiv ψ φ :=
      { toFun θ := Discrete.natTrans fun y => ↾fun b x =>
          θ.app ⟨x.1⟩ (ψ.map (Discrete.eqToHom x.2.symm) b)
        invFun η := Discrete.natTrans fun x => ↾fun b => η.app ⟨f x.as⟩ b ⟨x.as, rfl⟩
        left_inv θ := by
          ext x b
          exact congrArg (θ.app x) (map_eqToHom_self ψ _ _ _)
        right_inv η := by
          ext y b
          funext ⟨x, h⟩
          obtain rfl : ⟨f x⟩ = y := congrArg Discrete.mk h
          exact congrFun (congrArg (η.app _) (map_eqToHom_self ψ _ _ b)) _ }
      homEquiv_naturality_left_symm := by
        intro ψ ψ' φ g η
        rfl
      homEquiv_naturality_right := by
        intro ψ φ φ' θ g
        ext y b
        funext ⟨x, h⟩
        obtain rfl : ⟨f x⟩ = y := congrArg Discrete.mk h
        rfl }

end Families

/-- The hyperdoctrine of families of sets (1969, page 13, with a family `x ↦ x · ϕ` for a set over
`X`, and 1970, page 4): sets as types, and as attributes of type `X` the families of sets indexed
by `X`, the functors `Discrete X ⥤ Type`. -/
def Hyperdoctrine.families : Hyperdoctrine.{u, u + 1} (Type u) where
  toDoctrine := Doctrine.presheaf typeToCat
  «exists» f := Families.sigma f
  existsAdj f := Families.sigmaAdj f
  «forall» f := Families.pi f
  forallAdj f := Families.piAdj f

end DisCoLean
