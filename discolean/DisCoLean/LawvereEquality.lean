import DisCoLean.Hyperdoctrine
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Equality in hyperdoctrines

The definitions of F. William Lawvere, *Equality in hyperdoctrines and comprehension schema as an
adjoint functor* (Proceedings of the AMS Symposium on Pure Mathematics XVII, 1970), by page. They
live in an elementary existential doctrine, `ExistentialDoctrine` of `DisCoLean.Hyperdoctrine`.
Lawvere writes `ϕΣf` and `f.g` in diagrammatic order; here `(D.exists f).obj ϕ` and `f ≫ g`.

Every "canonical deduction" of the paper is defined here from the given units and counits, since
the paper asks that a condition hold of the canonical deduction and not of some deduction.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe w₁ w₂ v u

namespace DisCoLean.LawvereEquality

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]
  (D : ExistentialDoctrine.{w₁, w₂} T)

/-- Substitution is a right adjoint, so it preserves products. -/
instance subst_isRightAdjoint {X Y : T} (f : X ⟶ Y) : (D.subst f).IsRightAdjoint :=
  ⟨_, ⟨D.existsAdj f⟩⟩

/-- Substituting along a section `s` of `g` undoes substituting along `g`: `s · (g · ϕ) ≅ ϕ`. -/
def substSection {X Z : T} {s : X ⟶ Z} (g : Z ⟶ X) (h : s ≫ g = 𝟙 X) (φ : D.Attr X) :
    (D.subst s).obj ((D.subst g).obj φ) ≅ φ :=
  (D.substComp s g).symm.app φ ≪≫ eqToIso (by rw [h]) ≪≫ (D.substId X).app φ

/-- Substitution along an isomorphism `e` is an equivalence, with inverse substitution along
`e⁻¹`. -/
def substEquivalence {X Y : T} (e : X ≅ Y) : D.Attr X ≌ D.Attr Y :=
  CategoryTheory.Equivalence.mk (D.subst e.inv) (D.subst e.hom)
    ((D.substId X).symm ≪≫ eqToIso (by rw [e.hom_inv_id]) ≪≫ D.substComp e.hom e.inv)
    ((D.substComp e.inv e.hom).symm ≪≫ eqToIso (by rw [e.inv_hom_id]) ≪≫ D.substId Y)

/-- Quantifying along an isomorphism `e` is substituting along `e⁻¹`: both are left adjoint to
substituting along `e`. -/
def existsIso {X Y : T} (e : X ≅ Y) : D.exists e.hom ≅ D.subst e.inv :=
  (D.existsAdj e.hom).leftAdjointUniq (substEquivalence D e).toAdjunction

/-! ## Section 1: equality -/

/-- Equality `δ_X = 1_X Σ(Xδ)` of type `X × X`, existential quantification of truth along the
diagonal (page 5). -/
def eq (X : T) : D.Attr (X ⊗ X) := (D.exists (lift (𝟙 X) (𝟙 X))).obj (𝟙_ _)

/-- The attribute `f₁ ⊜ f₂ = ⟨f₁, f₂⟩ · δ_Y` of type `X` that two terms `f₁ f₂ : X ⟶ Y` are equal
(page 8). -/
def eqOf {X Y : T} (f₁ f₂ : X ⟶ Y) : D.Attr X := (D.subst (lift f₁ f₂)).obj (eq D Y)

/-- The canonical deduction `f · (α ⇒ ψ) ⟶ f · α ⇒ f · ψ` over `X` (page 6), Mathlib's
`expComparison` of substitution. -/
noncomputable def implComparison {X Y : T} (f : X ⟶ Y) (α ψ : D.Attr Y) :
    (D.subst f).obj ((ihom α).obj ψ) ⟶ (ihom ((D.subst f).obj α)).obj ((D.subst f).obj ψ) :=
  (expComparison (D.subst f) α).app ψ

/-- Substitution strictly preserves implication: every `implComparison` is invertible. -/
def PreservesImplication : Prop :=
  ∀ {X Y : T} (f : X ⟶ Y) (α ψ : D.Attr Y), IsIso (implComparison D f α ψ)

/-- The canonical deduction `((f · α) ∧ ϕ)Σf ⟶ α ∧ ϕΣf` over `Y` (page 6, condition (3)),
Mathlib's `frobeniusMorphism` of the adjunction `Σf ⊣ f · ( )`. -/
noncomputable def frobenius {X Y : T} (f : X ⟶ Y) (α : D.Attr Y) (φ : D.Attr X) :
    (D.exists f).obj ((D.subst f).obj α ⊗ φ) ⟶ α ⊗ (D.exists f).obj φ :=
  (frobeniusMorphism (D.subst f) (D.existsAdj f) α).app φ

/-- Frobenius reciprocity (page 6): every `frobenius` deduction is invertible. The paper defines
it as any of three equivalent conditions; this is the third. -/
def FrobeniusReciprocity : Prop :=
  ∀ {X Y : T} (f : X ⟶ Y) (α : D.Attr Y) (φ : D.Attr X), IsIso (frobenius D f α φ)

/-- The canonical deduction `(f · ϕ)Σx ⟶ f' · (ϕΣy)` over `X'` of a commutative square
`x ≫ f' = f ≫ y` (page 8), induced by the identity deduction on `ϕΣy`, that is by the unit of
`Σy ⊣ y · ( )`. -/
def beck {X X' Y Y' : T} {x : X ⟶ X'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {y : Y ⟶ Y'}
    (w : x ≫ f' = f ≫ y) (φ : D.Attr Y) :
    (D.exists x).obj ((D.subst f).obj φ) ⟶ (D.subst f').obj ((D.exists y).obj φ) :=
  ((D.existsAdj x).homEquiv _ _).symm
    ((D.subst f).map ((D.existsAdj y).unit.app φ) ≫ (D.substComp f y).inv.app _ ≫
      eqToHom (by rw [w]) ≫ (D.substComp x f').hom.app _)

/-- The Beck condition on one square: its canonical deduction is invertible for every `ϕ`. -/
def BeckSquare {X X' Y Y' : T} {x : X ⟶ X'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {y : Y ⟶ Y'}
    (w : x ≫ f' = f ≫ y) : Prop :=
  ∀ φ : D.Attr Y, IsIso (beck D w φ)

/-- The Beck condition (page 8): it holds on every pullback square. -/
def BeckCondition : Prop :=
  ∀ {X X' Y Y' : T} {x : X ⟶ X'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {y : Y ⟶ Y'}
    (h : IsPullback x f f' y), BeckSquare D h.w

theorem squareA {X Y : T} (f : X ⟶ Y) : lift (𝟙 X) f ≫ f ▷ Y = f ≫ lift (𝟙 Y) (𝟙 Y) := by
  ext <;> simp

theorem squareB (A : T) {X Y : T} (f : X ⟶ Y) : A ◁ f ≫ snd A Y = snd A X ≫ f := by
  simp

/-- Case (a) of the Beck condition (page 8), on the squares of `⟨X, f⟩`, `f`, `f × Y` and the
diagonal of `Y`. -/
def BeckA : Prop := ∀ {X Y : T} (f : X ⟶ Y), BeckSquare D (squareA f)

/-- Case (b) of the Beck condition (page 9), on the squares of `A × f`, the projections and `f`. -/
def BeckB : Prop := ∀ (A : T) {X Y : T} (f : X ⟶ Y), BeckSquare D (squareB A f)

/-- The external conjunction `α ⊠ ϕ = π_A · α ∧ π_X · ϕ` of type `A × X` of attributes of types
`A` and `X` (page 10), written `⊗` in the paper. -/
def boxtimes {A X : T} (α : D.Attr A) (φ : D.Attr X) : D.Attr (A ⊗ X) :=
  (D.subst (fst A X)).obj α ⊗ (D.subst (snd A X)).obj φ

/-- The middle-four interchange `θ : (X₁ × X₂)² ⟶ X₁² × X₂²` (page 10). -/
def middleFour (X₁ X₂ : T) : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ (X₁ ⊗ X₁) ⊗ (X₂ ⊗ X₂) :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))

/-- The swap `A × X ≅ X × A` in any cartesian monoidal category: in the types `T`, and in the
attributes of a type, where it swaps the factors of a conjunction. -/
def swapIso {C : Type*} [Category C] [CartesianMonoidalCategory C] (A X : C) :
    A ⊗ X ≅ X ⊗ A where
  hom := lift (snd _ _) (fst _ _)
  inv := lift (snd _ _) (fst _ _)

/-- The middle-four interchange is invertible. -/
def middleFourIso (X₁ X₂ : T) : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ≅ (X₁ ⊗ X₁) ⊗ (X₂ ⊗ X₂) where
  hom := middleFour X₁ X₂
  inv := lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))
  hom_inv_id := by ext <;> simp [middleFour]
  inv_hom_id := by ext <;> simp [middleFour]

end DisCoLean.LawvereEquality
