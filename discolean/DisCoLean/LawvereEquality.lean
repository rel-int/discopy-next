import DisCoLean.Hyperdoctrine
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Equality in hyperdoctrines and the comprehension schema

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

/-- A 2-cell of `LocallyDiscrete` is an equality, so its component at an attribute is a
transport. -/
theorem map₂_app {a b : LocallyDiscrete Tᵒᵖ} {f g : a ⟶ b} (θ : f ⟶ g) (W) :
    (D.P.map₂ θ).toNatTrans.app W = eqToHom (by rw [LocallyDiscrete.eq_of_hom θ]) := by
  obtain rfl := LocallyDiscrete.eq_of_hom θ
  obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
  simp

/-- Substituting `g`, then the identity, is substituting `𝟙 ≫ g`, by `substId`. -/
theorem substComp_id_left_inv_app {Y Z : T} (g : Y ⟶ Z) (W : D.Attr Z) :
    (D.substComp (𝟙 Y) g).inv.app W =
      (D.substId Y).hom.app ((D.subst g).obj W) ≫ eqToHom (by simp) := by
  simp [Doctrine.substComp, Doctrine.substId, Cat.Hom.toNatIso]
  rw [Pseudofunctor.mapComp_id_right_inv]
  simp [map₂_app]
  rfl

/-- The associativity of `substComp`, at an attribute `A`: the two ways of composing three
substitutions agree up to transport. -/
theorem substComp_assoc_inv_app {W X Y Z : T} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (A : D.Attr Z) :
    (D.subst f).map ((D.substComp g h).inv.app A) ≫ (D.substComp f (g ≫ h)).inv.app A =
      (D.substComp f g).inv.app ((D.subst h).obj A) ≫ (D.substComp (f ≫ g) h).inv.app A ≫
        eqToHom (by simp) := by
  have := D.P.mapComp_assoc_right_inv_app h.op.toLoc g.op.toLoc f.op.toLoc A
  simp only [Doctrine.substComp, Cat.Hom.toNatIso, map₂_app] at this ⊢
  erw [reassoc_of% this, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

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

/-! ## Section 2: the comprehension schema -/

/-- The attribute `1_E Σp` of type `B` of a term `p : E ⟶ B`, its image (page 12). -/
def extent {B : T} (p : Over B) : D.Attr B := (D.exists p.hom).obj (𝟙_ _)

/-- The action of `extent` on a commutative triangle `h : p ⟶ q` over `B` (page 12): the deduction
`1_E Σp ⟶ 1_F Σq` adjoint to `1_E ⟶ h · 1_F ⟶ h · q · (1_F Σq) = p · (1_F Σq)`. -/
def extentMap {B : T} {p q : Over B} (h : p ⟶ q) : extent D p ⟶ extent D q :=
  ((D.existsAdj p.hom).homEquiv _ _).symm
    ((D.existsAdj h.left).homEquiv _ _ (toUnit _) ≫
      (D.subst h.left).map ((D.existsAdj q.hom).unit.app (𝟙_ _)) ≫
      (D.substComp h.left q.hom).inv.app _ ≫ eqToHom (by rw [Over.w h]; rfl))

/-- The adjoint of `extentMap` at an identity is the unit, for any term `f` equal to the
identity, so that `f` can be substituted. -/
theorem extentMap_id_aux {X Y : T} (q : X ⟶ Y) (f : X ⟶ X) (hf : f = 𝟙 X)
    (e : (D.subst (f ≫ q)).obj ((D.exists q).obj (𝟙_ _)) =
      (D.subst q).obj ((D.exists q).obj (𝟙_ _))) :
    ((D.existsAdj f).unit.app (𝟙_ _) ≫ (D.subst f).map (toUnit _)) ≫
      (D.subst f).map ((D.existsAdj q).unit.app (𝟙_ _)) ≫
        (D.substComp f q).inv.app _ ≫ eqToHom e = (D.existsAdj q).unit.app (𝟙_ _) := by
  subst hf
  have ht : (D.existsAdj (𝟙 X)).unit.app (𝟙_ _) ≫ (D.subst (𝟙 X)).map (toUnit _) =
      (D.substId _).inv.app (𝟙_ _) :=
    (isTerminalTensorUnit.isTerminalObj (D.subst _)).hom_ext _ _
  rw [ht, ← Category.assoc, ← NatTrans.naturality, Category.assoc, substComp_id_left_inv_app]
  simp

/-- `extentMap` of a composite is the composite, for terms `p`, `q` over `B` given by
equations, so that they can be substituted. -/
theorem extentMap_comp_aux {E F G B : T} (h : E ⟶ F) (k : F ⟶ G) (r : G ⟶ B) (q : F ⟶ B)
    (p : E ⟶ B) (hq : k ≫ r = q) (hp : h ≫ q = p)
    (e₁ : (D.subst ((h ≫ k) ≫ r)).obj ((D.exists r).obj (𝟙_ _)) =
      (D.subst p).obj ((D.exists r).obj (𝟙_ _)))
    (e₂ : (D.subst (h ≫ q)).obj ((D.exists q).obj (𝟙_ _)) =
      (D.subst p).obj ((D.exists q).obj (𝟙_ _)))
    (e₃ : (D.subst (k ≫ r)).obj ((D.exists r).obj (𝟙_ _)) =
      (D.subst q).obj ((D.exists r).obj (𝟙_ _))) :
    ((D.existsAdj p).homEquiv (𝟙_ _) _).symm
      ((D.existsAdj (h ≫ k)).homEquiv _ _ (toUnit _) ≫
        (D.subst (h ≫ k)).map ((D.existsAdj r).unit.app (𝟙_ _)) ≫
        (D.substComp (h ≫ k) r).inv.app _ ≫ eqToHom e₁) =
    ((D.existsAdj p).homEquiv (𝟙_ _) _).symm
      ((D.existsAdj h).homEquiv _ _ (toUnit _) ≫
        (D.subst h).map ((D.existsAdj q).unit.app (𝟙_ _)) ≫
        (D.substComp h q).inv.app _ ≫ eqToHom e₂) ≫
    ((D.existsAdj q).homEquiv _ _).symm
      ((D.existsAdj k).homEquiv _ _ (toUnit _) ≫
        (D.subst k).map ((D.existsAdj r).unit.app (𝟙_ _)) ≫
        (D.substComp k r).inv.app _ ≫ eqToHom e₃) := by
  subst hq hp
  apply ((D.existsAdj _).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rw [← (D.substComp h (k ≫ r)).inv.naturality, Functor.comp_map, ← Functor.map_comp_assoc,
    ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  simp only [Functor.map_comp, Category.assoc]
  rw [substComp_assoc_inv_app]
  erw [(D.substComp h k).inv.naturality_assoc]
  have hA : (D.existsAdj h).homEquiv (𝟙_ _) _ (toUnit _) ≫
      (D.subst h).map ((D.existsAdj k).homEquiv _ _ (toUnit _)) ≫
        (D.substComp h k).inv.app (𝟙_ _) =
      (D.existsAdj (h ≫ k)).homEquiv (𝟙_ _) _ (toUnit _) :=
    (isTerminalTensorUnit.isTerminalObj (D.subst _)).hom_ext _ _
  rw [← hA]
  simp only [Category.assoc]

/-- The adjoint of `extentMap h` then `c`, for a term `p` equal to `h ≫ q`, so that `p` can be
substituted. -/
theorem extentMap_comp_counit_aux {E F B : T} (h : E ⟶ F) (q : F ⟶ B) (p : E ⟶ B)
    (hp : h ≫ q = p) {ψ : D.Attr B} (c : (D.exists q).obj (𝟙_ _) ⟶ ψ)
    (e : (D.subst (h ≫ q)).obj ((D.exists q).obj (𝟙_ _)) =
      (D.subst p).obj ((D.exists q).obj (𝟙_ _)))
    (e' : (D.subst (h ≫ q)).obj ψ = (D.subst p).obj ψ) :
    (D.existsAdj p).homEquiv _ _ (((D.existsAdj p).homEquiv (𝟙_ _) _).symm
      ((D.existsAdj h).homEquiv _ _ (toUnit _) ≫
        (D.subst h).map ((D.existsAdj q).unit.app (𝟙_ _)) ≫
        (D.substComp h q).inv.app _ ≫ eqToHom e) ≫ c) =
    (D.existsAdj h).homEquiv _ _ (toUnit _) ≫
      (D.subst h).map ((D.existsAdj q).homEquiv _ _ c) ≫
      (D.substComp h q).inv.app ψ ≫ eqToHom e' := by
  subst hp
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  erw [← (D.substComp h q).inv.naturality, Adjunction.homEquiv_unit, Functor.map_comp]
  simp only [Category.assoc]
  rfl

/-- The deduction `1_E ⟶ p · ψ` adjoint to `extentMap h` then `c` is `h` substituted into the
adjoint of `c`. -/
theorem homEquiv_extentMap_comp {B : T} {p q : Over B} (h : p ⟶ q) {ψ : D.Attr B}
    (c : extent D q ⟶ ψ) :
    (D.existsAdj p.hom).homEquiv _ _ (extentMap D h ≫ c) =
      (D.existsAdj h.left).homEquiv _ _ (toUnit _) ≫
        (D.subst h.left).map ((D.existsAdj q.hom).homEquiv _ _ c) ≫
        (D.substComp h.left q.hom).inv.app ψ ≫ eqToHom (by rw [Over.w h]) :=
  extentMap_comp_counit_aux D h.left q.hom p.hom (Over.w h) c _ _

/-- The comprehension schema (page 12): `extent : (T, B) ⥤ P(B)` has a right adjoint
`ψ ↦ {B : ψ}`, given here as a universal arrow for each `ψ`: an extension `p_ψ : {B : ψ} ⟶ B`
and a deduction `1 Σp_ψ ⟶ ψ` through which every deduction `1_E Σp ⟶ ψ` factors by a unique
term `E ⟶ {B : ψ}` over `B`. This is the bijection of page 13, natural in `p`. -/
structure Comprehension where
  /-- The extension `p_ψ : {B : ψ} ⟶ B` of an attribute `ψ`. -/
  ext {B : T} (ψ : D.Attr B) : Over B
  /-- The counit `1 Σp_ψ ⟶ ψ`. -/
  counit {B : T} (ψ : D.Attr B) : extent D (ext ψ) ⟶ ψ
  /-- Every deduction `1_E Σp ⟶ ψ` is the counit after a unique term over `B`. -/
  universal {B : T} (ψ : D.Attr B) (p : Over B) (d : extent D p ⟶ ψ) :
    ∃! h : p ⟶ ext ψ, extentMap D h ≫ counit ψ = d

end DisCoLean.LawvereEquality
