import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.PUnit

/-! # Levels

A level of a category `C`, the "unity and identity of opposites" of F. William Lawvere,
*Categories of space and of quantity* (1992), p. 28, and the adjoint cylinder of *Display of
graphics and their applications, as exemplified by 2-categories and the Hegelian "taco"* (1989):
a functor `p : C ⥤ L` with a left adjoint section `iL` and a right adjoint section `iR`,
`iL ⊣ p ⊣ iR`, both full inclusions. The two subcategories are "identical" in themselves, both
equivalent to `L`, and "opposite" as subcategories of `C`; the composites `iL p` and `iR p` are
the coreflection and reflection of a space in the level, the skeleton and coskeleton in
combinatorial topology.

The adjunctions are Mathlib's `Adjunction.Triple iL p iR`. Only `iL` is asked to be full and
faithful; `iR` then is, by `Adjunction.Triple.fullyFaithfulEquiv`.
-/

open CategoryTheory Limits

universe w' w w₁' w₁ w₂' w₂ v u

namespace DisCoLean

/-- A level of a category `C` (Lawvere 1992, p. 28): a functor `p` onto a category `L` with a left
adjoint section `iL` and a right adjoint section `iR`, `iL` full and faithful. -/
structure Level (C : Type u) [Category.{v} C] where
  /-- The category the level is "in itself". -/
  L : Type w
  [cat : Category.{w'} L]
  /-- The left adjoint section, the inclusion of the discrete-like subcategory. -/
  iL : L ⥤ C
  /-- The functor onto the level. -/
  p : C ⥤ L
  /-- The right adjoint section, the inclusion of the codiscrete-like subcategory. -/
  iR : L ⥤ C
  /-- The adjunctions `iL ⊣ p ⊣ iR`. -/
  triple : Adjunction.Triple iL p iR
  [full : iL.Full]
  [faithful : iL.Faithful]

namespace Level

variable {C : Type u} [Category.{v} C]

attribute [instance] cat full faithful

variable (l : Level.{w', w} C)

/-- `iL` is fully faithful. -/
noncomputable def fullyFaithfulL : l.iL.FullyFaithful := .ofFullyFaithful l.iL

/-- `iR` is fully faithful, since `iL` is. -/
noncomputable def fullyFaithfulR : l.iR.FullyFaithful := l.triple.fullyFaithfulEquiv l.fullyFaithfulL

instance : l.iR.Full := l.fullyFaithfulR.full
instance : l.iR.Faithful := l.fullyFaithfulR.faithful

/-- The skeleton `iL p`, the coreflection in the level. -/
def sk : C ⥤ C := l.p ⋙ l.iL

/-- The coskeleton `iR p`, the reflection in the level. -/
def cosk : C ⥤ C := l.p ⋙ l.iR

/-- The two inclusions are sections of `p`: `p iL ≅ 1` and `p iR ≅ 1`. -/
theorem sections : Nonempty (l.iL ⋙ l.p ≅ 𝟭 l.L) ∧ Nonempty (l.iR ⋙ l.p ≅ 𝟭 l.L) :=
  ⟨⟨(asIso l.triple.adj₁.unit).symm⟩, ⟨asIso l.triple.adj₂.counit⟩⟩

/-- The skeleton and the coskeleton are idempotent. -/
theorem idempotent : Nonempty (l.sk ⋙ l.sk ≅ l.sk) ∧ Nonempty (l.cosk ⋙ l.cosk ≅ l.cosk) :=
  ⟨⟨Functor.isoWhiskerLeft l.p (Functor.isoWhiskerRight (asIso l.triple.adj₁.unit).symm l.iL ≪≫
      Functor.leftUnitor l.iL)⟩,
    ⟨Functor.isoWhiskerLeft l.p (Functor.isoWhiskerRight (asIso l.triple.adj₂.counit) l.iR ≪≫
      Functor.leftUnitor l.iR)⟩⟩

/-- The skeleton is left adjoint to the coskeleton. -/
noncomputable def skAdjCosk : l.sk ⊣ l.cosk := l.triple.adj₂.comp l.triple.adj₁

/-- A level is lower than another when each of its two subcategories lies in the corresponding
subcategory of the other (p. 29). -/
def Le (l : Level.{w₁', w₁} C) (l' : Level.{w₂', w₂} C) : Prop :=
  (∀ a, l'.iL.essImage (l.iL.obj a)) ∧ ∀ a, l'.iR.essImage (l.iR.obj a)

/-- A level is qualitatively lower than another when both of its subcategories lie in the right
adjoint subcategory of the other (p. 29). -/
def QualLe (l : Level.{w₁', w₁} C) (l' : Level.{w₂', w₂} C) : Prop :=
  (∀ a, l'.iR.essImage (l.iL.obj a)) ∧ ∀ a, l'.iR.essImage (l.iR.obj a)

/-- The Aufhebung of a level (p. 29): a smallest level qualitatively higher than it. -/
def IsAufhebung (l : Level.{w₁', w₁} C) (l' : Level.{w', w} C) : Prop :=
  QualLe l l' ∧ ∀ l'' : Level.{w', w} C, QualLe l l'' → Le l' l''

/-- On a level onto a category with one object and one morphism, the two inclusions are the
initial and the terminal object (p. 28). -/
theorem initial_terminal_of_unique [Unique l.L] [∀ a b : l.L, Subsingleton (a ⟶ b)] (a : l.L) :
    Nonempty (IsInitial (l.iL.obj a)) ∧ Nonempty (IsTerminal (l.iR.obj a)) :=
  ⟨⟨IsInitial.ofUniqueHom
      (fun X => (l.triple.adj₁.homEquiv a X).symm (eqToHom (Subsingleton.elim _ _)))
      fun X _ => (l.triple.adj₁.homEquiv a X).injective (Subsingleton.elim _ _)⟩,
    ⟨IsTerminal.ofUniqueHom (fun X => l.triple.adj₂.homEquiv X a (eqToHom (Subsingleton.elim _ _)))
      fun X _ => (l.triple.adj₂.homEquiv X a).symm.injective (Subsingleton.elim _ _)⟩⟩

/-- Dimension minus infinity (p. 28): a category with initial and terminal objects has a level
onto the terminal category, whose two inclusions pick the initial and the terminal object. -/
noncomputable def minusInfinity [HasInitial C] [HasTerminal C] : Level.{0, 0} C where
  L := Discrete PUnit
  iL := (Functor.const _).obj (⊥_ C)
  p := Functor.star C
  iR := (Functor.const _).obj (⊤_ C)
  triple :=
    { adj₁ := Adjunction.mkOfHomEquiv
        { homEquiv := fun _ X =>
            { toFun := fun _ => eqToHom (Subsingleton.elim _ _)
              invFun := fun _ => initial.to X
              left_inv := fun _ => initial.hom_ext _ _
              right_inv := fun _ => Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm := fun _ _ => initial.hom_ext _ _
          homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
      adj₂ := Adjunction.mkOfHomEquiv
        { homEquiv := fun X _ =>
            { toFun := fun _ => terminal.from X
              invFun := fun _ => eqToHom (Subsingleton.elim _ _)
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => terminal.hom_ext _ _ }
          homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
          homEquiv_naturality_right := fun _ _ => terminal.hom_ext _ _ } }
  full := ⟨fun {a b} _ => ⟨eqToHom (Subsingleton.elim a b), initial.hom_ext _ _⟩⟩
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩

theorem minusInfinity_iL [HasInitial C] [HasTerminal C] (a : Discrete PUnit) :
    (minusInfinity (C := C)).iL.obj a = ⊥_ C := rfl

theorem minusInfinity_iR [HasInitial C] [HasTerminal C] (a : Discrete PUnit) :
    (minusInfinity (C := C)).iR.obj a = ⊤_ C := rfl

end Level

end DisCoLean
