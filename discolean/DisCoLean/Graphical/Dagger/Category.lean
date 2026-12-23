import DisCoLean.Graphical.Dagger.Mirror

/-!
# Dagger categories

Dagger categories, and what a dagger has to respect in a symmetric monoidal and in a
symmetric traced one, after P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), Section 7. Mathlib has none of them.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v u' v'

/-- A dagger category: a contravariant involution that is the identity on objects. -/
class DaggerCategory (D : Type u') [Category.{v'} D] where
  /-- The dagger of a morphism. -/
  dagger {X Y : D} (f : X ⟶ Y) : Y ⟶ X
  dagger_id (X : D) : dagger (𝟙 X) = 𝟙 X
  dagger_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger {X Y : D} (f : X ⟶ Y) : dagger (dagger f) = f

export DaggerCategory (dagger)

/-- A dagger symmetric monoidal category: the dagger respects the tensor, and the
structural isomorphisms are unitary. -/
class DaggerSymmetricCategory (D : Type u') [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] extends DaggerCategory D where
  dagger_tensor {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y') : dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator (X Y Z : D) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor (X : D) : dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor (X : D) : dagger (ρ_ X).hom = (ρ_ X).inv
  dagger_braiding (X Y : D) : dagger (β_ X Y).hom = (β_ X Y).inv

/-- A dagger symmetric traced category: the dagger also respects the trace. -/
class DaggerTracedCategory (D : Type u') [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] [Traced D] extends DaggerSymmetricCategory D where
  dagger_trace {A B : D} (X : D) (f : A ⊗ X ⟶ B ⊗ X) :
    dagger (Traced.trace X f) = Traced.trace X (dagger f)

namespace DaggerCategory

  variable {D : Type u'} [Category.{v'} D] [DaggerCategory D]

  theorem dagger_eq_symm {X Y : D} {f : X ⟶ Y} {g : Y ⟶ X} (h : dagger f = g) : dagger g = f :=
    h ▸ dagger_dagger f

end DaggerCategory

section Both

  variable {S : Signature.{u, v}} {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

  /-- The boxes and their daggers, given a morphism for each box. -/
  def evalBoth [DaggerCategory D] :
      ∀ b : S.both.Box, (S.both.dom b).eval (D := D) F ⟶ (S.both.cod b).eval (D := D) F
    | .inl b => G b
    | .inr b => dagger (G b)

  /-- The dagger of a term with no dagger but on its boxes names the dagger. -/
  theorem eval_dagger [SymmetricCategory D] [Traced D] [DaggerTracedCategory D]
      {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
      f.dagger.eval (S := S.both) F (evalBoth F G) = dagger (f.eval (S := S.both) F (evalBoth F G)) := by
    induction f with
    | comp f g ihf ihg => exact (congrArg₂ (· ≫ ·) ihg ihf).trans (DaggerCategory.dagger_comp _ _).symm
    | tensor f g ihf ihg =>
      exact (congrArg₂ (· ⊗ₘ ·) ihf ihg).trans (DaggerSymmetricCategory.dagger_tensor _ _).symm
    | trace X f ih =>
      exact (congrArg (Traced.trace _) ih).trans (DaggerTracedCategory.dagger_trace _ _).symm
    | box b =>
      rcases b with b | b
      · rfl
      · exact (DaggerCategory.dagger_dagger _).symm
    | id X => exact (DaggerCategory.dagger_id _).symm
    | assoc X Y Z => exact (DaggerSymmetricCategory.dagger_associator _ _ _).symm
    | assocInv X Y Z =>
      exact (DaggerCategory.dagger_eq_symm (DaggerSymmetricCategory.dagger_associator _ _ _)).symm
    | leftUnitor X => exact (DaggerSymmetricCategory.dagger_leftUnitor _).symm
    | leftUnitorInv X =>
      exact (DaggerCategory.dagger_eq_symm (DaggerSymmetricCategory.dagger_leftUnitor _)).symm
    | rightUnitor X => exact (DaggerSymmetricCategory.dagger_rightUnitor _).symm
    | rightUnitorInv X =>
      exact (DaggerCategory.dagger_eq_symm (DaggerSymmetricCategory.dagger_rightUnitor _)).symm
    | braid X Y =>
      exact (SymmetricCategory.braiding_swap_eq_inv_braiding _ _).trans
        (DaggerSymmetricCategory.dagger_braiding _ _).symm

end Both

end DisCoLean.Graphical
