import DisCoLean.Graphical.Compact.Bend

/-!
# Coherence for compact closed categories

Theorem 4.33 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347): an equation between terms of compact closed
categories follows from the axioms if and only if the diagrams of its two sides are
isomorphic.

When the diagrams are isomorphic, the translations of the two sides are equal in
every symmetric traced category, by Theorem 5.22. A compact closed category is one,
and there the translation names the bent morphism, which determines the morphism.
-/

namespace DisCoLean.Graphical.Compact

open CategoryTheory MonoidalCategory

universe u v

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-- Two terms with isomorphic diagrams are equal in every compact closed category. -/
theorem eval_eq_of_iso {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [LeftRigidCategory D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)
    {f g : Term S X Y} (h : Graphical.Diagram.Iso f.diagram g.diagram) :
    f.eval F G = g.eval F G := by
  let : Traced D := traced
  have e : evalFlat F G f.flat = evalFlat F G g.flat :=
    Graphical.eval_eq_of_iso (S := S.flat) F (fun b => bendObj F (G b)) h
  exact bend_injective (turns_spec F X) (turns_spec F Y)
    ((bend_eval F G f).trans (e.trans (bend_eval F G g).symm))

namespace Free

  /-- An object term names itself in the free compact closed category. -/
  theorem eval_ob : ∀ X : Obj S.Ob, X.eval (D := Free S) Obj.of = ob X
    | .of _ => rfl
    | .unit => rfl
    | .tensor X Y => congrArg₂ Obj.tensor (eval_ob X) (eval_ob Y)
    | .dual X => congrArg Obj.dual (eval_ob X)

  /-- The boxes, as morphisms of the free compact closed category. -/
  def box (b : S.Box) : (S.dom b).eval (D := Free S) Obj.of ⟶ (S.cod b).eval (D := Free S) Obj.of :=
    eqToHom (eval_ob _) ≫ of (.box b) ≫ eqToHom (eval_ob _).symm

  /-- A term names itself in the free compact closed category. -/
  theorem eval_of {X Y : Obj S.Ob} (f : Term S X Y) : HEq (f.eval (D := Free S) Obj.of box) (of f) := by
    have key {X' X Y' Y : Free S} (hX : X' = X) (hY : Y' = Y) (f : X ⟶ Y) :
        HEq (eqToHom hX ≫ f ≫ eqToHom hY.symm) f := by subst hX hY; simp
    have key₁ (k : ∀ X : Free S, Σ A B : Free S, (A ⟶ B)) {X' X : Free S} (h : X' = X) :
        HEq (k X').2.2 (k X).2.2 := by subst h; rfl
    induction f with
    | id X => exact key₁ (fun X => ⟨X, X, 𝟙 X⟩) (eval_ob X)
    | @comp X Y Z f g ihf ihg =>
      have {X' X Y' Y Z' Z : Free S} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) {f' : X' ⟶ Y'}
          {f : X ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} (hf : HEq f' f) (hg : HEq g' g) :
          HEq (f' ≫ g') (f ≫ g) := by subst hX hY hZ hf hg; rfl
      exact this (eval_ob X) (eval_ob Y) (eval_ob Z) ihf ihg
    | @tensor X Y X₁ Y₁ f g ihf ihg =>
      have {X' X Y' Y Z' Z W' W : Free S} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) (hW : W' = W)
          {f' : X' ⟶ Y'} {f : X ⟶ Y} {g' : Z' ⟶ W'} {g : Z ⟶ W} (hf : HEq f' f) (hg : HEq g' g) :
          HEq (f' ⊗ₘ g') (f ⊗ₘ g) := by subst hX hY hZ hW hf hg; rfl
      exact this (eval_ob X) (eval_ob Y) (eval_ob X₁) (eval_ob Y₁) ihf ihg
    | assoc X Y Z =>
      have {X' X Y' Y Z' Z : Free S} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) :
          HEq (α_ X' Y' Z').hom (α_ X Y Z).hom := by subst hX hY hZ; rfl
      exact this (eval_ob X) (eval_ob Y) (eval_ob Z)
    | assocInv X Y Z =>
      have {X' X Y' Y Z' Z : Free S} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) :
          HEq (α_ X' Y' Z').inv (α_ X Y Z).inv := by subst hX hY hZ; rfl
      exact this (eval_ob X) (eval_ob Y) (eval_ob Z)
    | leftUnitor X => exact key₁ (fun X => ⟨_, _, (λ_ X).hom⟩) (eval_ob X)
    | leftUnitorInv X => exact key₁ (fun X => ⟨_, _, (λ_ X).inv⟩) (eval_ob X)
    | rightUnitor X => exact key₁ (fun X => ⟨_, _, (ρ_ X).hom⟩) (eval_ob X)
    | rightUnitorInv X => exact key₁ (fun X => ⟨_, _, (ρ_ X).inv⟩) (eval_ob X)
    | braid X Y =>
      have {X' X Y' Y : Free S} (hX : X' = X) (hY : Y' = Y) : HEq (β_ X' Y').hom (β_ X Y).hom := by
        subst hX hY; rfl
      exact this (eval_ob X) (eval_ob Y)
    | unit X => exact key₁ (fun X => ⟨_, _, η_ (ᘁX) X⟩) (eval_ob X)
    | counit X => exact key₁ (fun X => ⟨_, _, ε_ (ᘁX) X⟩) (eval_ob X)
    | box b => exact key (eval_ob _) (eval_ob _) _

end Free

/-- **Coherence for compact closed categories** (Theorem 4.33). An equation follows
from the axioms if and only if the two diagrams are isomorphic. -/
theorem follows_iff_iso (f g : Term S X Y) :
    Follows f g ↔ Graphical.Diagram.Iso f.diagram g.diagram := by
  refine ⟨Follows.iso, fun h => Free.of_eq.1 (eq_of_heq ?_)⟩
  exact (Free.eval_of f).symm.trans
    ((heq_of_eq (eval_eq_of_iso (D := Free S) Obj.of Free.box h)).trans (Free.eval_of g))

end DisCoLean.Graphical.Compact
