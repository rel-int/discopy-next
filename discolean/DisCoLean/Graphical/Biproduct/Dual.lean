import DisCoLean.Graphical.Product.Moves

/-!
# The dual of a term

A term of symmetric monoidal categories read from its output to its input, given what
each box becomes. It takes equations that follow from the axioms to such equations, and
equations up to some pictures to equations up to their duals. This is how P. Selinger,
*A survey of graphical languages for monoidal categories* (arXiv:0908.3347), Section 6,
obtains coproducts from products.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v w

namespace Symmetric

variable {S : Signature.{u, v}} {B : Type w} {d c : B → Obj S.Ob}

/-- The dual of a term, where the box `b` becomes `φ b`. -/
def Term.dual (φ : ∀ b : S.Box, Term ⟨S.Ob, B, d, c⟩ (S.cod b) (S.dom b)) :
    {X Y : Obj S.Ob} → Term S X Y → Term ⟨S.Ob, B, d, c⟩ Y X
  | _, _, .id X => .id (S := ⟨S.Ob, B, d, c⟩) X
  | _, _, .comp f g => .comp (g.dual φ) (f.dual φ)
  | _, _, .tensor f g => .tensor (f.dual φ) (g.dual φ)
  | _, _, .assoc X Y Z => .assocInv (S := ⟨S.Ob, B, d, c⟩) X Y Z
  | _, _, .assocInv X Y Z => .assoc (S := ⟨S.Ob, B, d, c⟩) X Y Z
  | _, _, .leftUnitor X => .leftUnitorInv (S := ⟨S.Ob, B, d, c⟩) X
  | _, _, .leftUnitorInv X => .leftUnitor (S := ⟨S.Ob, B, d, c⟩) X
  | _, _, .rightUnitor X => .rightUnitorInv (S := ⟨S.Ob, B, d, c⟩) X
  | _, _, .rightUnitorInv X => .rightUnitor (S := ⟨S.Ob, B, d, c⟩) X
  | _, _, .braid X Y => .braid (S := ⟨S.Ob, B, d, c⟩) Y X
  | _, _, .box b => φ b

variable (φ : ∀ b : S.Box, Term ⟨S.Ob, B, d, c⟩ (S.cod b) (S.dom b))

theorem Term.dual_dual (ψ : ∀ b : B, Term S (c b) (d b)) (h : ∀ b, (φ b).dual ψ = .box b)
    {X Y : Obj S.Ob} (f : Term S X Y) : (f.dual φ).dual (S := ⟨S.Ob, B, d, c⟩) ψ = f := by
  induction f with
  | comp f g ihf ihg => exact congrArg₂ Term.comp ihf ihg
  | tensor f g ihf ihg => exact congrArg₂ Term.tensor ihf ihg
  | box b => exact h b
  | _ => rfl

open Symmetric.Free in
/-- When an equation follows from the axioms, so does its dual. -/
theorem Follows.dual {X Y : Obj S.Ob} {f g : Term S X Y} (h : Follows f g) :
    Follows (f.dual φ) (g.dual φ) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih' ih
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | id_comp => exact .comp_id ..
  | comp_id => exact .id_comp ..
  | comp_assoc => exact .symm (.comp_assoc ..)
  | tensor_id => exact .tensor_id ..
  | tensor_comp => exact .tensor_comp ..
  | assoc_inv => exact .assoc_inv ..
  | inv_assoc => exact .inv_assoc ..
  | leftUnitor_inv => exact .leftUnitor_inv ..
  | inv_leftUnitor => exact .inv_leftUnitor ..
  | rightUnitor_inv => exact .rightUnitor_inv ..
  | inv_rightUnitor => exact .inv_rightUnitor ..
  | assoc_natural f g h =>
    exact of_eq.1 (associator_inv_naturality (of (f.dual φ)) (of (g.dual φ)) (of (h.dual φ))).symm
  | leftUnitor_natural f => exact of_eq.1 (leftUnitor_inv_naturality (of (f.dual φ))).symm
  | rightUnitor_natural f => exact of_eq.1 (rightUnitor_inv_naturality (of (f.dual φ))).symm
  | pentagon W X Y Z =>
    exact .trans (.comp_assoc ..) (of_eq.1 (@pentagon_inv (Free ⟨S.Ob, B, d, c⟩) _ _ W X Y Z))
  | triangle X Y => exact of_eq.1 (triangle_assoc_comp_left_inv (C := Free ⟨S.Ob, B, d, c⟩) X Y)
  | braid_natural f g => exact .symm (.braid_natural (g.dual φ) (f.dual φ))
  | braid_braid => exact .braid_braid ..
  | hexagon X Y Z => exact .trans (.comp_assoc ..) (.trans (.hexagon_inv (S := ⟨S.Ob, B, d, c⟩) Y Z X) (.symm (.comp_assoc ..)))
  | hexagon_inv X Y Z => exact .trans (.comp_assoc ..) (.trans (.hexagon (S := ⟨S.Ob, B, d, c⟩) Z X Y) (.symm (.comp_assoc ..)))

end Symmetric

variable {S : Signature.{u, v}} {M : Pictures S} {X Y : Obj S.Ob} {f g : Symmetric.Term S X Y}

theorem Upto.mono {M' : Pictures S} (H : ∀ ⦃X Y⦄ ⦃l r : Symmetric.Term S X Y⦄, M l r → Upto M' l r)
    (h : Upto M f g) : Upto M' f g := by
  induction h with
  | of h => exact .of h
  | move h => exact H h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | tensor _ _ ih ih' => exact .tensor ih ih'

/-- An equation up to some pictures gives its dual, up to what gives their duals. -/
theorem Upto.dual {B : Type w} {d c : B → Obj S.Ob}
    (φ : ∀ b : S.Box, Symmetric.Term ⟨S.Ob, B, d, c⟩ (S.cod b) (S.dom b)) {M' : Pictures ⟨S.Ob, B, d, c⟩}
    (H : ∀ ⦃X Y⦄ ⦃l r : Symmetric.Term S X Y⦄, M l r → Upto M' (l.dual φ) (r.dual φ))
    (h : Upto M f g) : Upto M' (f.dual φ) (g.dual φ) := by
  induction h with
  | of h => exact .of (h.dual φ)
  | move h => exact H h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih' ih
  | tensor _ _ ih ih' => exact .tensor ih ih'

end DisCoLean.Graphical
