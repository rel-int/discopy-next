/-
The freeness theorem of Joyal and Street for autonomous categories: statement.
-/
import Canon.Autonomous.DiagramCategory

/-!
# Diagrams modulo planar isotopy form a free autonomous category

The diagrams of the graphical language of autonomous categories over an autonomous signature,
labelled by winding numbers and taken up to planar isotopy, are the morphisms of an autonomous
category, and this category is free over the signature.
-/

open CategoryTheory MonoidalCategory

namespace Autonomous

universe u u₂ v₂

/-- **The freeness theorem of Joyal and Street for autonomous categories** (Selinger,
Theorem 4.10).  Let `S` be an autonomous signature.  The diagrams over `S`, with their wires
labelled by winding numbers, form a free autonomous category over `S` when planar isotopic
diagrams are identified: the sequences of wire labels carry a rigid monoidal structure and an
interpretation `i` of `S` which make them the category of diagrams modulo planar isotopy
(morphisms are the isotopy classes of diagrams, composed by drawing one after the other and
multiplied by drawing one above the other), and this category with `i` is free over `S`.

Catalogue: qt-thm-joyal-street-freeness-theorem-for-autonomous-categories

First proved or stated (we believe): Joyal, Street (1988), Planar diagrams and tensor algebra.
See more: Selinger (2011), A survey of graphical languages for monoidal categories, Theorem 4.10

Convention: the category is given by its structure on the sequences of wire labels, the objects; freeness is the universal property with functors unique up to a unique monoidal isomorphism, tested against rigid monoidal categories of any size. -/
theorem diagrams_modulo_isotopy_free (S : Signature.{u}) :
    ∃ (_ : Category.{u} (List (S.Obj × ℤ))) (_ : MonoidalCategory (List (S.Obj × ℤ)))
      (_ : RigidCategory (List (S.Obj × ℤ))) (i : Interpretation S (List (S.Obj × ℤ))),
      IsDiagramsModuloIsotopy i ∧ IsFree.{u, u, u, u₂, v₂} i := sorry

end Autonomous
