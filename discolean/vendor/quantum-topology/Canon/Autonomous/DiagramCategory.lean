/-
The category of diagrams of the graphical language of autonomous categories.
-/
import Canon.Autonomous.Free
import Canon.Autonomous.Isotopy

/-!
# The category of diagrams modulo planar isotopy

The diagrams of the graphical language of autonomous categories are the morphisms of a
category once planar isotopic diagrams are identified.  Its objects are the sequences of wire
labels.  Two diagrams are composed by drawing the second to the right of the first, and their
tensor product is formed by drawing the first above the second.  A diagram in which nothing
happens is an identity, a wire that turns back once is an evaluation or a coevaluation, and a
single box interprets its morphism variable.

`IsDiagramsModuloIsotopy` says that a rigid monoidal structure on the sequences of wire labels,
together with an interpretation of the signature, is this category.
-/

open CategoryTheory MonoidalCategory

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- The diagram `F` is the diagram `D` followed by the diagram `E`: the right side of `D` is the
left side of `E`, the outputs of `D` are the inputs of `E`, at the same heights, and `F`
consists of the edges and boxes of both, between the left side of `D` and the right side
of `E`. -/
def IsComp (F D E : Diagram S) : Prop :=
  D.right = E.left ∧ D.outs = E.ins ∧ F.left = D.left ∧ F.right = E.right ∧
  F.ins = D.ins ∧ F.outs = E.outs ∧
  (∀ b, b ∈ F.boxes ↔ b ∈ D.boxes ∨ b ∈ E.boxes) ∧
  ∀ e, e ∈ F.edges ↔ e ∈ D.edges ∨ e ∈ E.edges

/-- The diagram `F` is the diagram `D` drawn above the diagram `E`: the three diagrams have the
same left and right sides, the rectangle of `E` lies below that of `D`, and `F` consists of the
edges and boxes of both; its inputs are those of `D` followed by those of `E`, and likewise for
its outputs. -/
def IsTensor (F D E : Diagram S) : Prop :=
  D.left = E.left ∧ D.right = E.right ∧ E.top ≤ D.bottom ∧ F.left = D.left ∧ F.right = D.right ∧
  F.ins = D.ins ++ E.ins ∧ F.outs = D.outs ++ E.outs ∧
  (∀ b, b ∈ F.boxes ↔ b ∈ D.boxes ∨ b ∈ E.boxes) ∧
  ∀ e, e ∈ F.edges ↔ e ∈ D.edges ∨ e ∈ E.edges

/-- The point `p` is a turning point of the diagram `D`: it is not a box, and the winding number
changes there, from an edge that ends at `p` to the edge that starts at `p`.  So a wire turns
back at `p`. -/
def IsTurn (D : Diagram S) (p : ℝ × ℝ) : Prop :=
  p ∉ D.boxes.map Prod.fst ∧
    ∃ e ∈ D.edges, ∃ e' ∈ D.edges, e.tgt = p ∧ e'.src = p ∧ e.num ≠ e'.num

end Diagram

/-- A rigid monoidal structure on the sequences of wire labels over the signature `S`, with the
interpretation `i` of `S`, is the category of diagrams modulo planar isotopy.

On objects, the tensor product of two sequences is their concatenation and the unit is the empty
sequence; a dual of a sequence has its wires in the opposite order, with every winding number
raised by `1` for the right dual and lowered by `1` for the left dual; and `i` sends an object
variable `A` to the single wire `(A, 0)`.

On morphisms, for some relation `rep f D`, read as `D` represents `f`,

* a diagram representing `f : X ⟶ Y` has domain `X` and codomain `Y`; every diagram represents
  exactly one morphism, every morphism is represented, and the diagrams representing `f` form
  one class of planar isotopy;
* a diagram of `f` followed by a diagram of `g` represents `f ≫ g`, one drawn above the other
  represents `f ⊗ₘ g`, and diagrams so arranged exist for all `f` and `g`;
* a diagram without boxes and turning points represents the identity, the associator and the
  unitors with its domain;
* a diagram without boxes and with at most one turning point represents the evaluation or the
  coevaluation of a dual of a single wire, whichever has its domain and codomain;
* a diagram with one box `f`, no turning point and the domain and codomain of `i.hom f`
  represents it.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1

Convention: a property of a rigid monoidal structure on the sequences of wire labels (the objects; their tensor product is concatenation): a relation `D represents f` makes morphisms the planar isotopy classes; composition reads left to right, tensor top to bottom; Mathlib's right dual of (A, n) is (A, n + 1). -/
def IsDiagramsModuloIsotopy {S : Signature.{u}} [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
    (i : Interpretation S (List (S.Obj × ℤ))) : Prop :=
  (∀ X Y : List (S.Obj × ℤ), X ⊗ Y = X ++ Y) ∧ 𝟙_ (List (S.Obj × ℤ)) = [] ∧
  (∀ X : List (S.Obj × ℤ), Xᘁ = X.reverse.map fun w => (w.1, w.2 + 1)) ∧
  (∀ X : List (S.Obj × ℤ), (ᘁX : List (S.Obj × ℤ)) = X.reverse.map fun w => (w.1, w.2 - 1)) ∧
  (∀ a : S.Obj, i.obj a = [(a, 0)]) ∧
  ∃ rep : ∀ {X Y : List (S.Obj × ℤ)}, (X ⟶ Y) → Diagram S → Prop,
    (∀ {X Y : List (S.Obj × ℤ)} (f : X ⟶ Y) (D : Diagram S), rep f D → D.dom = X ∧ D.cod = Y) ∧
    (∀ D : Diagram S, ∃ f : D.dom ⟶ D.cod, rep f D) ∧
    (∀ {X Y : List (S.Obj × ℤ)} (f : X ⟶ Y), ∃ D : Diagram S, rep f D) ∧
    (∀ {X Y : List (S.Obj × ℤ)} (f : X ⟶ Y) (D D' : Diagram S), rep f D →
      (rep f D' ↔ D.PlanarIsotopic D')) ∧
    (∀ {X Y : List (S.Obj × ℤ)} (f g : X ⟶ Y) (D : Diagram S), rep f D → rep g D → f = g) ∧
    (∀ {X Y Z : List (S.Obj × ℤ)} (f : X ⟶ Y) (g : Y ⟶ Z) (D E F : Diagram S),
      rep f D → rep g E → F.IsComp D E → rep (f ≫ g) F) ∧
    (∀ {X Y Z : List (S.Obj × ℤ)} (f : X ⟶ Y) (g : Y ⟶ Z),
      ∃ D E F : Diagram S, rep f D ∧ rep g E ∧ F.IsComp D E) ∧
    (∀ {X Y X' Y' : List (S.Obj × ℤ)} (f : X ⟶ Y) (g : X' ⟶ Y') (D E F : Diagram S),
      rep f D → rep g E → F.IsTensor D E → rep (f ⊗ₘ g) F) ∧
    (∀ {X Y X' Y' : List (S.Obj × ℤ)} (f : X ⟶ Y) (g : X' ⟶ Y'),
      ∃ D E F : Diagram S, rep f D ∧ rep g E ∧ F.IsTensor D E) ∧
    (∀ (X : List (S.Obj × ℤ)) (D : Diagram S), D.boxes = [] → (∀ p, ¬ D.IsTurn p) →
      D.dom = X → rep (𝟙 X) D) ∧
    (∀ (X Y Z : List (S.Obj × ℤ)) (D : Diagram S), D.boxes = [] → (∀ p, ¬ D.IsTurn p) →
      D.dom = (X ⊗ Y) ⊗ Z → rep (α_ X Y Z).hom D) ∧
    (∀ (X : List (S.Obj × ℤ)) (D : Diagram S), D.boxes = [] → (∀ p, ¬ D.IsTurn p) →
      D.dom = 𝟙_ (List (S.Obj × ℤ)) ⊗ X → rep (λ_ X).hom D) ∧
    (∀ (X : List (S.Obj × ℤ)) (D : Diagram S), D.boxes = [] → (∀ p, ¬ D.IsTurn p) →
      D.dom = X ⊗ 𝟙_ (List (S.Obj × ℤ)) → rep (ρ_ X).hom D) ∧
    (∀ (w : S.Obj × ℤ) (D : Diagram S), D.boxes = [] →
      (∀ p q, D.IsTurn p → D.IsTurn q → p = q) →
      (D.dom = ([w] : List (S.Obj × ℤ))ᘁ ⊗ [w] → D.cod = 𝟙_ (List (S.Obj × ℤ)) →
        rep (ε_ [w] ([w] : List (S.Obj × ℤ))ᘁ) D) ∧
      (D.dom = 𝟙_ (List (S.Obj × ℤ)) → D.cod = [w] ⊗ ([w] : List (S.Obj × ℤ))ᘁ →
        rep (η_ [w] ([w] : List (S.Obj × ℤ))ᘁ) D) ∧
      (D.dom = [w] ⊗ (ᘁ[w] : List (S.Obj × ℤ)) → D.cod = 𝟙_ (List (S.Obj × ℤ)) →
        rep (ε_ (ᘁ[w] : List (S.Obj × ℤ)) [w]) D) ∧
      (D.dom = 𝟙_ (List (S.Obj × ℤ)) → D.cod = (ᘁ[w] : List (S.Obj × ℤ)) ⊗ [w] →
        rep (η_ (ᘁ[w] : List (S.Obj × ℤ)) [w]) D)) ∧
    ∀ (f : S.Mor) (D : Diagram S), D.boxes.map Prod.snd = [f] → (∀ p, ¬ D.IsTurn p) →
      D.dom = (S.dom f).eval i.obj → D.cod = (S.cod f).eval i.obj → rep (i.hom f) D

end Autonomous
