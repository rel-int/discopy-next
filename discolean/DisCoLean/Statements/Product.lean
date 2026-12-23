import DisCoLean.Graphical.Product.Coherence
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# What is proved of the graphical language of finite product categories

Theorem 6.1 of P. Selinger, *A survey of graphical languages for monoidal categories*
(arXiv:0908.3347): a well-formed equation between morphism terms in the language of
finite product categories follows from the axioms if and only if it holds in the
graphical language, up to isomorphism of diagrams and the diagrammatic manipulations of
its Table 8: the axioms of commutative comonoids and naturality.

A diagram is that of a symmetric monoidal category, see `DisCoLean.Statements.Symmetric`,
over the boxes and a dot that copies and one that erases for each object variable. The
definitions are restated by `rfl` and each theorem names one broken definition it rules
out. `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Product

open CategoryTheory MonoidalCategory
open _root_.DisCoLean.Graphical _root_.DisCoLean.Graphical.Diagram

universe u v

variable {S : Signature.{u, v}} {X Y Z : Obj S.Ob}

/-! ## Definitions -/

/-- The dots: one that copies the wire of a variable and one that erases it. -/
theorem dotted_def (a : S.Ob) :
    S.dotted.dom (.copy a) = .of a ∧ S.dotted.cod (.copy a) = .tensor (.of a) (.of a) ∧
    S.dotted.dom (.erase a) = .of a ∧ S.dotted.cod (.erase a) = .unit := ⟨rfl, rfl, rfl, rfl⟩

/-- A copy of a composite object has a dot on each wire, and then puts the first copies
before the second ones. -/
theorem copy_def (a : S.Ob) :
    (Product.Term.copy (S := S) (.of a)).diagram = ofBox S.dotted (.copy a) ∧
    (Product.Term.copy (S := S) (.tensor X Y)).diagram =
      ((Product.Term.copy X).diagram.tensor (Product.Term.copy Y).diagram).comp
        (Product.middle (S := S.dotted) X X Y Y).diagram := ⟨rfl, rfl⟩

/-- A move replaces one side of a picture by the other inside a diagram: the picture has
the wires of `Z` beside it, a diagram before it and a diagram after it. -/
theorem move_def {M : Pictures S} {A B : Obj S.Ob} {l r : Symmetric.Term S X Y} (h : M l r)
    (before : Symmetric.Term S A (.tensor Z X)) (after : Symmetric.Term S (.tensor Z Y) B) :
    Moves M
      (before.diagram.comp (((Symmetric.Term.id Z).diagram.tensor l.diagram).comp after.diagram))
      (before.diagram.comp (((Symmetric.Term.id Z).diagram.tensor r.diagram).comp after.diagram)) :=
  .move h before after

/-! ## Theorems -/

/-- **Coherence for finite product categories**, Theorem 6.1 of the survey. The pictures
`Product.Table` are the four axioms of commutative comonoids on the wire of a variable, and
a box that moves through a copy or an erase. -/
theorem coherence (f g : Product.Term S X Y) :
    Product.Follows f g ↔ Moves Product.Table f.diagram g.diagram := Product.follows_iff_moves f g

/-- An equation that follows from the axioms holds in every category with finite products,
where the copy is the pairing of two identities.
Rules out: an axiom of `Follows` that is not one of these categories. -/
theorem follows_eval {D : Type*} [Category* D] [CartesianMonoidalCategory D] [BraidedCategory D]
    (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : Product.Term S X Y}
    (h : Product.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- The signature with one object variable and two boxes from it to itself. -/
def two : Signature := ⟨Unit, Bool, fun _ => .of (), fun _ => .of ()⟩

/-- Two different boxes are not equal, since a function need not be the identity.
Rules out: moves that relate all diagrams. -/
theorem box_ne : ¬ Moves Product.Table (Product.Term.box (S := two) true).diagram
    (Product.Term.box (S := two) false).diagram := by
  intro h
  have e := follows_eval (S := two) (D := Type) (fun _ => Bool)
    (fun b => (TypeCat.ofHom (fun x => xor b x) : Bool ⟶ Bool)) ((coherence _ _).2 h)
  exact Bool.noConfusion (ConcreteCategory.congr_hom e true)

end DisCoLean.Statements.Product
