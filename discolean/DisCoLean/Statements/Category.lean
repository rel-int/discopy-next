import DisCoLean.Graphical.Category

/-!
# What is proved of the graphical languages of categories and dagger categories

Theorems 2.1 and 7.2 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347): a well-formed equation between morphism terms in the
language of categories, or of dagger categories, follows from the axioms if and only if
it holds in the graphical language up to isomorphism of diagrams.

A diagram is a row of boxes, i.e. a path of the quiver of morphism variables. There is one
way to match the boxes of two rows, so an isomorphism of diagrams is an equality of paths.
The definitions are restated by `rfl` and each theorem names one broken definition it
rules out. `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Category

open CategoryTheory Quiver
open _root_.DisCoLean.Graphical

universe u v

variable {V : Type u} [Quiver.{v} V] {X Y Z : V}

/-! ## Definitions -/

/-- The diagram of a term puts the boxes of its parts one after the other. -/
theorem diagram_def (f : Categorical.Term V X Y) (g : Categorical.Term V Y Z) (b : X ⟶ Y) :
    (Categorical.Term.id X).diagram = Path.nil ∧
    (Categorical.Term.comp f g).diagram = f.diagram.comp g.diagram ∧
    (Categorical.Term.box b).diagram = b.toPath := ⟨rfl, rfl, rfl⟩

/-- The dagger of a term has its boxes in the other order, each one as its dagger. -/
theorem dagger_def (f : DaggerCategorical.Term V X Y) (b : X ⟶ Y) :
    f.dagger.diagram = f.diagram.reverse ∧
    (DaggerCategorical.Term.box b).dagger.diagram =
      Hom.toPath (Sum.inr b : @Quiver.Hom (Symmetrify V) _ Y X) := ⟨rfl, rfl⟩

/-! ## Theorems -/

/-- **Coherence for categories**, Theorem 2.1 of the survey. -/
theorem coherence (f g : Categorical.Term V X Y) :
    Categorical.Follows f g ↔ f.diagram = g.diagram := Categorical.follows_iff f g

/-- **Coherence for dagger categories**, Theorem 7.2 of the survey. -/
theorem coherence_dagger (f g : DaggerCategorical.Term V X Y) :
    DaggerCategorical.Follows f g ↔ f.diagram = g.diagram := DaggerCategorical.follows_iff f g

/-- An equation that follows from the axioms holds in every category.
Rules out: an axiom of `Follows` that is not one of categories. -/
theorem follows_eval {D : Type*} [Category* D] (F : V ⥤q D) {f g : Categorical.Term V X Y}
    (h : Categorical.Follows f g) : f.eval F = g.eval F := h.eval F

/-- An equation that follows from the axioms holds in every dagger category.
Rules out: an axiom of `Follows` that is not one of dagger categories. -/
theorem follows_eval_dagger {D : Type*} [Category* D] [DaggerCategory D] (F : V ⥤q D)
    {f g : DaggerCategorical.Term V X Y} (h : DaggerCategorical.Follows f g) :
    f.eval F = g.eval F := h.eval F

/-- A box from an object to itself is not its own dagger.
Rules out: a mirror image that forgets which boxes are daggers. -/
theorem box_ne (b : X ⟶ X) : ¬ DaggerCategorical.Follows (.box b) (.dagger (.box b)) := by
  intro h
  exact Sum.inl_ne_inr (eq_of_heq (Path.cons.inj h.diagram_eq).2.2)

end DisCoLean.Statements.Category
