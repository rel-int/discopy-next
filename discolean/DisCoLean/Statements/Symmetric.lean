import DisCoLean.Statements.Graphical

/-!
# What is proved of the graphical language of symmetric monoidal categories

Theorem 3.12 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), coherence for symmetric monoidal categories, which it
cites from A. Joyal and R. Street, *The geometry of tensor calculus I* (1991),
Theorem 2.3: a well-formed equation between morphism terms in the language of
symmetric monoidal categories follows from the axioms if and only if it holds, up to
isomorphism of diagrams, in the graphical language.

A diagram is that of a symmetric traced category, see
`DisCoLean.Statements.Graphical`: finitely many boxes and a bijection from where wires
start to where they end. No drawing in the plane is modelled. The definitions are
restated by `rfl` and each theorem names one broken definition it rules out.
`Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Symmetric

open CategoryTheory MonoidalCategory
open _root_.DisCoLean.Graphical _root_.DisCoLean.Graphical.Diagram

universe u v

variable {S : Signature.{u, v}} {X Y Z X' Y' : Obj S.Ob}

/-! ## Definitions -/

/-- The diagram of a term: its boxes are those of its parts, one after the other or
side by side, and a structural term has no box. -/
theorem diagram_def (f : Symmetric.Term S X Y) (g : Symmetric.Term S Y Z)
    (f' : Symmetric.Term S X' Y') (b : S.Box) :
    (Symmetric.Term.comp f g).diagram = f.diagram.comp g.diagram ∧
    (Symmetric.Term.tensor f f').diagram = f.diagram.tensor f'.diagram ∧
    (Symmetric.Term.box b).diagram = Diagram.ofBox S b ∧
    (Symmetric.Term.braid X Y : Symmetric.Term S _ _).diagram =
      .ofPerm (Equiv.sumComm X.Wire Y.Wire) (Sym.braid X Y).label_perm ∧
    (Symmetric.Term.assoc X Y Z : Symmetric.Term S _ _).diagram =
      .ofPerm (Equiv.sumAssoc X.Wire Y.Wire Z.Wire) (Sym.assoc X Y Z).label_perm :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Theorems -/

/-- **Coherence for symmetric monoidal categories**, Theorem 3.12 of the survey. -/
theorem coherence (f g : Symmetric.Term S X Y) :
    Symmetric.Follows f g ↔ Iso f.diagram g.diagram :=
  Symmetric.follows_iff_iso f g

/-- An equation that follows from the axioms holds in every symmetric monoidal category.
Rules out: an axiom of `Follows` that is not one of symmetric monoidal categories. -/
theorem follows_eval {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : Symmetric.Term S X Y}
    (h : Symmetric.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- The axioms of the trace give no new equation between terms with no trace: the free
symmetric monoidal category embeds in the free symmetric traced one. It follows from
the two coherence theorems. -/
theorem follows_iff_traced (f g : Symmetric.Term S X Y) :
    Symmetric.Follows f g ↔ Graphical.Follows f.traced g.traced :=
  (coherence f g).trans (Graphical.coherence f.traced g.traced).symm

/-- Swapping two wires with the same variable is not the identity.
Rules out: comparing the ends of a diagram by their variables only. -/
theorem braid_ne (a : S.Ob) : ¬ Symmetric.Follows
    (.braid (.of a) (.of a) : Symmetric.Term S _ _) (.id (.tensor (.of a) (.of a))) :=
  fun h => Graphical.braid_ne a h.traced

/-- Two different boxes in a row do not commute.
Rules out: an isomorphism that forgets the wires or the variables of the boxes. -/
theorem comp_ne : ¬ Symmetric.Follows (S := Graphical.two) (.comp (.box true) (.box false))
    (.comp (.box false) (.box true)) := fun h => Graphical.comp_ne h.traced

end DisCoLean.Statements.Symmetric
