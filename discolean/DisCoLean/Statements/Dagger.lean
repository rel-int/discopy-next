import DisCoLean.Statements.Symmetric
import DisCoLean.Statements.Compact
import DisCoLean.Graphical.Dagger.Compact
import DisCoLean.Graphical.Dagger.Symmetric

/-!
# What is proved of the graphical languages of dagger categories

Coherence for dagger symmetric monoidal, dagger compact closed and dagger symmetric
traced categories. The survey, P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), states them in Sections 7.2, 7.4 and 7.5 with no number, as
following by the method of its Theorem 7.2: a well-formed equation follows from the axioms if and
only if it holds, up to isomorphism of diagrams, in the graphical language, where the
dagger of a diagram is its mirror image.

The diagrams are those of `DisCoLean.Statements.Graphical` and `.Compact`, over the boxes and their
daggers. The definitions are restated by `rfl` and each theorem names one broken
definition it rules out. `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Dagger

open CategoryTheory MonoidalCategory
open _root_.DisCoLean.Graphical _root_.DisCoLean.Graphical.Diagram

universe u v

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-! ## Definitions -/

/-- The boxes and their daggers: `b†` has the outputs of `b` as inputs. -/
theorem both_def (b : S.Box) : S.both.dom (.inl b) = S.dom b ∧ S.both.cod (.inl b) = S.cod b ∧
    S.both.dom (.inr b) = S.cod b ∧ S.both.cod (.inr b) = S.dom b := ⟨rfl, rfl, rfl, rfl⟩

/-- The mirror image has the same boxes, each one read as its dagger. -/
theorem mirror_box (d : Diagram S.both X Y) (n : d.N) : d.mirror.box n = (d.box n).swap := rfl

/-- A wire goes from `p` to `q` in the mirror image when it goes from `q` to `p` in the
diagram, where an input of `b†` is an output of `b`. -/
theorem mirror_wire (d : Diagram S.both X Y) (p q) :
    d.mirror.wire p = q ↔ d.wire (inMirror d.box q) = outMirror d.box p := d.mirror_wire p q

/-- The dagger of a term has the mirror image as its diagram. -/
theorem diagram_def (f : DaggerSymmetric.Term S X Y) (g : DaggerTraced.Term S X Y) :
    f.dagger.diagram = f.diagram.mirror ∧ g.dagger.diagram = g.diagram.mirror := ⟨rfl, rfl⟩

/-- The dagger of a compact closed term has the mirror image as its diagram: a wire that
goes forwards on the input of the diagram goes forwards on the output of its image. -/
theorem compact_diagram {S : Compact.Signature.{u, v}} {X Y : Compact.Obj S.Ob}
    (f : DaggerCompact.Term S X Y) : Iso f.dagger.diagram (Diagram.mirror f.diagram) := f.dagger_iso

/-! ## Theorems -/

/-- **Coherence for dagger symmetric monoidal categories**, Section 7.2 of the survey. -/
theorem coherence_symmetric (f g : DaggerSymmetric.Term S X Y) :
    DaggerSymmetric.Follows f g ↔ Iso f.diagram g.diagram :=
  DaggerSymmetric.follows_iff_iso f g

/-- **Coherence for dagger symmetric traced categories**, Section 7.5 of the survey. -/
theorem coherence_traced (f g : DaggerTraced.Term S X Y) :
    DaggerTraced.Follows f g ↔ Iso f.diagram g.diagram :=
  DaggerTraced.follows_iff_iso f g

/-- **Coherence for dagger compact closed categories**, Section 7.4 of the survey. -/
theorem coherence_compact {S : Compact.Signature.{u, v}} {X Y : Compact.Obj S.Ob}
    (f g : DaggerCompact.Term S X Y) :
    DaggerCompact.Follows f g ↔ Iso f.diagram g.diagram := DaggerCompact.follows_iff_iso f g

/-- An equation that follows from the axioms holds in every dagger symmetric monoidal
category. Rules out: an axiom of `Follows` that is not one of these categories. -/
theorem follows_eval_symmetric {D : Type*} [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] [DaggerSymmetricCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : DaggerSymmetric.Term S X Y}
    (h : DaggerSymmetric.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- An equation that follows from the axioms holds in every dagger symmetric traced
category. Rules out: an axiom of `Follows` that is not one of these categories. -/
theorem follows_eval_traced {D : Type*} [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] [Traced D] [DaggerTracedCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : DaggerTraced.Term S X Y}
    (h : DaggerTraced.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- An equation that follows from the axioms holds in every dagger compact closed
category. Rules out: an axiom of `Follows` that is not one of these categories. -/
theorem follows_eval_compact {S : Compact.Signature.{u, v}} {X Y : Compact.Obj S.Ob} {D : Type*}
    [Category* D] [MonoidalCategory D] [SymmetricCategory D] [LeftRigidCategory D]
    [Compact.DaggerCompactCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : DaggerCompact.Term S X Y}
    (h : DaggerCompact.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- A box from an object to itself is not its own dagger.
Rules out: a mirror image that forgets which boxes are daggers. -/
theorem box_ne : ¬ DaggerSymmetric.Follows (S := Graphical.two) (.box true) (.dagger (.box true)) := by
  intro h
  obtain ⟨_, k, _, _⟩ := h.iso
  exact Sum.inl_ne_inr (k ())

/-- Nor is it in a compact closed category.
Rules out: a compact closed diagram that forgets which boxes are daggers. -/
theorem box_ne_compact : ¬ DaggerCompact.Follows (S := ⟨Unit, Unit, fun _ => .of (), fun _ => .of ()⟩)
    (.box ()) (.dagger (.box ())) := by
  intro h
  obtain ⟨_, k, _, _⟩ := h.iso
  exact Sum.inl_ne_inr (k ())

/-- The dagger of two boxes in a row has them in the other order.
Rules out: a mirror image that keeps the direction of the wires. -/
theorem dagger_comp_ne : ¬ DaggerSymmetric.Follows (S := Graphical.two)
    (.dagger (.comp (.box true) (.box false)))
    (.comp (.dagger (.box true)) (.dagger (.box false))) := by
  intro h
  obtain ⟨σ, k, _, hw⟩ := ((DaggerSymmetric.Follows.dagger_comp _ _).symm.trans h).iso
  have h0 : (DaggerSymmetric.Term.comp (.dagger (.box false)) (.dagger (.box true)) :
      DaggerSymmetric.Term Graphical.two _ _).diagram.wire (.inl ()) =
      .inr ⟨.inl (), ()⟩ := comp_inl _ _ _
  have h1 := (hw (.inl ())).trans (congrArg _ h0)
  have h2 : (DaggerSymmetric.Term.comp (.dagger (.box true)) (.dagger (.box false)) :
      DaggerSymmetric.Term Graphical.two _ _).diagram.wire (.inl ()) =
      .inr ⟨.inl (), ()⟩ := comp_inl _ _ _
  have h3 : σ (.inl ()) = .inl () :=
    (congrArg Sigma.fst (Sum.inr_injective (h2.symm.trans h1))).symm
  have h4 := (k (.inl ())).trans (congrArg _ h3)
  exact Bool.noConfusion (Sum.inr_injective (h4 : (.inr false : Bool ⊕ Bool) = .inr true))

end DisCoLean.Statements.Dagger
