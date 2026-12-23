import DisCoLean.Graphical

/-!
# What is proved of the graphical language of compact closed categories

Theorem 4.33 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), coherence for compact closed categories: a
well-formed equation between morphism terms in the language of compact closed
categories follows from the axioms if and only if it holds, up to isomorphism of
diagrams, in the graphical language. Boxes have any object terms with duals as
inputs and outputs. The survey attributes the case of a simple signature, i.e.
boxes from one variable to another, to G. M. Kelly and M. L. Laplaza (1980), and
says that the general case does not appear in the literature. A. Kissinger, *Pictures
of processes* (arXiv:1203.0202, 2012), Corollary 5.5.12, deals with boxes of any
number of inputs and outputs, with no dual among them.

A diagram is finitely many boxes, a bijection from where wires start to where they
end, and closed loops. A wire that goes forwards starts on the left and one that
goes backwards starts on the right. As for symmetric traced categories, no drawing in
the plane is modelled. The definitions are restated by `rfl` and each theorem names
one broken definition it rules out. `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Compact

open CategoryTheory MonoidalCategory
open _root_.DisCoLean.Graphical _root_.DisCoLean.Graphical.Compact

universe u v

variable {S : Compact.Signature.{u, v}} {X Y Z : Compact.Obj S.Ob}

/-! ## Definitions -/

/-- The wires of an object term that go forwards, then those that go backwards: the
dual swaps the two. -/
theorem flat_def (a : S.Ob) : (Compact.Obj.of a).flat = (.of a, .unit) ∧
    (Compact.Obj.unit : Compact.Obj S.Ob).flat = (.unit, .unit) ∧
    (X.tensor Y).flat = (.tensor X.flat.1 Y.flat.1, .tensor X.flat.2 Y.flat.2) ∧
    X.dual.flat = (X.flat.2, X.flat.1) := ⟨rfl, rfl, rfl, rfl⟩

/-- A wire starts at a forward wire of the input, at a backward wire of the output or
at a box, and ends at a forward wire of the output, at a backward wire of the input
or at a box. A box reads its own input and output in the same way. -/
def wiring (d : Compact.Diagram S X Y) :
    (X.flat.1.Wire ⊕ Y.flat.2.Wire) ⊕
        (Σ n, (S.cod (d.box n)).flat.1.Wire ⊕ (S.dom (d.box n)).flat.2.Wire) ≃
      (Y.flat.1.Wire ⊕ X.flat.2.Wire) ⊕
        (Σ n, (S.dom (d.box n)).flat.1.Wire ⊕ (S.cod (d.box n)).flat.2.Wire) := d.wire

/-- The composition joins the wires of `Y` that go forwards by a composition and those
that go backwards by a trace. -/
theorem comp_def (f : Compact.Term S X Y) (g : Compact.Term S Y Z) : (Compact.Term.comp f g).flat =
    Graphical.Term.trace Y.flat.2 (.comp (Graphical.Term.swapLast (S := S.flat) X.flat.1 Z.flat.2 Y.flat.2)
      (.comp (.tensor f.flat (.id Z.flat.2)) (.comp 
        (Graphical.Term.swapLast (S := S.flat) Y.flat.1 X.flat.2 Z.flat.2)
      (.comp (.tensor g.flat (.id X.flat.2))
        (Graphical.Term.swapLast (S := S.flat) Z.flat.1 Y.flat.2 X.flat.2))))) := rfl

/-! ## Theorems -/

/-- **Coherence for compact closed categories**, Theorem 4.33 of the survey. -/
theorem coherence (f g : Compact.Term S X Y) :
    Compact.Follows f g ↔ Graphical.Diagram.Iso f.diagram g.diagram :=
  Compact.follows_iff_iso f g

/-- An equation that follows from the axioms holds in every compact closed category.
Rules out: an axiom of `Follows` that is not one of compact closed categories. -/
theorem follows_eval {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [LeftRigidCategory D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)
    {f g : Compact.Term S X Y} (h : Compact.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- The closed loop on an object variable: a wire is made, crossed and ended. -/
def loop (a : S.Ob) : Compact.Term S .unit .unit :=
  .comp (.unit (.of a)) (.comp (.braid _ _) (.counit (.of a)))

set_option maxRecDepth 8000 in
/-- A closed loop is not the empty diagram, i.e. the dimension of an object is not 1.
Rules out: forgetting closed loops. -/
theorem loop_ne (a : S.Ob) : ¬ Compact.Follows (loop a) (.id .unit) := by
  intro h
  obtain ⟨_, _, hl, _⟩ := h.iso
  have h1 : (loop a).diagram.loops.card = 1 := by with_unfolding_all rfl
  have h0 : (Compact.Term.id (S := S) .unit).diagram.loops.card = 0 :=
    congrArg Multiset.card (add_zero (0 : Multiset S.Ob))
  exact absurd (h1.symm.trans ((congrArg Multiset.card hl).trans h0)) Nat.one_ne_zero

set_option maxRecDepth 8000 in
/-- Two wires that go across are not two wires that turn back, though both diagrams join
the same variables. Rules out: forgetting which ends a wire joins. -/
theorem turn_ne (a : S.Ob) : ¬ Compact.Follows
    (.comp (.counit (.of a)) (.comp (.unit (.of a)) (.braid _ _)))
    (.id (.tensor (.of a) (.dual (.of a)))) := by
  intro h
  obtain ⟨_, _, _, hw⟩ := h.iso
  let start : (Graphical.Obj.tensor (.tensor (.of a) .unit) (.tensor .unit (.of a))).Wire :=
    .inl (.inl ())
  let t : Compact.Term S _ _ := .comp (.counit (.of a)) (.comp (.unit (.of a)) (.braid _ _))
  let across {N : Type} {b : N → S.flat.Box} : (Graphical.Obj.tensor (.tensor (.of a) .unit)
      (.tensor .unit (.of a))).Wire ⊕ In S.flat b → Bool
    | .inl (.inl _) => true
    | _ => false
  have key : ∀ q, across (Graphical.Diagram.mapIn _ ‹_› q) = across q := by
    rintro ((_ | _) | ⟨_, _⟩) <;> rfl
  have h1 : across (t.diagram.wire (.inl start)) = false := by with_unfolding_all rfl
  have h2 : across ((Compact.Term.id (S := S) (.tensor (.of a) (.dual (.of a)))).diagram.wire
      (.inl start)) = true := congrArg across (Graphical.Diagram.tensor_inl
        (Graphical.Term.id (S := S.flat) (.tensor (.of a) .unit)).diagram
        (Graphical.Term.id (S := S.flat) (.tensor .unit (.of a))).diagram (.inl ()))
  have h3 := (congrArg across (hw (.inl start))).trans (key _)
  exact Bool.noConfusion (h2.symm.trans (h3.trans h1))

/-- The signature with one object variable and two boxes from it to its dual. -/
def two : Compact.Signature := ⟨Unit, Bool, fun _ => .of (), fun _ => .dual (.of ())⟩

/-- Two different boxes are not equal, though their wires are the same.
Rules out: an isomorphism that forgets the variables of the boxes. -/
theorem box_ne : ¬ Compact.Follows (S := two) (.box true) (.box false) := by
  intro h
  obtain ⟨σ, k, _, _⟩ := h.iso
  exact Bool.noConfusion ((k ()) : true = false)

end DisCoLean.Statements.Compact
