import DisCoLean.Graphical

/-!
# What is proved of graphical languages

Theorem 5.22 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), coherence for symmetric traced categories: a
well-formed equation between morphism terms in the language of symmetric traced
categories follows from the axioms if and only if it holds, up to isomorphism of
diagrams, in the graphical language.

A diagram is what is left of a drawing when only what is connected to what
matters: finitely many boxes, a bijection from where wires start to where they
end, and closed loops. No drawing in the plane is modelled, and isomorphism is a
bijection between boxes, not a movement of drawings. The definitions are restated
by `rfl` and each theorem names one broken definition it rules out. `Audit.lean`
covers this file.
-/

namespace DisCoLean.Statements.Graphical

open CategoryTheory MonoidalCategory
open _root_.DisCoLean.Graphical _root_.DisCoLean.Graphical.Diagram

universe u v

variable {S : Signature.{u, v}} {X Y A B : Obj S.Ob}

/-! ## Definitions -/

/-- Two diagrams are isomorphic when a bijection between their boxes keeps the
morphism variable of each box and where each wire goes, and their closed loops have
the same object variables. -/
theorem iso_def (d e : Diagram S X Y) : Iso d e ↔
    ∃ (σ : d.N ≃ e.N) (h : ∀ n, d.box n = e.box (σ n)),
      d.loops = e.loops ∧ ∀ p, e.wire (mapOut σ h p) = mapIn σ h (d.wire p) := Iff.rfl

/-- The diagram of a term: its boxes are those of its parts, and a trace joins
outputs to inputs. -/
theorem diagram_def (f : Term S X Y) (g : Term S Y A) (b : S.Box)
    (t : Term S (.tensor A X) (.tensor B X)) :
    (Term.comp f g).diagram = f.diagram.comp g.diagram ∧
    (Term.box b).diagram = Diagram.ofBox S b ∧
    (Term.trace X t).diagram = t.diagram.trace X := ⟨rfl, rfl, rfl⟩

/-! ## Theorems -/

/-- **Coherence for symmetric traced categories**, Theorem 5.22 of the survey. -/
theorem coherence (f g : Term S X Y) : Follows f g ↔ Iso f.diagram g.diagram :=
  follows_iff_iso f g

/-- Every diagram is that of a term, so that no diagram is left out.
Rules out: a definition of diagrams with wirings that no term draws. -/
theorem every_diagram (d : Diagram S X Y) : ∃ t : Term S X Y, Iso t.diagram d :=
  exists_term d

/-- An equation that follows from the axioms holds in every symmetric traced category.
Rules out: an axiom of `Follows` that is not one of symmetric traced categories. -/
theorem follows_eval {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [Traced D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : Term S X Y}
    (h : Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- Structural terms are equal in every symmetric monoidal category when they
permute wires in the same way: Mac Lane's theorem for symmetries. -/
theorem structural {α : Type u} {D : Type*} [Category* D] [MonoidalCategory D]
    [SymmetricCategory D] (F : α → D) {X Y : Obj α} (f g : Sym X Y) (h : f.perm = g.perm) :
    f.eval F = g.eval F := f.eval_eq F g h

/-- A closed loop is not the empty diagram.
Rules out: forgetting closed loops. -/
theorem loop_ne (a : S.Ob) : ¬ Follows (loopTerm a : Term S .unit .unit) (.id .unit) := by
  intro h
  obtain ⟨_, _, hl, _⟩ := h.iso
  have : (loopTerm a : Term S .unit .unit).diagram.loops = {a} := by
    change 0 + Wiring.loops (.of a) _ = _
    rw [zero_add]; exact Wiring.loop_inr rfl
  rw [this] at hl
  exact Multiset.singleton_ne_zero a hl

/-- Swapping two wires with the same variable is not the identity.
Rules out: comparing the ends of a diagram by their variables only. -/
theorem braid_ne (a : S.Ob) :
    ¬ Follows (.braid (.of a) (.of a) : Term S _ _) (.id (.tensor (.of a) (.of a))) := by
  intro h
  obtain ⟨σ, k, _, hw⟩ := h.iso
  have := hw (Sum.inl (Sum.inl ()))
  exact Sum.inl_ne_inr (Sum.inl_injective
    (this : (Sum.inl (Sum.inl ()) : (Obj.tensor (.of a) (.of a)).Wire ⊕ _) = Sum.inl (Sum.inr ())))

/-- The signature with one object variable and two boxes from it to itself. -/
def two : Signature := ⟨Unit, Bool, fun _ => .of (), fun _ => .of ()⟩

/-- Two different boxes in a row do not commute.
Rules out: an isomorphism that forgets the wires or the variables of the boxes. -/
theorem comp_ne : ¬ Follows (S := two) (.comp (.box true) (.box false))
    (.comp (.box false) (.box true)) := by
  intro h
  obtain ⟨σ, k, _, hw⟩ := h.iso
  have h1 := hw (Sum.inl ())
  rw [show (Term.comp (.box true) (.box false) : Term two _ _).diagram.wire (.inl ()) =
      .inr ⟨.inl (), ()⟩ from comp_inl _ _ _] at h1
  have h2 : (Term.comp (.box false) (.box true) : Term two _ _).diagram.wire (.inl ()) =
      .inr ⟨.inl (), ()⟩ := comp_inl _ _ _
  have h3 : σ (.inl ()) = .inl () :=
    (congrArg Sigma.fst (Sum.inr_injective (h2.symm.trans h1))).symm
  have h4 := k (.inl ())
  rw [h3] at h4
  exact Bool.noConfusion (h4 : true = false)

end DisCoLean.Statements.Graphical
