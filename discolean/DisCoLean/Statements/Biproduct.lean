import DisCoLean.Graphical.Biproduct.Coherence
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# What is proved of the graphical language of biproduct categories

Theorem 6.3 of P. Selinger, *A survey of graphical languages for monoidal categories*
(arXiv:0908.3347): a well-formed equation between morphism terms in the language of
biproduct categories follows from the axioms if and only if it holds in the graphical
language, up to isomorphism of diagrams, the diagrammatic manipulations of its Table 8,
and their duals.

A diagram is that of a symmetric monoidal category, see `DisCoLean.Statements.Symmetric`,
over the boxes and four dots for each object variable: copy, erase, merge and start. A
move is that of `DisCoLean.Statements.Product`. The definitions are restated by `rfl` and
each theorem names one broken definition it rules out. `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Biproduct

open CategoryTheory MonoidalCategory
open _root_.DisCoLean.Graphical _root_.DisCoLean.Graphical.Diagram

universe u v

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-! ## Definitions -/

/-- The dots that finite products do not have: one that merges two wires of a variable and
one that starts such a wire. -/
theorem merging_def (a : S.Ob) :
    S.merging.dom (.merge a) = .tensor (.of a) (.of a) ∧ S.merging.cod (.merge a) = .of a ∧
    S.merging.dom (.initial a) = .unit ∧ S.merging.cod (.initial a) = .of a := ⟨rfl, rfl, rfl, rfl⟩

/-- The merge of a variable is a dot, the merge of the unit is no dot at all. -/
theorem merge_def (a : S.Ob) :
    (Biproduct.Term.merge (S := S) (.of a)).diagram = ofBox S.bidotted (.box (.merge a)) ∧
    (Biproduct.Term.merge (S := S) .unit).diagram =
      (Symmetric.Term.leftUnitor (S := S.bidotted) .unit).diagram := ⟨rfl, rfl⟩

/-- The pictures are those of finite products and their duals, e.g. a copy after a merge,
which the survey lists among the biproduct laws, and a merge before a box. -/
theorem table_def (a : S.Ob) (b : S.Box) :
    Biproduct.Table (S := S)
      (.comp (.box (S := S.bidotted) (.box (.merge a))) (.box (S := S.bidotted) (.copy a)))
      (.comp (Product.copyAll (S := S.merging) (.tensor (.of a) (.of a)))
        (.tensor (.box (S := S.bidotted) (.box (.merge a))) (.box (S := S.bidotted) (.box (.merge a))))) ∧
    Biproduct.Table (S := S)
      (.comp (Biproduct.mergeAll (S := S) (S.dom b)) (.box (S := S.bidotted) (.box (.box b))))
      (.comp (.tensor (.box (S := S.bidotted) (.box (.box b))) (.box (S := S.bidotted) (.box (.box b))))
        (Biproduct.mergeAll (S := S) (S.cod b))) :=
  ⟨.copy (.copy (S := S.merging) (.merge a)), .merge (S := S) (.copy (S := S.op.merging) (.box b))⟩

/-! ## Theorems -/

/-- **Coherence for biproduct categories**, Theorem 6.3 of the survey. -/
theorem coherence (f g : Biproduct.Term S X Y) :
    Biproduct.Follows f g ↔ Moves Biproduct.Table f.diagram g.diagram := Biproduct.follows_iff_moves f g

/-- An equation that follows from the axioms holds in every category with finite products
where parallel morphisms add up: the merge is the sum of the two projections.
Rules out: an axiom of `Follows` that is not one of these categories. -/
theorem follows_eval {D : Type*} [Category* D] [CartesianMonoidalCategory D] [BraidedCategory D]
    [Biproduct.Semiadditive D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)
    {f g : Biproduct.Term S X Y} (h : Biproduct.Follows f g) : f.eval F G = g.eval F G := h.eval F G

/-- The signature with one object variable and two boxes from it to itself. -/
def two : Signature := ⟨Unit, Bool, fun _ => .of (), fun _ => .of ()⟩

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

/-- Two different boxes are not equal, since the identity of the integers is not zero.
Rules out: moves that relate all diagrams. -/
theorem box_ne : ¬ Moves Biproduct.Table (Biproduct.Term.box (S := two) true).diagram
    (Biproduct.Term.box (S := two) false).diagram := by
  intro h
  let G : Bool → (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) := fun b => if b = true then 𝟙 _ else 0
  have e : G true = G false :=
    follows_eval (S := two) (D := AddCommGrpCat) (fun _ => .of ℤ) G ((coherence _ _).2 h)
  exact one_ne_zero (ConcreteCategory.congr_hom e (1 : ℤ))

/-- A copy then a merge is not the identity, since `1 + 1` is not `1`.
Rules out: pictures of a special Frobenius algebra, where a merge undoes a copy. -/
theorem copy_merge_ne : ¬ Moves Biproduct.Table
    (Biproduct.Term.comp (.copy (S := two) (.of ())) (.merge (S := two) (.of ()))).diagram
    (Biproduct.Term.id (S := two) (.of ())).diagram := by
  intro h
  have e := follows_eval (S := two) (D := AddCommGrpCat)
    (fun _ => .of ℤ) (fun _ => 𝟙 _) ((coherence _ _).2 h)
  have k : 𝟙 (AddCommGrpCat.of ℤ) + 𝟙 (AddCommGrpCat.of ℤ) = 𝟙 (AddCommGrpCat.of ℤ) := by
    refine Eq.trans ?_ e
    exact ((Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·)
      (CartesianMonoidalCategory.lift_fst _ _) (CartesianMonoidalCategory.lift_snd _ _))).symm
  exact absurd (ConcreteCategory.congr_hom k (1 : ℤ)) (show ¬ (1 + 1 : ℤ) = 1 by decide)

end DisCoLean.Statements.Biproduct
