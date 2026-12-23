import DisCoLean.Double

/-!
# What is proved of staircase categories

`discopy.abc.StaircaseCategory` states nine laws on cells whose boundaries are
two staircases, paths of arrows and proarrows with the same ends. Its free
instances are the partial double diagrams of `discopy.double.monoidal`. This
file restates, in core Lean and with no Mathlib:

- the laws present the strict 2-categories on the staircases, and two of them
  are not independent: `fit_identity` follows from the others, `fit_whisker`
  does not;
- diagrams up to interchange are the free staircase category on a signature,
  `F_sig ⊣ U_sig`, and every cell is printed and read back as the Python does;
- the squares of a staircase category are a strict double category `U_dbl`,
  and it has a left adjoint `F_dbl`, `F_dbl ⊣ U_dbl`.

Each adjunction is stated as two inverse maps between the hom-sets,
`transpose` and `lift`. Their naturality is not stated. Nothing here says
that the unit `D → U_dbl (F_dbl D)` is an isomorphism, and it is not one in
general. No theorem is about the Python, which the property matrix tests.
-/

namespace DisCoLean.Statements.Double

open _root_.DisCoLean.Double

universe u v w

/-- The laws of a staircase category are equivalent to a strict 2-category on
the same staircases, with the same cells. -/
theorem staircase_iff_twoCategory {O : Type u} {P : Cat.{u, v} O} (G : Cells.{u, v, w} P) :
    (∀ s : Staircase G, s.toTwo.ofTwo = s) ∧ (∀ t : TwoCategory G, t.ofTwo.toTwo = t) :=
  ⟨Staircase.ofTwo_toTwo, TwoCategory.toTwo_ofTwo⟩

/-- The law `fit_identity` follows from `fit_whisker` and `fit_unitality`. -/
theorem fit_identity {O : Type u} {P : Cat.{u, v} O} {G : Cells.{u, v, w} P} (s : Staircase G)
    {A B C : O} (x : P.Hom A B) (y : P.Hom B C) h1 h2 :
    s.right (s.id x) (s.id y) x (P.id B) y h1 h2 = s.id (x ≫ y) :=
  s.fit_identity x y h1 h2

/-- Without `fit_whisker`, the other laws have a model with one object and
one wire, whose fits do not whisker. -/
theorem fit_whisker_needed :
    Counterexample.right (0, 1, 0) (Counterexample.id 1) 1 0 1
      ≠ Counterexample.inside (Counterexample.id (0 + 1)) (0, 1, 0) 0 0 1 :=
  Counterexample.not_fit_whisker

/-- `F_sig ⊣ U_sig`: the morphisms from the diagrams of a signature up to
interchange to a staircase category are the morphisms of signatures to its
underlying signature. -/
theorem free_sig_adjunction (S : Signature.{u}) (C : StaircaseCat.{u}) :
    (∀ φ : Signature.Hom S C.sig, Free.transpose (Free.lift φ) = φ)
      ∧ (∀ ψ : StaircaseCat.Hom (Free.free S) C, Free.lift (Free.transpose ψ) = ψ) :=
  ⟨Free.transpose_lift, Free.lift_transpose⟩

/-- Every cell of the free staircase category is built from boxes and
identities by `then` with an offset, i.e. by the four fits. -/
theorem decompose (S : Signature.{u}) {A B : S.Ob} (c : (Free.cells S).Cell A B) :
    ∃ t : Free.Term S A B, t.eval = c :=
  Free.decompose c

/-- Printing a diagram and reading it back gives its layers, on the nose. -/
theorem raw_print (S : Signature.{u}) {A B : S.Ob} (d : Free.Diagram S A B) :
    d.print.raw = (d.src, d.layers) :=
  Free.raw_print d

/-- The squares of a staircase category satisfy the interchange law of a
double category: a 2×2 grid read by rows or by columns. The other laws are
the fields of `StaircaseCat.dbl : DoubleCat`. -/
theorem interchanging (C : StaircaseCat.{u}) {A B C' D E F G K I : C.Ob}
    (f : C.Square A B D E) (g : C.Square B C' E F) (h : C.Square D E G K)
    (k : C.Square E F K I) h1 h2 h3 h4 h5 h6 :
    (f.tensor g h1).comp (h.tensor k h2) h3 = (f.comp h h4).tensor (g.comp k h5) h6 :=
  StaircaseCat.Square.interchanging f g h k h1 h2 h3 h4 h5 h6

/-- `F_dbl ⊣ U_dbl`: the morphisms from the free staircase category on a
double category to a staircase category are the double functors to its
squares. -/
theorem free_dbl_adjunction (D : DoubleCat.{u}) (C : StaircaseCat.{u}) :
    (∀ φ : DoubleCat.Hom D C.dbl, FreeDbl.transpose (FreeDbl.lift φ) = φ)
      ∧ (∀ ψ : StaircaseCat.Hom (FreeDbl.free D) C, FreeDbl.lift (FreeDbl.transpose ψ) = ψ) :=
  ⟨FreeDbl.transpose_lift, FreeDbl.lift_transpose⟩

end DisCoLean.Statements.Double
