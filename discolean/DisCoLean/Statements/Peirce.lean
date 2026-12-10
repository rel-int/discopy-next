import DisCoLean.Peirce

/-!
# What is proved of Peirce's beta graphs

The diagrams of NPR, the calculus of neo-Peircean relations of Bonchi, Di
Giorgio, Haydon and Sobociński (arXiv:2401.07055), read as relations in
every model, the empty one included, and the derivations of the laws of
`discopy.peirce.beta.NPR` hold in each: `soundness`. The readings are
restated by `rfl`, and `Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Peirce

open _root_.DisCoLean.Peirce.Beta _root_.DisCoLean.Peirce.Beta.Diagram

variable {S : Signature} (M : Model S)

/-! ## Definitions -/

/-- The white structure reads as the relations of its names, the black as
their complements. -/
theorem eval_def (c : Colour) (R : S.Box) (xs ys : List M.X) :
    M.eval (wire c) xs ys = c.paint (∃ x, xs = [x] ∧ ys = [x])
    ∧ M.eval (copy c) xs ys = c.paint (∃ x, xs = [x] ∧ ys = [x, x])
    ∧ M.eval (discard c) xs ys = c.paint (∃ x, xs = [x] ∧ ys = [])
    ∧ M.eval (box c R) xs ys = c.paint (M.R R xs ys) := ⟨rfl, rfl, rfl, rfl⟩

/-- The white composition is the relational one, the black one its De
Morgan dual, the relative sum. -/
theorem eval_comp_def {n m k} (d : Diagram S n m) (e : Diagram S m k)
    (xs zs : List M.X) :
    M.eval (d ⨾ e) xs zs = (∃ ys, ys.length = m ∧ M.eval d xs ys ∧ M.eval e ys zs)
    ∧ M.eval (comp .black d e) xs zs
      = ∀ ys, ys.length = m → M.eval d xs ys ∨ M.eval e ys zs := ⟨rfl, rfl⟩

/-- Semantic inclusion: in every model, the empty one included. -/
theorem entails_def {n m} (d e : Diagram S n m) :
    (d ≦ e) = ∀ (M : Model S) (xs ys : List M.X), xs.length = n → ys.length = m →
      M.eval d xs ys → M.eval e xs ys := rfl

/-! ## Theorems -/

/-- A cut reads as the complement. -/
theorem eval_neg {n m} (d : Diagram S n m) (xs ys : List M.X) :
    M.eval d.neg xs ys ↔ ¬ M.eval d xs ys := Model.eval_neg d xs ys

/-- What NPR derives holds in every model. -/
theorem soundness {n m} {d e : Diagram S n m} (h : d ≲ e) : d ≦ e :=
  _root_.DisCoLean.Peirce.Beta.soundness h

end DisCoLean.Statements.Peirce
