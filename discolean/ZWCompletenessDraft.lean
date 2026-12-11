import DisCoLean.ZW

/-!
# Draft: the completeness of the ZW calculus, on what is yet to be proved

Theorem 5.27 of arXiv:1709.08086, that two diagrams of `ZW_R` with the same
matrix are equal in the calculus. `DisCoLean/ZW/Completeness.lean` proves it
from the closure of the states in normal form under each generator applied at
any position, `Hom.ClosedUnder`. The closures that are not theorems yet are
`axiom`s here, under a heading `PENDING`, so this file is outside the library,
nothing imports it and `Audit.lean` does not read it: it proves nothing until
they are theorems. It goes away when its last axiom is a theorem of the
library.

Check it with `lake env lean ZWCompletenessDraft.lean`, which ends by printing
the axioms that `complete` depends on.
-/

namespace DisCoLean.ZW

universe u

variable {R : Type u} [CommRing R] {n m k n' m' N M : ℕ}

/-! ## PENDING: the states in normal form are closed under each generator

Section 5.2 of the thesis, from Lemma 5.22 to Theorem 5.27. Each statement is
sound: a generator applied to a state is a state, and every state is the matrix
of a normal form by `eval_nf`. -/

/-- A copy then `w` is `w` then a copy of each leg, the first copies multiplied:
`nat^m_c` with two legs bent, an equation between two fixed diagrams. -/
axiom copyW : Hom.CopyW R
/-- A cup beside the wires of a state in normal form. -/
axiom closedUnder_cup : Hom.ClosedUnder (R := R) .cup
/-- A cap on two wires of a state in normal form: the trace, Lemma 5.24. -/
axiom closedUnder_cap : Hom.ClosedUnder (R := R) .cap
/-- A crossing of two wires of a state in normal form. -/
axiom closedUnder_cross : Hom.ClosedUnder (R := R) .cross
/-- The black node `w₂` beside the wires of a state in normal form. -/
axiom closedUnder_w2 : Hom.ClosedUnder (R := R) .w2
/-- The black node `w₃` beside the wires of a state in normal form. -/
axiom closedUnder_w3 : Hom.ClosedUnder (R := R) .w3
/-- The white node `z₃` beside the wires of a state in normal form. -/
axiom closedUnder_z3 : Hom.ClosedUnder (R := R) .z3
/-- A label on a wire of a state in normal form. -/
axiom closedUnder_label (r : R) : Hom.ClosedUnder (.label r)

/-! ## Mine -/

/-- The states in normal form are closed under every generator. -/
theorem closure : Hom.Closure R := fun g => by
  cases g with
  | swap => exact Hom.closedUnder_swap copyW
  | cup => exact closedUnder_cup
  | cap => exact closedUnder_cap
  | cross => exact closedUnder_cross
  | w2 => exact closedUnder_w2
  | w3 => exact closedUnder_w3
  | z3 => exact closedUnder_z3
  | label r => exact closedUnder_label r

open Diagram

/-- The ZW calculus is complete, Theorem 5.27: two diagrams with the same
matrix over `R` are equal in the calculus. -/
theorem complete {a b : Diagram R n m} (h : a.eval = b.eval) : a ≈ b :=
  complete_of_closure closure h

/-- Two diagrams are equal in the calculus exactly when they have the same
matrix. -/
theorem eqv_iff {a b : Diagram R n m} : a ≈ b ↔ a.eval = b.eval := ⟨Eqv.sound, complete⟩

/-- Every diagram rewrites to the normal form of its matrix. -/
theorem eqv_nf (a : Diagram R n m) : a ≈ nf a.eval := complete (eval_nf _).symm

/-- The identity is its normal form. -/
theorem nf_id (n : ℕ) : nf (1 : Matrix (Bits n) (Bits n) R) ≈ id n :=
  complete (by rw [eval_nf]; rfl)

/-- Each generator is its normal form. -/
theorem nf_gen (g : Gen R n m) : nf g.eval ≈ gen g := complete (by rw [eval_nf]; rfl)

/-- The composition of two normal forms rewrites to the normal form of the
product. -/
theorem nf_comp (A : Matrix (Bits m) (Bits n) R) (B : Matrix (Bits k) (Bits m) R) :
    nf A ⨾ nf B ≈ nf (B * A) :=
  complete (by rw [eval_nf, Diagram.eval, eval_nf, eval_nf])

end DisCoLean.ZW

#print axioms DisCoLean.ZW.complete
