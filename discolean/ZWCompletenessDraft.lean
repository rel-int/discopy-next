import DisCoLean.ZW

/-!
# Draft: the completeness of the ZW calculus, on what is yet to be proved

Theorem 5.27 of arXiv:1709.08086, that two diagrams of `ZW_R` with the same
matrix are equal in the calculus, proved from the statements about the normal
form of `DisCoLean/ZW/NormalForm.lean` that are not theorems yet. Each is an `axiom`
here, under a heading `PENDING`, so this file is outside the library, nothing
imports it and `Audit.lean` does not read it: it proves nothing until they are
theorems. It goes away when its proofs move to the library on those theorems.

Check it with `lake env lean ZWCompletenessDraft.lean`, which ends by printing
the axioms that `complete` depends on.
-/

namespace DisCoLean.ZW

universe u

variable {R : Type u} [CommRing R] {n m k n' m' N M : ℕ}

namespace Diagram

/-! ## PENDING: every diagram rewrites to its normal form

Section 5.2 of the thesis, from Lemma 5.22 to Theorem 5.27. The two sides of
each statement have the same matrix, by `eval_nf`, the universality that
`DisCoLean/ZW/Universality.lean` proves: none is refuted by soundness. -/

/-- The identity is its normal form: the snake equation on `n` wires. -/
axiom nf_id (n : ℕ) : nf (1 : Matrix (Bits n) (Bits n) R) ≈ id n

/-- Each generator is its normal form, the proof of Theorem 5.27. -/
axiom nf_gen (g : Gen R n m) : nf g.eval ≈ gen g

/-- The composition of two normal forms rewrites to the normal form of the
product: Theorem 5.26 through the trace of Lemma 5.24. -/
axiom nf_comp (A : Matrix (Bits m) (Bits n) R) (B : Matrix (Bits k) (Bits m) R) :
    nf A ⨾ nf B ≈ nf (B * A)

/-- The tensor of two normal forms rewrites to the normal form of the
Kronecker product: Theorem 5.26 with the negation of Lemma 5.23 and the
absorption of Lemma 5.25. -/
axiom nf_tensor (A : Matrix (Bits m) (Bits n) R) (B : Matrix (Bits m') (Bits n') R)
    (hn : N = n + n') (hm : M = m + m') :
    tensor (nf A) (nf B) hn hm ≈
      nf (.of fun o i => A (o.left hm) (i.left hn) * B (o.right hm) (i.right hn))

/-! ## Mine -/

/-- Every diagram rewrites to the normal form of its matrix. -/
theorem eqv_nf (a : Diagram R n m) : a ≈ nf a.eval := by
  induction a with
  | id n => exact (nf_id n).symm
  | gen g => exact (nf_gen g).symm
  | comp a b iha ihb => exact (Eqv.comp iha ihb).trans (nf_comp _ _)
  | tensor a b hn hm iha ihb => exact (Eqv.tensor hn hm iha ihb).trans (nf_tensor _ _ hn hm)

end Diagram

open Diagram

/-- The ZW calculus is complete, Theorem 5.27: two diagrams with the same
matrix over `R` are equal in the calculus. -/
theorem complete {a b : Diagram R n m} (h : a.eval = b.eval) : a ≈ b :=
  (eqv_nf a).trans (h ▸ (eqv_nf b).symm)

/-- Two diagrams are equal in the calculus exactly when they have the same
matrix. -/
theorem eqv_iff {a b : Diagram R n m} : a ≈ b ↔ a.eval = b.eval := ⟨Eqv.sound, complete⟩

end DisCoLean.ZW

#print axioms DisCoLean.ZW.complete
