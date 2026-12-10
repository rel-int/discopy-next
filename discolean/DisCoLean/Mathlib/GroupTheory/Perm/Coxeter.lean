/-
Copyright (c) 2026 nightmare6728. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: nightmare6728
-/
module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The symmetric group is the Coxeter group of type A

The adjacent transpositions present the symmetric group, with the relations
of the Coxeter matrix `CoxeterMatrix.A`: each is an involution, two that are
far apart commute, and two neighbours satisfy the braid relation.

## Main statements

* `Equiv.Perm.exists_coxeterSystem`: Moore's presentation of the symmetric
  group. It is admitted: Mathlib has Coxeter systems and the matrix of type A,
  and not yet that the symmetric group is one.

It is what the plumbing of a symmetric diagram rests on: a permutation is a
composite of swaps of adjacent wires, and two such composites are the same
permutation exactly when the axioms of a symmetric monoidal category relate
them.

## References

* E. H. Moore, *Concerning the abstract groups of order k! and ½k!
  holohedrically isomorphic with the symmetric and the alternating
  substitution-groups on k letters*, Proc. London Math. Soc. 28 (1896)
* A. Björner, F. Brenti, *Combinatorics of Coxeter groups*, Springer (2005),
  Proposition 1.5.4
-/

@[expose] public section

namespace Equiv.Perm

/-- The adjacent transposition of `i` and `i + 1`. -/
def adjSwap {n : ℕ} (i : Fin n) : Perm (Fin (n + 1)) := Equiv.swap i.castSucc i.succ

/-- **Moore's presentation of the symmetric group**: the permutations of
`n + 1` points are the Coxeter group of type `A n`, with the adjacent
transpositions as simple reflections. -/
theorem exists_coxeterSystem (n : ℕ) :
    ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Perm (Fin (n + 1))),
      ∀ i, cs.simple i = adjSwap i :=
  sorry

end Equiv.Perm
