import DisCoLean.Symmetric.Signature
import DisCoLean.Symmetric.Free
import DisCoLean.Symmetric.Plumbing
import DisCoLean.Monoidal.Doctrine
import DisCoLean.Monoidal.Formal
import DisCoLean.Monoidal.Interchange

/-!
# `discopy.symmetric`

The doctrine of `discopy.symmetric`: every stage of `Doctrine.Complete`, built
from those of `monoidal` on the generators and the axioms it adds, or
admitted by name.
-/

namespace DisCoLean.Symmetric

open CategoryTheory Extrinsic

/-- `symmetric` adds the swaps and their axioms to `monoidal`. -/
instance level : Monoidal.Level Signature where
  toMonoidal := Signature.toMonoidal
  axioms _ := inferInstance

instance signature : Doctrine.Signature Signature := Monoidal.Level.signature

/-- The theory: `Monoidal.Free` on its generators, up to its axioms. -/
instance doctrine : Doctrine Signature Doctrine.Theory.monoidal := Monoidal.Level.doctrine

/-- The diagrams: `Monoidal.Diagram` up to interchange and its axioms. -/
instance diagrams : Doctrine.Diagrams Signature Doctrine.Theory.monoidal :=
  Monoidal.Level.diagrams

/-- Coherence: `Monoidal.Level.coherent`, from its readback. -/
instance coherent : Doctrine.Coherent Signature Doctrine.Theory.monoidal :=
  Monoidal.Level.coherent

/-- Coherence against Mathlib: `Monoidal.Formal.coherence`. -/
instance formal : Doctrine.Formal Signature Doctrine.Theory.monoidal := Monoidal.Level.formal

/-- The normal form of `symmetric.Diagram`: admitted until it is stated in Lean. -/
instance normalising : Doctrine.Normalising Signature Doctrine.Theory.monoidal := sorry

/-- The plumbing of `symmetric`, `Permutation`, glued to the swaps of its
diagrams: admitted until the steps of `Symmetric/Plumbing.lean` are stated,
by Moore's presentation of the symmetric group. -/
instance plumbed : Doctrine.Plumbed Signature Doctrine.Theory.monoidal := sorry

/-- `Diagram.normalization`: admitted with the normal form. -/
def normalization {S : Signature} [Doctrine.Signature.Hashable S]
    (f : Doctrine.Diagrams.Diagram S) (_ : Normalising.Normalisable f) :
    Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f) :=
  sorry

/-- The rewrites: Python's `Interchange`, `Layer.merge` and the axioms. -/
instance rewriting : Doctrine.Rewriting Signature Doctrine.Theory.monoidal :=
  Monoidal.Level.rewriting normalization

/-- The terms of `symmetric`, `symmetric.Term`, linear: admitted until they are
stated in Lean. -/
instance terms : Doctrine.Terms Signature Doctrine.Theory.monoidal := sorry

example : Doctrine.Complete Signature Doctrine.Theory.monoidal := inferInstance

end DisCoLean.Symmetric
