import DisCoLean.Biproduct.Signature
import DisCoLean.Biproduct.Free
import DisCoLean.Monoidal.Doctrine
import DisCoLean.Monoidal.Formal
import DisCoLean.Monoidal.Interchange

/-!
# `discopy.biproduct`

The doctrine of `discopy.biproduct`: every stage of `Doctrine.Complete`, built
from those of `monoidal` on the generators and the axioms it adds, or
admitted by name.
-/

namespace DisCoLean.Biproduct

open CategoryTheory Extrinsic

/-- `biproduct` adds the axioms of a bialgebra to `copydiscard` and `comarkov`. -/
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

/-- The normal form of `biproduct.Diagram`, `Diagram.normal_form`: admitted
until it is stated in Lean. -/
instance normalising : Doctrine.Normalising Signature Doctrine.Theory.monoidal := sorry

/-- The plumbing of `biproduct`, `Matrix`, the copies, merges and permutations
of a box, glued to its generators: admitted until its steps are stated in Lean.
-/
instance plumbed : Doctrine.Plumbed Signature Doctrine.Theory.monoidal := sorry

/-- `Diagram.normalization`: admitted with the normal form. -/
def normalization {S : Signature} [Doctrine.Signature.Hashable S]
    (f : Doctrine.Diagrams.Diagram S) (_ : Normalising.Normalisable f) :
    Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f) :=
  sorry

/-- The rewrites: Python's `Interchange`, `Layer.merge` and the axioms. -/
instance rewriting : Doctrine.Rewriting Signature Doctrine.Theory.monoidal :=
  Monoidal.Level.rewriting normalization

/-- The terms of `biproduct`, those of `copydiscard`: admitted until they are stated in Lean. -/
instance terms : Doctrine.Terms Signature Doctrine.Theory.monoidal := sorry

example : Doctrine.Complete Signature Doctrine.Theory.monoidal := inferInstance

end DisCoLean.Biproduct
