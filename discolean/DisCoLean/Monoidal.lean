import DisCoLean.Monoidal.Signature
import DisCoLean.Monoidal.Free
import DisCoLean.Monoidal.Functor
import DisCoLean.Monoidal.Plumbing
import DisCoLean.Monoidal.Layer
import DisCoLean.Monoidal.Diagram
import DisCoLean.Monoidal.Congruence
import DisCoLean.Monoidal.Coherence
import DisCoLean.Monoidal.Gluing
import DisCoLean.Monoidal.Formal
import DisCoLean.Monoidal.Encoding
import DisCoLean.Monoidal.Normalisation
import DisCoLean.Monoidal.Oracle
import DisCoLean.Monoidal.Category
import DisCoLean.Monoidal.Term
import DisCoLean.Monoidal.Interchange
import DisCoLean.Monoidal.Doctrine

/-!
# `discopy.monoidal`

The doctrine of `discopy.monoidal`: every stage of `Doctrine.Complete`,
proved in the files of `DisCoLean/Monoidal/` or admitted by name.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

/-- `monoidal` is the level with no generator and no axiom of its own. -/
instance level : Level Signature where
  toMonoidal := id
  axioms _ := Free.Axioms.none

instance signature : Doctrine.Signature Signature := Level.signature

/-- The theory: `Monoidal.Free` and `monoidal.Functor`. -/
instance doctrine : Doctrine Signature Doctrine.Theory.monoidal := Level.doctrine

/-- The diagrams: `Monoidal.Diagram` up to interchange. -/
instance diagrams : Doctrine.Diagrams Signature Doctrine.Theory.monoidal := Level.diagrams

/-- Coherence: `Level.coherent`, from its readback. -/
instance coherent : Doctrine.Coherent Signature Doctrine.Theory.monoidal := Level.coherent

/-- Coherence against Mathlib: `Formal.coherence` for a signature with no
bubble. Admitted, as a signature of `monoidal` may have bubbles, e.g.
`monoidal.Bubble`, which Mathlib's free monoidal category does not have. -/
instance formal : Doctrine.Formal Signature Doctrine.Theory.monoidal := sorry

/-- The normal form: `Diagram.normalising`, whose soundness and
completeness are admitted there. -/
instance normalising : Doctrine.Normalising Signature Doctrine.Theory.monoidal where
  normalising S _ :=
    letI := Level.decEqOb S
    letI := Level.decEqBox S
    letI := Level.decEqBubble S
    Diagram.normalising (S := S)

/-- The plumbing of `monoidal` is its types. -/
instance plumbed : Doctrine.Plumbed Signature Doctrine.Theory.monoidal := Doctrine.Plumbed.trivial

/-- `Diagram.normalization`: the right interchangers that `normalize` takes,
by induction on its steps. Admitted, with the soundness of
`Diagram.normalising`. -/
def normalization {S : Signature} [Doctrine.Signature.Hashable S]
    (f : Doctrine.Diagrams.Diagram S) (_ : Normalising.Normalisable f) :
    Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f) :=
  sorry

/-- The rewrites: Python's `Interchange`, `Layer.merge` and the axioms. -/
instance rewriting : Doctrine.Rewriting Signature Doctrine.Theory.monoidal :=
  Level.rewriting normalization

/-- The terms of `monoidal`, `monoidal.Term`: admitted until `Monoidal/Term.lean`
is stated on `Monoidal.Diagram`. -/
instance terms : Doctrine.Terms Signature Doctrine.Theory.monoidal := sorry

example : Doctrine.Complete Signature Doctrine.Theory.monoidal := inferInstance

end DisCoLean.Monoidal
