import DisCoLean.Doctrine.Diagrams
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Normalising

/-!
# The normal form of diagrams

`Diagram.normal_form`: a program on raw diagrams, complete on those Python
normalises, e.g. the boundary-connected diagrams of `monoidal`, with the
diagrams it is complete on as a predicate. Where it is, it decides the
relation, as `Equation(up_to=normal_form)` does.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **The normal form of a module of DisCoPy**, sound and complete on the
diagrams it normalises. -/
class Normalising (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T]
    [Diagrams σ T] where
  /-- `Diagram.normal_form`, with the diagrams it is complete on. -/
  normalising (S : σ) [Signature.Hashable S] : Extrinsic.Normalising (Diagrams.Diagram S)

namespace Normalising

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]
    [Normalising σ T] {S : σ} [Signature.Hashable S]

  instance (S : σ) [Signature.Hashable S] : Extrinsic.Normalising (Diagrams.Diagram S) :=
    normalising S

  /-- Normalisable diagrams of the same type are related exactly when their
  normal forms are equal. -/
  theorem equiv_iff {A B : Doctrine.Ty S} {f g : Diagrams.Hom S A B}
      (nf : Extrinsic.Normalising.Normalisable f.val)
      (ng : Extrinsic.Normalising.Normalisable g.val) :
      f ≈ g ↔ Extrinsic.Normalising.normalForm f.val = Extrinsic.Normalising.normalForm g.val :=
    (Extrinsic.Normalising.equiv_iff nf ng).trans Subtype.ext_iff

end Normalising

end DisCoLean.Doctrine
