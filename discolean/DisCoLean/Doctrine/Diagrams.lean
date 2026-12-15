import DisCoLean.Doctrine.Basic
import DisCoLean.Cat.Congruence

/-!
# The diagrams of a doctrine

The data structure of Python, the same at every level: a diagram is a
`cat.Arrow` of layers, `inside`, between two types, and it is compared up to
local steps on consecutive layers. A layer is a box for `cat`, and a
`monoidal.Layer` from `monoidal` on: boxes side by side with plumbing between
them. The steps are data, as Python's step classes are, e.g.
`monoidal.Interchange`; that two diagrams are related is a proposition, the
closure of one step in context, `Cat.Arrow.Rel`.

A diagram is a category of the theory up to that relation: the identity and
the composition are those of `cat.Arrow`, the rest is the module's.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **The diagrams of a module of DisCoPy**: its layers with their typing,
checked by a program; the steps it compares diagrams up to; and the diagrams,
arrows of layers, as a category of `T` up to the closure of the steps. -/
class Diagrams (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T] where
  /-- The layers of a diagram, `Layer`. -/
  Layer (S : σ) [Signature.Hashable S] : Type
  /-- The typing of a layer. -/
  layer (S : σ) [Signature.Hashable S] : ExtrinsicQuiver (Doctrine.Ty S) (Layer S)
  /-- A program that checks the typing of layers, sound and complete. -/
  layerChecker (S : σ) [Signature.Hashable S] : @Checker _ (Layer S) (layer S)
  /-- The steps on consecutive layers that diagrams are compared up to, as
  data: the step classes of Python, e.g. `monoidal.Interchange`. -/
  steps (S : σ) [Signature.Hashable S] : Cat.Congruence (Layer S)
  /-- Diagrams are a category of `T` up to the closure of the steps, over the
  category of `cat.Arrow`. -/
  diagram (S : σ) [Signature.Hashable S] :
    @Theory.Struct T _ (Doctrine.obj S) (@Cat.Arrow (Layer S) _ (layer S))
      (@Cat.Arrow.category _ _ (layer S) (steps S))
  /-- A box, as a diagram. -/
  box {S : σ} [Signature.Hashable S] (b : Signature.Box S) :
    @Hom (@Cat.Arrow (Layer S) _ (layer S)) _ (@Cat.Arrow.quiver _ _ (layer S))
      (Doctrine.dom b) (Doctrine.cod b)

namespace Diagrams

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]
    {S : σ} [Signature.Hashable S]

  instance (S : σ) [Signature.Hashable S] : ExtrinsicQuiver (Doctrine.Ty S) (Layer S) :=
    layer S

  instance (S : σ) [Signature.Hashable S] : Checker (Layer S) := layerChecker S

  instance (S : σ) [Signature.Hashable S] : Cat.Congruence (Layer S) := steps S

  /-- `Diagram`: an arrow of layers. -/
  abbrev Diagram (S : σ) [Signature.Hashable S] : Type := Cat.Arrow (Layer S)

  /-- The typed diagrams from `A` to `B`. -/
  abbrev Hom (S : σ) [Signature.Hashable S] (A B : Doctrine.Ty S) : Type :=
    Extrinsic.Hom (Diagram S) A B

  /-- **The relation of diagrams is the specification**: two diagrams are
  related exactly when one step in context after another, either way, goes
  from one to the other. -/
  theorem equiv_iff {f g : Diagram S} : f ≈ g ↔ Cat.Arrow.Rel f g := Iff.rfl

  /-- Diagrams are an instance of the class of `discopy.abc` of the module. -/
  def diagramABC (S : σ) [Signature.Hashable S] : T.ABC (diagram S) := T.toABC (diagram S)

end Diagrams

end DisCoLean.Doctrine
