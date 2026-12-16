import DisCoLean.Compact.Signature
import DisCoLean.CopyDiscard.Signature
import DisCoLean.Mergenoise.Signature

/-!
# Signatures of Frobenius diagrams

`discopy.frobenius` adds to the generators of `discopy.compact` the spiders
`Spider(n_legs_in, n_legs_out, typ)`: its copies and its merges are spiders,
with one leg in and with one leg out.
-/

namespace DisCoLean.Frobenius

open Monoidal (Free)
open Pivotal (Wire)
open FreeMonoid (ofList)

/-- The spiders of a monoidal signature, `HypergraphCategory.spider`. -/
class Structure (S : Monoidal.Signature) where
  /-- `Diagram.spiders(m, n, x)` on a wire. -/
  spider (m n : ℕ) (x : S.Ob) :
    Free.Hom S (ofList (List.replicate m x)) (ofList (List.replicate n x))

/-- The boundaries of the generators `frobenius` adds. -/
inductive Structural (Ob : Type)
  /-- `frobenius.Spider(n_legs_in, n_legs_out, typ)`. -/
  | Spider (n_legs_in n_legs_out : ℕ) (typ : Ob)

namespace Structural

  variable {Ob : Type}

  def dom : Structural Ob → FreeMonoid Ob
    | Spider m _ x => ofList (List.replicate m x)

  def cod : Structural Ob → FreeMonoid Ob
    | Spider _ n x => ofList (List.replicate n x)

end Structural

/-- The objects and the boxes that generate a free hypergraph category: a
wire is an object with a flag for its adjoint. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid (Wire Ob)
  cod : Box → FreeMonoid (Wire Ob)

/-- The compact signature whose boxes are those of the level and its
spiders. -/
def Signature.toCompact (S : Signature) : Compact.Signature where
  Ob := S.Ob
  Box := S.Box ⊕ Structural (Wire S.Ob)
  dom := Sum.elim S.dom Structural.dom
  cod := Sum.elim S.cod Structural.cod

/-- The monoidal signature of the level: its boxes, its spiders, and the cups,
the caps and the swaps of `compact`. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature := S.toCompact.toMonoidal

instance (S : Signature) [DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob :=
  inferInstanceAs (DecidableEq (S.Ob × Bool))

/-- The cups and the caps of `compact`. -/
instance (S : Signature) : Pivotal.Structure S.toMonoidal :=
  inferInstanceAs (Pivotal.Structure S.toCompact.toMonoidal)

/-- The swaps of `compact`. -/
instance (S : Signature) : Balanced.Structure S.toMonoidal :=
  inferInstanceAs (Balanced.Structure S.toCompact.toMonoidal)

/-- `frobenius.Spider(m, n, x)`. -/
instance (S : Signature) : Structure S.toMonoidal where
  spider m n x := Free.Hom.box (S := S.toMonoidal) (.inl (.inr (.Spider m n x)))

/-- The copies, spiders with one leg in. -/
instance (S : Signature) : CopyDiscard.Structure S.toMonoidal where
  copy x n := Structure.spider 1 n x

/-- The merges, spiders with one leg out. -/
instance (S : Signature) : Mergenoise.Structure S.toMonoidal where
  merge x n := Structure.spider n 1 x

end DisCoLean.Frobenius
