import DisCoLean.Frobenius.Signature
import DisCoLean.Compact.Free
import DisCoLean.CopyDiscard.Free
import DisCoLean.Mergenoise.Free

/-!
# The free hypergraph category, as theory

`abc.HypergraphCategory` is compact, Markov and comarkov, its comonoids and
its monoids the spiders with one leg in and with one leg out, up to the
axioms of a special commutative Frobenius algebra: spiders connected by a leg
fuse, splitting a wire then merging it back is the identity, and spiders do
not see the order of their legs. Its axiom `spider_delay` is that of a level
with a delay, which `feedback` admits.
-/

namespace DisCoLean.Frobenius

open Monoidal (Free Ty)
open FreeMonoid (of)

variable {S : Monoidal.Signature} [Pivotal.Structure S] [Balanced.Structure S]
  [CopyDiscard.Structure S] [Mergenoise.Structure S] [Structure S]

/-- A constructor for each axiom of `abc.HypergraphCategory`, between two
typed terms of the same boundary, and one for each level it inherits. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  | compact {A B : Ty S} {t u : Free.Hom S A B} : Compact.Ax t u → Ax t u
  | copydiscard {A B : Ty S} {t u : Free.Hom S A B} : CopyDiscard.Ax t u → Ax t u
  | mergenoise {A B : Ty S} {t u : Free.Hom S A B} : Mergenoise.Ax t u → Ax t u
  /-- The axiom `spider_fusion`. -/
  | spider_fusion (x : S.Ob) (m n : ℕ) :
      Ax ((Structure.spider m 1 x).comp (Structure.spider 1 n x)) (Structure.spider m n x)
  /-- The axiom `spider_specialness`. -/
  | spider_specialness (x : S.Ob) :
      Ax ((Structure.spider 1 2 x).comp (Structure.spider 2 1 x)) (Free.Hom.id (of x))
  /-- The axiom `spider_commutativity`. -/
  | spider_commutativity (x : S.Ob) :
      Ax ((Braided.Structure.braid x x).comp (Structure.spider 2 1 x)) (Structure.spider 2 1 x)

/-- The free hypergraph category: the terms of `abc.MonoidalCategory` on the
boxes, the cups, the caps, the swaps and the spiders, up to the axioms of
`abc.HypergraphCategory`. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Frobenius
