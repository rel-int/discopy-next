import DisCoLean.TameTopos
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Sites.Sheafification

/-! # What stays open of Lawvere's tame interval problem

Lawvere asks for a tame monoid of endomaps of the interval
([TAC Reprints 9](http://www.tac.mta.ca/tac/reprints/articles/9/tr9.pdf), p. 4;
[TAC 20(14)](http://www.tac.mta.ca/tac/volumes/20/14/20-14.pdf), p. 502), and the reason he gives
is the Joyal–Johnstone match between continuous and combinatorial topology: the topos `Δ̂`
classifies total orders with distinct ends (Mac Lane–Moerdijk VIII.8), so a geometric morphism to
`Δ̂` sending `Δ[1]` to an interval is the same as an order on that interval which is total and has
distinct ends. Whether the interval admits such an order is a different question from whether a
given order on it is total. For the pointwise order of the interval the second is settled by
`IntervalMonoid.toposTotallyOrdered_iff`: total for the linear, polynomial and piecewise-polynomial
monoids, not for the unilateral one.

The realisation half is the question Menni leaves at the end of *Continuous cohesion over sets*
([TAC 29(20)](http://www.tac.mta.ca/tac/volumes/29/20/29-20.pdf)): his Proposition 10.6, p. 565,
builds, for the piecewise-linear site, a geometric morphism `g : Shv(L, K) → Δ̂` that preserves
pieces, and his proof gives `g^*[1] = I`. On p. 566 "the reader is invited to check if there are
analogues of Proposition 10.6 for the toposes Shv(A, K) and Shv(C, K)". `HasRealisation` states
it for the one-object site of an `IntervalMonoid`, with the object iso of the proof, which is
stronger than the printed 10.6 but fixes no order or ends. It is open in Lean, not necessarily
mathematically.

Lawvere's papers do not define a cartesian closed tame category, so it is not stated here: no
paper of the five says which objects and maps it has, nor what "tame" asks of them. -/

open CategoryTheory Limits

namespace DisCoLean.TameInterval

namespace IntervalMonoid

variable (M : IntervalMonoid)

/-- The analogue of Menni's Proposition 10.6 for the monoid `M`: a geometric morphism
`g : Shv(M) → Δ̂`, given by `g^* ⊣ g_*` with `g^*` left exact, whose inverse image sends `Δ[1]` to
the interval, and which preserves pieces: `π₀ ∘ g_*`, with `π₀ = colim` the pieces of simplicial
sets, is left adjoint to the constant sheaves `f^*`, so it is `f_!` up to the canonical iso `λ` of left
adjoints. Menni's two further conditions hold by themselves over `Set`. `p ∘ g ≅ f` canonically,
since `f^*` preserves coproducts and the terminal object and so is the constant-object functor.
Every `λ` makes the square with the two `θ` commute, since both sides are maps `Γ ⟶ f_!` and these
correspond to elements of `f_!(1)`, a singleton. -/
def HasRealisation : Prop :=
  ∃ (gInv : SSet.{0} ⥤ Sheaf M.topology Type) (gDir : Sheaf M.topology Type ⥤ SSet.{0})
    (_ : gInv ⊣ gDir), Nonempty (PreservesFiniteLimits gInv) ∧
    Nonempty (gInv.obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≅
      (presheafToSheaf M.topology Type).obj M.interval) ∧
    Nonempty (gDir ⋙ colim ⊣ constantSheaf M.topology Type)

end IntervalMonoid

end DisCoLean.TameInterval
