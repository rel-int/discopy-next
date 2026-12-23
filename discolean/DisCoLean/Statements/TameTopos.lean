import DisCoLean.TameTopos

/-! # Lawvere's tame interval, and the order of the interval in the topos

The tame interval problem at site level, and the totality step of Menni's Proposition 10.6
(2014, pages 565 and 566), which carries the site-level answers to the topos: yes for his
polynomial site `A`, no for his site `C` of unilateral maps, both for the usual order of the
interval, answering his question on page 566 for that order. The total order of the interval in
a tame topos was proved before by Barton and Commelin (arXiv:2108.11952, Proposition 11.5) for
sheaves on all closed and bounded definable sets; the sites here are monoids of maps of the
interval with partitions. -/

open DisCoLean.TameInterval

namespace DisCoLean.Statements.TameTopos

/-- The problem at site level: the piecewise-polynomial maps are a tame interval. The site-level
order is the order of `I` in the topos by `menni_10_6_reduction`, so the usual order is total there
(`piecewisePolynomial_topos`); the geometric morphism to simplicial sets and Lawvere's further
questions are not stated. -/
theorem siteLevel_tame : SiteLevelTameIntervalProblem := ⟨_, piecewisePolynomial_tame⟩

theorem polynomial_restrictionClosed : RestrictionClosed DisCoLean.TameInterval.Polynomial :=
  Polynomial.restrictionClosed
theorem linear_restrictionClosed : RestrictionClosed Linear := Linear.restrictionClosed
theorem uni_restrictionClosed : RestrictionClosed Uni := Uni.restrictionClosed
theorem piecewisePolynomial_restrictionClosed : RestrictionClosed PP := PP.restrictionClosed
/-- Menni's reduction (p. 565), proved for every monoid of unilateral maps closed under rescaled
restriction: the usual order of `I` is total in the topos of sheaves for the partition topology
exactly when every pair of maps is ordered on the pieces of some partition. -/
theorem menni_10_6_reduction (M : IntervalMonoid) :
    M.ToposTotallyOrdered ↔ TotallyOrdered M.carrier := IntervalMonoid.toposTotallyOrdered_iff
/-- The same for every monoid whose comparison sets are finite unions of points and intervals, e.g.
the continuous definable maps of an o-minimal expansion of the real ordered field with
parameters (o-minimality is not in Mathlib). -/
theorem toposTotallyOrdered_of_ordConnected (M : IntervalMonoid)
    (h : ∀ α ∈ M.carrier, ∀ β ∈ M.carrier, ∃ s : Finset (Set ℝ), (∀ J ∈ s, J.OrdConnected) ∧
      {z | z ∈ I ∧ α z ≤ β z} = ⋃ J ∈ s, J) : M.ToposTotallyOrdered :=
  M.toposTotallyOrdered_of_ordConnected h
theorem menni_10_6_topos : IntervalMonoid.linear.ToposTotallyOrdered :=
  linear_toposTotallyOrdered
/-- Yes to Menni's question (p. 566) for `Shv(A, K)`, for the usual order. -/
theorem menni_566_polynomial : IntervalMonoid.polynomial.ToposTotallyOrdered :=
  polynomial_toposTotallyOrdered
theorem piecewisePolynomial_topos : IntervalMonoid.piecewisePolynomial.ToposTotallyOrdered :=
  piecewisePolynomial_toposTotallyOrdered
/-- No to Menni's question (p. 566) for `Shv(C, K)`, `C` the unilateral maps by Turcio's
Proposition 2.3, for the usual order; another order on `I` is not excluded. -/
theorem menni_566_unilateral : ¬IntervalMonoid.uni.ToposTotallyOrdered :=
  uni_not_toposTotallyOrdered

end DisCoLean.Statements.TameTopos
