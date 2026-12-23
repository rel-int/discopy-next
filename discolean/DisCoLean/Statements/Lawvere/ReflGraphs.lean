import DisCoLean.Lawvere.ReflGraphs

/-! # Reflexive graphs as applications of `Δ₁`

The claim of Lawvere, *Display of graphics and their applications* (1989), §I, that the right
actions of the three-element graphic monoid `Δ₁` are the reflexive graphs. -/

open CategoryTheory DisCoLean.Lawvere.Graphic

universe u

namespace DisCoLean.Statements.Lawvere.ReflGraphs

/-- §I: the category of reflexive graphs is equivalent to the category of right actions of `Δ₁`
with equivariant maps: a graph goes to its edges acted on by `e ∂₀ = refl (src e)`,
`e ∂₁ = refl (tgt e)`, and an action to the graph of its elements with the elements fixed by `∂₀`
as points; both round trips are natural isomorphisms. -/
theorem reflGraph_equivalence :
    ∃ e : ReflGraph.{u} ≌ DeltaSet.{u}, e.functor = toDeltaSet ∧ e.inverse = ofDeltaSet :=
  ⟨reflGraphEquivalence, rfl, rfl⟩

end DisCoLean.Statements.Lawvere.ReflGraphs
