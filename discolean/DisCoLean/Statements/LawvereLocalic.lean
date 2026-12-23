import DisCoLean.LawvereLocalic

/-! # Proposition 1 of *Categories of spaces may not be generalized spaces*, the spatial case

Lawvere (1986) states it for every localic topos; this is the case of sheaves on a topological
space. -/

open CategoryTheory DisCoLean.LawvereGraphs DisCoLean.LawvereLocalic

namespace DisCoLean.Statements.LawvereLocalic

/-- Proposition 1, the spatial case: sheaves on a topological space do not satisfy both Axioms 1
and 2. -/
theorem prop_1_spatial (X : TopCat.{0}) :
    ¬Axioms12 (constantSheaf (Opens.grothendieckTopology X) (Type 0))
      (Sheaf.Ω (Opens.grothendieckTopology X)) :=
  localic_not_axioms12 X

end DisCoLean.Statements.LawvereLocalic
