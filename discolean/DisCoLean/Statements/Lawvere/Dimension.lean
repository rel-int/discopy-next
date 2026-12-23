import DisCoLean.Lawvere.Dimension

/-! # Aufhebung and dimension

The statements of Lawvere, *Display of graphics and their applications* (1989), pp. 67–69, on the
Aufhebung of a left ideal of a graphic monoid and its dimension. -/

open DisCoLean.Lawvere.Graphic DisCoLean.Lawvere.Dimension

universe u

namespace DisCoLean.Statements.Lawvere.Dimension

variable {M : Type u} [Monoid M] [IsGraphic M]

/-- The Aufhebung `S'` of `S`, the least left ideal `T ⊇ S` with `S ≪ T`, is unique. -/
theorem aufhebung_unique {S T T' : Set M} (h : IsAufhebungOf S T) (h' : IsAufhebungOf S T') :
    T = T' :=
  h.unique h'

/-- `(-∞)' = 0`: the Aufhebung of the empty ideal is the ideal of constants. -/
theorem aufhebung_empty (hc : (constants M).Nonempty) : IsAufhebungOf ∅ (constants M) :=
  isAufhebungOf_empty hc

/-- Proposition 17: `T₀ ≪ T` iff the left ideal `T` is connected, so `T₁ = T₀'` is the smallest
connected left ideal; and a left ideal containing a connected left ideal is connected. -/
theorem prop17 (hc : (constants M).Nonempty) :
    (∀ T : Set M, IsLeftIdeal T → (Resolves (constants M) T ↔ IsConnected T)) ∧
    (∀ T : Set M, IsAufhebungOf (constants M) T ↔
      IsLeftIdeal T ∧ IsConnected T ∧ ∀ T', IsLeftIdeal T' → IsConnected T' → T ⊆ T') ∧
    ∀ T T' : Set M, IsConnected T → IsLeftIdeal T → T ⊆ T' → IsConnected T' :=
  ⟨fun _ hT => resolves_constants_iff hc hT, isAufhebungOf_constants_iff hc,
    fun _ _ hT hTl h => DisCoLean.Lawvere.Dimension.IsConnected.mono hT hTl h⟩

/-- The dimension is well defined. -/
theorem dimension_unique {n m : ℕ} (hn : HasDimension M n) (hm : HasDimension M m) : n = m :=
  hn.unique hm

/-- Proposition 18: the free graphic monoid on at least two generators has dimension `1`. -/
theorem prop18 {α : Type u} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    HasDimension (FreeGraphic α) 1 :=
  freeGraphic_hasDimension_one hab

end DisCoLean.Statements.Lawvere.Dimension
