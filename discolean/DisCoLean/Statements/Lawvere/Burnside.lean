import DisCoLean.Lawvere.Burnside

/-! # Qualitative distinctions: the Burnside ring and the exponential

The theorems of pp. 285–286 and 292–293 of Lawvere, *Qualitative distinctions between some
toposes of generalized graphs* (1989). -/

open DisCoLean.Lawvere.Qualitative DisCoLean.Lawvere.Burnside

universe u

namespace DisCoLean.Statements.Lawvere.Burnside

/-- p. 285: in presheaves on `P(T)` (concretely, p. 284), `I² ≅ I + (T² - T) U`, `U² ≅ U` and
`U I ≅ T U`. -/
theorem relations (T : Type u) [DecidableEq T] :
    Nonempty (PGraph.Iso ((PGraph.gon T).prod (PGraph.gon T))
      ((PGraph.gon T).sum (PGraph.smul {p : T × T // p.1 ≠ p.2} (PGraph.node T)))) ∧
    Nonempty (PGraph.Iso ((PGraph.node T).prod (PGraph.node T)) (PGraph.node T)) ∧
    Nonempty (PGraph.Iso ((PGraph.node T).prod (PGraph.gon T)) (PGraph.smul T (PGraph.node T))) :=
  ⟨⟨PGraph.gonSq T⟩, ⟨PGraph.nodeSq T⟩, ⟨PGraph.nodeGon T⟩⟩

/-- p. 286: the relations give `x (x - 1) (x - T) = 0`, `u = (x² - x)/(T² - T)` and `u² = u`, and
the ring they present is that of functions on the three-point spectrum `{0, 1, T}`. -/
theorem burnside {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (T : R) (hT : IsUnit T)
    (hT1 : IsUnit (T - 1)) {x u : A} (h₁ : x ^ 2 = x + algebraMap R A (T ^ 2 - T) * u)
    (h₃ : x * u = algebraMap R A T * u) :
    x * (x - 1) * (x - algebraMap R A T) = 0 ∧ u ^ 2 = u ∧
      ∃! φ : (R × R × R) →ₐ[R] A, φ (0, 1, T) = x ∧ φ (0, 0, 1) = u := by
  have h₁' : x ^ 2 = x + (algebraMap R A T ^ 2 - algebraMap R A T) * u := by rw [h₁]; simp
  have hu : IsUnit (algebraMap R A T ^ 2 - algebraMap R A T) := by
    have : algebraMap R A T ^ 2 - algebraMap R A T = algebraMap R A (T * (T - 1)) := by
      simp; ring
    rw [this]; exact (hT.mul hT1).map _
  exact ⟨(cubic h₁' h₃).2, (u_eq hu h₁' h₃).2, spectrum T hT hT1 h₁ h₃⟩

/-- p. 286 for a finite set `T` of at least two elements, with `R = ℚ`: the relations, read in a
commutative `ℚ`-algebra with `T` the number of elements, present `ℚ³`. -/
theorem burnside_card (T : Type*) [Fintype T] (hT : 2 ≤ Fintype.card T) {A : Type*} [CommRing A]
    [Algebra ℚ A] {x u : A}
    (h₁ : x ^ 2 = x + algebraMap ℚ A ((Fintype.card T : ℚ) ^ 2 - Fintype.card T) * u)
    (h₃ : x * u = algebraMap ℚ A (Fintype.card T) * u) :
    x * (x - 1) * (x - algebraMap ℚ A (Fintype.card T)) = 0 ∧ u ^ 2 = u ∧
      ∃! φ : (ℚ × ℚ × ℚ) →ₐ[ℚ] A, φ (0, 1, Fintype.card T) = x ∧ φ (0, 0, 1) = u := by
  have h0 : (Fintype.card T : ℚ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card T ≠ 0)
  have h1 : (Fintype.card T : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (by omega : Fintype.card T ≠ 1))
  exact burnside _ (isUnit_iff_ne_zero.2 h0) (isUnit_iff_ne_zero.2 h1) h₁ h₃

/-- `R³` with `x = (0, 1, T)`, `u = (0, 0, 1)` satisfies the relations. -/
theorem spectrum_relations {R : Type*} [CommRing R] (T : R) :
    ((0, 1, T) : R × R × R) ^ 2 = (0, 1, T) + (T ^ 2 - T) • (0, 0, 1) ∧
      ((0, 0, 1) : R × R × R) ^ 2 = (0, 0, 1) ∧
      ((0, 1, T) : R × R × R) * (0, 0, 1) = T • (0, 0, 1) :=
  relations_spectrum T

/-- pp. 292–293, Theorem: for `T ≠ 2`, `I^I` is a polynomial in `I`: `1 + I` when `T` has at least
three elements (the map `1 + I ⟶ I^I` of p. 292 is a bijection of `M(T)`-sets), `1` when `T` is
empty, and `2 I²` when `T` has one element. -/
theorem exponential :
    (∀ (T : Type u), (∃ a b c : T, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      Function.Bijective (toExp T) ∧
        ∀ p t, toExp T (onePlusAct T p t) = (toExp T p).act t) ∧
    (∀ (T : Type u) [IsEmpty T], Nonempty (Unique (Exp T))) ∧
    (Function.Bijective toTwoSq ∧ ∀ (e : Exp Unit) (t : MT Unit),
      toTwoSq (e.act t) = ((toTwoSq e).1, ((toTwoSq e).2.1 * t, (toTwoSq e).2.2 * t))) :=
  ⟨fun _ h => ⟨toExp_bijective h, toExp_act⟩,
    fun T _ => ⟨{ default := toExp T none, uniq := fun _ => exp_empty _ _ }⟩, toTwoSq_bijective,
    toTwoSq_act⟩

end DisCoLean.Statements.Lawvere.Burnside
