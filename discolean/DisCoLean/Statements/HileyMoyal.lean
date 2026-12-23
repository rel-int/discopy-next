import DisCoLean.HileyMoyal

/-! # Moyal's characteristic function comes from von Neumann's idempotent

Hiley (2012), section 2, and Hiley (2014), sections 1 and 4. The proofs are in
`DisCoLean.HileyMoyal`. -/

open DisCoLean.HileyMoyal Complex ComplexConjugate MeasureTheory

namespace DisCoLean.Statements.HileyMoyal

/-- Weyl's relation, the symplectic form with its corrected sign, and Moyal's characteristic
function as the integral (3). -/
theorem weyl_moyal (α β α' β' : ℝ) (ψ : ℝ → ℂ) :
    U α (V β ψ) = cexp (α * β * I) • V β (U α ψ) ∧
    S α β (S α' β' ψ) = cexp ((α * β' - α' * β) * I) • S α' β' (S α β ψ) ∧
    charFn ψ α β = ∫ x, conj (ψ (x - α / 2)) * cexp (β * x * I) * ψ (x + α / 2) :=
  ⟨U_V α β ψ, S_S α β α' β' ψ, charFn_eq ψ α β⟩

/-- Von Neumann's idempotent: `A² = 2πA` and `A S(α, β) A = 2π e^{-α²/4 - β²/4} A`. -/
theorem von_neumann {ψ : ℝ → ℂ} (hψ : Integrable ψ) (α β : ℝ) :
    vonNeumann (vonNeumann ψ) = (2 * Real.pi : ℂ) • vonNeumann ψ ∧
    vonNeumann (S α β (vonNeumann ψ)) =
      (2 * Real.pi * Real.exp (-(α ^ 2 + β ^ 2) / 4) : ℂ) • vonNeumann ψ :=
  ⟨vonNeumann_sq hψ, vonNeumann_S hψ α β⟩

/-- Hiley's `N = V(β) Ω U(α)` squares to a multiple of itself, and for `Ω = |ψ⟩⟨ψ|` the diagonal
integral of its kernel is Moyal's characteristic function up to a phase. The integrals are
totalised: they mean what the paper says for square-integrable `ψ` and convergent integrals. -/
theorem hiley_N (g ψ : ℝ → ℂ) (α β : ℝ) :
    N g α β (N g α β ψ) = (∫ y, conj (g y) * U α (V β g) y) • N g α β ψ ∧
    ∫ x : ℝ, cexp (β * x * I) * ψ x * conj (ψ (x - α)) = cexp (α * β / 2 * I) * charFn ψ α β :=
  ⟨N_sq g α β ψ, trace_N ψ α β⟩

/-- The Wigner function can be negative. -/
theorem wigner_negative : ∃ ψ : ℝ → ℂ, (wigner ψ 0 0).im = 0 ∧ (wigner ψ 0 0).re < 0 :=
  ⟨_, wigner_im _ 0 0, wigner_neg⟩

/-- The star product gives Heisenberg's relation, and the Moyal and Baker brackets reduce to the
Poisson bracket and the product to first order in `ħ`. -/
theorem moyal_star (a b : Symbol) :
    (∀ ħ, star ħ (MvPolynomial.X 0) (MvPolynomial.X 1) - star ħ (MvPolynomial.X 1)
      (MvPolynomial.X 0) = MvPolynomial.C (I * ħ)) ∧
    ∃ (m : ℕ) (q r : ℕ → Symbol), ∀ ħ : ℂ, ħ ≠ 0 →
      moyalBracket ħ a b = poisson a b + ∑ k ∈ Finset.range m, ħ ^ (k + 2) • q k ∧
      bakerBracket ħ a b = a * b + ∑ k ∈ Finset.range m, ħ ^ (k + 2) • r k :=
  ⟨x_star_p, brackets_classical a b⟩

end DisCoLean.Statements.HileyMoyal
