import DisCoLean.HileyMoyalIso

/-! # Moyal's characteristic function comes from von Neumann's idempotent

Hiley (2012), section 2, and Hiley (2014), sections 1 and 4. The proofs are in
`DisCoLean.HileyMoyal`, `DisCoLean.HileyMoyalAssoc` and `DisCoLean.HileyMoyalIso`. -/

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

/-- The Wigner function is real, and it can be negative. -/
theorem wigner_real_negative :
    (∀ (ψ : ℝ → ℂ) (p x : ℝ), (wigner ψ p x).im = 0) ∧ ∃ ψ : ℝ → ℂ, (wigner ψ 0 0).re < 0 :=
  ⟨wigner_im, _, wigner_neg⟩

/-- The equations wrong as printed, each with its corrected form: the splitting below (2) and the
sign of `σ` in section 2.5 of the 2012 paper, the scalar of `N²` for the vacuum in section 4 of
the 2014 paper and its Gaussian integrals (16), even up to a constant factor. -/
theorem as_printed :
    (∀ τ θ ψ, S τ θ ψ = U (τ / 2) (V θ (U (τ / 2) ψ))) ∧
    (¬ ∀ τ θ ψ, S τ θ ψ = U (-τ / 2) (V θ (U (τ / 2) ψ))) ∧
    (¬ ∀ α β α' β' ψ, S α β (S α' β' ψ) = cexp ((α' * β - α * β') * I) • S α' β' (S α β ψ)) ∧
    (∀ α β : ℝ, ∫ y, conj (vacuum y) * U α (V β vacuum) y =
      cexp (α * β / 2 * I) * Real.exp (-(α ^ 2 + β ^ 2) / 4)) ∧
    (¬ ∀ α β : ℝ, ∫ y, conj (vacuum y) * U α (V β vacuum) y =
      cexp (α * β / 2 * I) * Real.exp (-(α ^ 2 + β ^ 2) / 8)) ∧
    ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ α β : ℝ, (∫ x : ℝ, Real.exp (-a ^ 2 * x ^ 2 / 2) * cexp (β * x / 2 * I)) *
        (∫ p : ℝ, Real.exp (-b ^ 2 * p ^ 2 / 2) * cexp (α * p / 2 * I)) =
        (2 * Real.pi / (a * b) * Real.exp (-β ^ 2 / (8 * a ^ 2) - α ^ 2 / (8 * b ^ 2)) : ℝ)) ∧
      ¬ ∃ C : ℂ, ∀ α β : ℝ,
        (∫ x : ℝ, Real.exp (-a ^ 2 * x ^ 2 / 2) * cexp (β * x / 2 * I)) *
          (∫ p : ℝ, Real.exp (-b ^ 2 * p ^ 2 / 2) * cexp (α * p / 2 * I)) =
          C * (a * b * Real.exp (-β ^ 2 / (4 * a ^ 2) - α ^ 2 / (4 * b ^ 2)) : ℝ) :=
  ⟨S_split, S_split_as_printed, S_S_as_printed, vacuum_U_V, N_sq_as_printed,
    fun ha hb => ⟨gauss_integrals ha hb, gauss_integrals_as_printed ha hb⟩⟩

/-- The star product gives Heisenberg's relation, and the Moyal and Baker brackets reduce to the
Poisson bracket and the product to first order in `ħ`. -/
theorem moyal_star (a b : Symbol) :
    (∀ ħ, star ħ (MvPolynomial.X 0) (MvPolynomial.X 1) - star ħ (MvPolynomial.X 1)
      (MvPolynomial.X 0) = MvPolynomial.C (I * ħ)) ∧
    ∃ (m : ℕ) (q r : ℕ → Symbol), ∀ ħ : ℂ, ħ ≠ 0 →
      moyalBracket ħ a b = poisson a b + ∑ k ∈ Finset.range m, ħ ^ (k + 2) • q k ∧
      bakerBracket ħ a b = a * b + ∑ k ∈ Finset.range m, ħ ^ (k + 2) • r k :=
  ⟨x_star_p, brackets_classical a b⟩

/-- The star product is associative. -/
theorem star_associative (ħ : ℂ) (a b e : Symbol) :
    star ħ (star ħ a b) e = star ħ a (star ħ b e) :=
  star_assoc ħ a b e

open DisCoLean.HileyHeisenberg in
/-- The polynomial counterpart of the 2012 paper's conclusion: the Moyal algebra of polynomial
symbols is isomorphic to the Heisenberg algebra `[x̂, p̂] = iħ`, by a linear bijection that sends
the star product to the product and the coordinates to the operators. The Heisenberg algebra here
is the abstract quotient, not an algebra of operators on a Hilbert space. It holds for every
complex `ħ`, `0` included. -/
theorem moyal_iso (ħ : ℂ) :
    ∃ Φ : Symbol →ₗ[ℂ] Heisenberg (I * ħ), Function.Bijective Φ ∧
      Φ (MvPolynomial.X 0) = x _ ∧ Φ (MvPolynomial.X 1) = p _ ∧
      ∀ a b, Φ (star ħ a b) = Φ a * Φ b :=
  moyal_iso_complex ħ

end DisCoLean.Statements.HileyMoyal
