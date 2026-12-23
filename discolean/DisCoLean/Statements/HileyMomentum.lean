import DisCoLean.Hiley.FiniteWeylMomentum
import DisCoLean.Statements.HileyWeyl

/-! # The momentum points of the finite Weyl algebra and the uncertainty relation

Bohm, Davies and Hiley, *Algebraic quantum mechanics and pregeometry* (2006), sections 4 and 5, over
`ℂ` with `ω = exp(2πi/n)`. The proofs are in `DisCoLean.Hiley.FiniteWeylMomentum`: the algebraic
results for any field and any primitive root of unity, the refutation of (31) as printed in
characteristic zero, and the exponentials, Hermitian operators and uncertainty relation over `ℂ`. -/

open DisCoLean.Hiley.FiniteWeyl DisCoLean.Hiley.FiniteWeylMomentum DisCoLean.Statements.HileyWeyl
  Complex Matrix

namespace DisCoLean.Statements.HileyMomentum

variable {n : ℕ} [NeZero n]

/-- Equations (27) and (28): `Z = n^{-3/2} ∑ᵢⱼₖ ω^{j(i-k)} e^{j-i}ₖ` takes the position points to
the momentum points. -/
theorem position_momentum :
    ∃ U : (Weyl n (ω n))ˣ, (U : Weyl n (ω n)) = Z n (ω n) (Real.sqrt (n ^ 3) : ℂ)⁻¹ ∧
      ∀ j : ZMod n, U * eps (ω n) j j * ↑U⁻¹ = eps' (ω n) j :=
  Z_conj _ hω (inv_ne_zero (by simp [NeZero.ne n]))

/-- Equations (29) and (30): `e¹₀ = exp(2πiP/n)` and `e⁰₁ = exp(2πiX/n)`; the sign printed in (30)
is wrong for `n ≥ 3`. -/
theorem exponentials (hn : 3 ≤ n) :
    toMatrix (ω n) hω.pow_eq_one (e (ω n) 1 0) =
      NormedSpace.exp ((2 * Real.pi * I / n) • toMatrix (ω n) hω.pow_eq_one (X' n (ω n))) ∧
    toMatrix (ω n) hω.pow_eq_one (e (ω n) 0 1) =
      NormedSpace.exp ((2 * Real.pi * I / n) • toMatrix (ω n) hω.pow_eq_one (X n (ω n))) ∧
    toMatrix (ω n) hω.pow_eq_one (e (ω n) 0 1) ≠
      NormedSpace.exp ((-2 * Real.pi * I / n) • toMatrix (ω n) hω.pow_eq_one (X n (ω n))) :=
  ⟨e10_eq_exp _ hω rfl, e01_eq_exp _ hω rfl, e01_eq_exp_as_printed _ hω rfl hn⟩

/-- Equation (31) and a caveat to (32): the commutator `[X, P]` is (31) with prefactor `1/n²`, not
`1/n`, and at no finite `n` is it `i`; the paper's (32) is the limit `n → ∞`. -/
theorem commutator (hn : 2 ≤ n) :
    X n (ω n) * X' n (ω n) - X' n (ω n) * X n (ω n) = commutatorAsPrinted (ω n) ((n : ℂ)⁻¹ ^ 2) ∧
    X n (ω n) * X' n (ω n) - X' n (ω n) * X n (ω n) ≠ commutatorAsPrinted (ω n) (n : ℂ)⁻¹ ∧
    X n (ω n) * X' n (ω n) - X' n (ω n) * X n (ω n) ≠ algebraMap ℂ _ I :=
  ⟨commutator_X_X' _ hω, commutator_X_X'_as_printed _ hω hn,
    commutator_ne_scalar _ hω _ _ I_ne_zero⟩

/-- Section 4: `X` and `P` are Hermitian with a nonzero commutator, so they obey the uncertainty
relation `ΔX ΔP ≥ ½ |⟨[X, P]⟩|`, which is not vacuous. The inequality is proved for unnormalised
quadratic forms and holds for every vector; the witness of a nonzero mean is `e₀ + i e₁`, of norm
`√2`, whose unnormalised mean of `[X, P]` is `i`, so its normalised mean is `i/2`. -/
theorem uncertainty_X_P (hn : 2 ≤ n) {ψ : ZMod n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ‖mean (toMatrix (ω n) hω.pow_eq_one (X n (ω n)) * toMatrix (ω n) hω.pow_eq_one (X' n (ω n)) -
        toMatrix (ω n) hω.pow_eq_one (X' n (ω n)) * toMatrix (ω n) hω.pow_eq_one (X n (ω n))) ψ‖ /
        2 ≤ spread (toMatrix (ω n) hω.pow_eq_one (X n (ω n))) ψ *
          spread (toMatrix (ω n) hω.pow_eq_one (X' n (ω n))) ψ ∧
    ∃ φ : ZMod n → ℂ, star φ ⬝ᵥ
      (toMatrix (ω n) hω.pow_eq_one (X n (ω n) * X' n (ω n) - X' n (ω n) * X n (ω n)) *ᵥ φ) ≠ 0 :=
  have h := X_X'_hermitian _ hω rfl
  ⟨uncertainty h.1 h.2.1 hψ, h.2.2 hn⟩

end DisCoLean.Statements.HileyMomentum
