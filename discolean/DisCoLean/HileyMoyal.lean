import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Moyal's characteristic function and von Neumann's idempotent

B. J. Hiley, *On the relationship between the Moyal algebra and the quantum operator algebra of
von Neumann* (2012, [arXiv:1211.2098](https://arxiv.org/abs/1211.2098)), section 2, and
*Moyal's characteristic function, the density matrix and von Neumann's idempotent* (2014,
[arXiv:1408.5680](https://arxiv.org/abs/1408.5680)), sections 1 and 4.

The operators act on functions `ψ : ℝ → ℂ`, with `ħ = 1`: `U(α) = e^{iαp̂}` translates,
`(U(α) ψ)(x) = ψ(x + α)`, and `V(β) = e^{iβx̂}` multiplies by `e^{iβx}`. The exponential
`e^{i(αp̂ + βx̂)}` of unbounded operators is not defined here: von Neumann's symmetric form
`S(α, β) = e^{-iαβ/2} U(α) V(β)` stands for it, as it does in both papers. Moyal's star product is
defined on polynomial symbols, where his series (15) of the 2012 paper is a finite sum; von
Neumann's integral form (14), meant for other symbols, is not formalised, nor are the equations of
motion of section 3 of the 2012 paper and section 2 of the 2014 paper, which are derivations in
physics with no stated function spaces.

The polynomial counterpart of the 2012 paper's main claim is proved in `DisCoLean.HileyMoyalIso`:
a bijection of polynomial symbols onto the abstract Heisenberg algebra `[x̂, p̂] = iħ` that sends
the star product to the product, not an isomorphism with von Neumann's operator algebra. It rests
on the associativity of the star product, which the paper does not state, proved in
`DisCoLean.HileyMoyalAssoc`. The first line of its (4), that the
Wigner function is the Fourier transform of the characteristic function, is not proved.

Four equations are wrong as printed and are proved so, each next to its corrected form: the
splitting of `e^{i(τp̂ + θx̂)}` below (2) of the 2012 paper, whose first factor should be
`e^{+iτp̂/2}`; the form `σ = α'β - αβ'` in section 2.5 of the 2012 paper, whose sign should be the
opposite; the value of `N²` in section 4 of the 2014 paper, whose Gaussian should be
`e^{-|γ|²}` rather than `e^{-|γ|²/2}`; and the Gaussian integrals (16) there, whose exponents
should have `8` rather than `4` in the denominators for the half frequencies they display, so that
(17) does not follow from them. Equation (15) there also writes `e^{iβx̂/2}` and `e^{iαp̂/2}` for
the `V(β)` and `U(α)` of (14), switching between half and full frequencies.

Integrals are Lebesgue integrals in Mathlib's totalised sense: a divergent integral is `0`. The
identities about `charFn`, `wigner` and `trace_N` are changes of variables that hold for every
`ψ`, and they say what the paper means only when `ψ` is square integrable and the integrals
converge; theorems that need convergence assume it.
-/

open Complex ComplexConjugate MeasureTheory

namespace DisCoLean.HileyMoyal

/-! ## The Weyl operators -/

/-- `U(α) = e^{iαp̂}`, the translation `ψ ↦ ψ(· + α)`. -/
def U (α : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => ψ (x + α)

/-- `V(β) = e^{iβx̂}`, multiplication by `e^{iβx}`. -/
noncomputable def V (β : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => cexp (β * x * I) * ψ x

/-- Von Neumann's symmetric form `S(α, β) = e^{-iαβ/2} U(α) V(β)`, which stands for
`e^{i(αp̂ + βx̂)}`, Moyal's characteristic operator `M̂(α, β)`. -/
noncomputable def S (α β : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := cexp (-(α * β / 2) * I) • U α (V β ψ)

/-- The group laws `U(α) U(β) = U(α + β)` and `V(α) V(β) = V(α + β)`. -/
theorem U_U_V_V (α β : ℝ) (ψ : ℝ → ℂ) :
    U α (U β ψ) = U (α + β) ψ ∧ V α (V β ψ) = V (α + β) ψ := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [U]; ring_nf
  · simp only [V, ← mul_assoc, ← Complex.exp_add]; push_cast; ring_nf

/-- Weyl's relation `U(α) V(β) = e^{iαβ} V(β) U(α)`, (6) of the 2012 paper and (10) of the 2014
paper. -/
theorem U_V (α β : ℝ) (ψ : ℝ → ℂ) : U α (V β ψ) = cexp (α * β * I) • V β (U α ψ) := by
  funext x
  simp only [U, V, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  push_cast; ring_nf

/-- The two forms of `S(α, β)`, and its action `(S(α, β) ψ)(x) = e^{iβ(x + α/2)} ψ(x + α)`. -/
theorem S_eq (α β : ℝ) (ψ : ℝ → ℂ) :
    S α β ψ = cexp (α * β / 2 * I) • V β (U α ψ) ∧
      ∀ x, S α β ψ x = cexp (β * (x + α / 2) * I) * ψ (x + α) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [S, U_V, smul_smul, ← Complex.exp_add]; congr 2; ring
  · simp only [S, U, V, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    push_cast; ring_nf

/-- The splitting below (2) of the 2012 paper as printed,
`e^{i(τp̂ + θx̂)} = e^{-iτp̂/2} e^{iθx̂} e^{iτp̂/2}`, fails: its right side is a multiplication
operator. -/
theorem S_split_as_printed : ¬ ∀ τ θ ψ, S τ θ ψ = U (-τ / 2) (V θ (U (τ / 2) ψ)) := by
  intro h
  have := congrFun (h 1 0 fun x => if x = 0 then 1 else 0) 0
  rw [(S_eq 1 0 _).2] at this
  simp [U, V] at this
  norm_num at this

/-- The splitting corrected: `e^{i(τp̂ + θx̂)} = e^{iτp̂/2} e^{iθx̂} e^{iτp̂/2}`. -/
theorem S_split (τ θ : ℝ) (ψ : ℝ → ℂ) : S τ θ ψ = U (τ / 2) (V θ (U (τ / 2) ψ)) := by
  funext x
  rw [(S_eq τ θ ψ).2]
  simp only [U, V]
  push_cast; ring_nf

/-- The commutation of two Heisenberg group elements, section 2.5 of the 2012 paper, with
`σ = αβ' - α'β`. -/
theorem S_S (α β α' β' : ℝ) (ψ : ℝ → ℂ) :
    S α β (S α' β' ψ) = cexp ((α * β' - α' * β) * I) • S α' β' (S α β ψ) := by
  funext x
  simp only [Pi.smul_apply, (S_eq _ _ _).2, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  rw [show x + α + α' = x + α' + α by ring]
  congr 2
  push_cast; ring

/-- The commutation as printed, with `σ = α'β - αβ'`, fails. -/
theorem S_S_as_printed :
    ¬ ∀ α β α' β' ψ, S α β (S α' β' ψ) = cexp ((α' * β - α * β') * I) • S α' β' (S α β ψ) := by
  intro h
  have h1 := congrFun (h (Real.pi / 2) 0 0 1 fun _ => 1) 0
  rw [S_S] at h1
  have hX : S 0 1 (S (Real.pi / 2) 0 fun _ => 1) 0 ≠ 0 := by
    rw [(S_eq _ _ _).2, (S_eq _ _ _).2]; simp [Complex.exp_ne_zero]
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 := mul_right_cancel₀ hX h1
  push_cast at h2
  rw [show ((Real.pi : ℂ) / 2 * 1 - 0 * 0) * I = Real.pi / 2 * I by ring,
    show (0 * 0 - (Real.pi : ℂ) / 2 * 1) * I = -Real.pi / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I] at h2
  have : (2 : ℂ) * I = 0 := by linear_combination h2
  simp at this

/-! ## The characteristic function and the Wigner function -/

/-- Moyal's characteristic function `M_ψ(τ, θ) = ⟨ψ, M̂(τ, θ) ψ⟩`, (2) of both papers. -/
noncomputable def charFn (ψ : ℝ → ℂ) (τ θ : ℝ) : ℂ := ∫ x, conj (ψ x) * S τ θ ψ x

/-- Equation (3) of both papers: `M_ψ(τ, θ) = ∫ ψ*(x - τ/2) e^{iθx} ψ(x + τ/2) dx`. -/
theorem charFn_eq (ψ : ℝ → ℂ) (τ θ : ℝ) :
    charFn ψ τ θ = ∫ x, conj (ψ (x - τ / 2)) * cexp (θ * x * I) * ψ (x + τ / 2) := by
  rw [charFn, ← integral_sub_right_eq_self _ (τ / 2)]
  congr 1
  funext x
  rw [(S_eq τ θ ψ).2]
  rw [show x - τ / 2 + τ = x + τ / 2 by ring]
  push_cast; ring_nf

/-- The Wigner function `F_ψ(p, x) = (1/2π) ∫ ψ*(x - τ/2) e^{-ipτ} ψ(x + τ/2) dτ`, the second line
of (4) of the 2012 paper. -/
noncomputable def wigner (ψ : ℝ → ℂ) (p x : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ, conj (ψ (x - τ / 2)) * cexp (-(p * τ) * I) * ψ (x + τ / 2)

/-- The Wigner function is real. -/
theorem wigner_im (ψ : ℝ → ℂ) (p x : ℝ) : (wigner ψ p x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, wigner, map_mul, ← integral_conj]
  congr 1
  · rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  · conv_lhs => rw [← integral_neg_eq_self]
    congr 1; funext τ
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
      Complex.conj_I]
    rw [show x - -τ / 2 = x + τ / 2 by ring, show x + -τ / 2 = x - τ / 2 by ring]
    push_cast
    ring_nf

/-- Section 2.2 of the 2012 paper: "it is not difficult to find situations in which `F_ψ` becomes
negative". It does at the origin for the first excited state `ψ(x) = x e^{-x²/2}` of the
oscillator. -/
theorem wigner_neg : (wigner (fun x => x * Real.exp (-x ^ 2 / 2)) 0 0).re < 0 := by
  set g : ℝ → ℝ := fun τ => τ ^ 2 * Real.exp (-(1 / 4) * τ ^ 2) with hg
  have e (τ : ℝ) : conj ((fun x : ℝ => (x : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)) (0 - τ / 2)) *
      cexp (-(((0 : ℝ) : ℂ) * τ) * I) *
        (fun x : ℝ => (x : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)) (0 + τ / 2) =
      ((-(1 / 4) * g τ : ℝ) : ℂ) := by
    simp only [hg, map_mul, Complex.conj_ofReal]
    push_cast
    rw [show (0:ℂ) * τ = 0 by ring, neg_zero, zero_mul, Complex.exp_zero, mul_one,
      show (-(1/4) * (τ:ℂ)^2) = -(0 - (τ:ℂ) / 2) ^ 2 / 2 + -(0 + (τ:ℂ) / 2) ^ 2 / 2 by ring,
      Complex.exp_add]
    ring
  rw [wigner]
  simp_rw [e]
  rw [integral_complex_ofReal,
    show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, integral_const_mul]
  have hi : Integrable g := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := 2) (by norm_num)
    simpa only [Real.rpow_two] using this
  have hpos : 0 < ∫ τ, g τ := by
    refine (integral_pos_iff_support_of_nonneg (fun τ => by simp only [hg]; positivity) hi).2 ?_
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support g := fun τ (hτ : 0 < τ) => by
      simp only [Function.mem_support, hg]; positivity
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have : 0 < (2 * Real.pi)⁻¹ := by positivity
  nlinarith

/-! ## Hiley's idempotent `N(α, β) = V(β) Ω U(α)` -/

/-- The map `Ω = |g⟩⟨g|`, `ψ ↦ ⟨g, ψ⟩ g`, an orthogonal projection when `g` has norm `1`, as the
vacuum `vacuum` does. -/
noncomputable def proj (g ψ : ℝ → ℂ) : ℝ → ℂ := (∫ y, conj (g y) * ψ y) • g

/-- Hiley's `N(α, β) = V(β) Ω U(α)`, (14) of the 2014 paper. -/
noncomputable def N (g : ℝ → ℂ) (α β : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := V β (proj g (U α ψ))

/-- `N(α, β)² = ⟨g, U(α) V(β) g⟩ N(α, β)` for any `g`. This alone allows the scalar `0`; for the
vacuum `vacuum_U_V` computes it and it is nonzero, so `N` is idempotent up to a nonzero scalar. -/
theorem N_sq (g : ℝ → ℂ) (α β : ℝ) (ψ : ℝ → ℂ) :
    N g α β (N g α β ψ) = (∫ y, conj (g y) * U α (V β g) y) • N g α β ψ := by
  funext x
  simp only [N, proj, U, V, Pi.smul_apply, smul_eq_mul]
  set c := ∫ y, (starRingEnd ℂ) (g y) * ψ (y + α)
  have h (y : ℝ) : (starRingEnd ℂ) (g y) * (cexp (↑β * ↑(y + α) * I) * (c * g (y + α))) =
      c * ((starRingEnd ℂ) (g y) * (cexp (↑β * ↑(y + α) * I) * g (y + α))) := by ring
  simp_rw [h, integral_const_mul]
  ring

/-- The normalised vacuum `π^{-1/4} e^{-x²/2}`. -/
noncomputable def vacuum (x : ℝ) : ℂ := (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-x ^ 2 / 2) : ℝ)

/-- On the vacuum, `⟨0|U(α) V(β)|0⟩ = e^{iαβ/2} e^{-|γ|²}` with `γ = (α + iβ)/2`, so
`|γ|² = (α² + β²)/4`. -/
theorem vacuum_U_V (α β : ℝ) :
    ∫ y, conj (vacuum y) * U α (V β vacuum) y =
      cexp (α * β / 2 * I) * Real.exp (-(α ^ 2 + β ^ 2) / 4) := by
  have hc : ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) =
      ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]; norm_num
  have hint (y : ℝ) : conj (vacuum y) * U α (V β vacuum) y =
      ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (-1 * (y : ℂ) ^ 2 + (-α + β * I) * y + (-α ^ 2 / 2 + α * β * I)) := by
    rw [show conj (vacuum y) = vacuum y from Complex.conj_ofReal _]
    simp only [vacuum, U, V, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [← hc]
    calc _ = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        (cexp ((-y ^ 2 / 2 : ℝ) : ℂ) * cexp (↑β * ((y + α : ℝ) : ℂ) * I) *
          cexp ((-(y + α) ^ 2 / 2 : ℝ) : ℂ)) := by ring
      _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hint]
  rw [integral_const_mul, integral_cexp_quadratic (by norm_num)]
  rw [show (Real.pi : ℂ) / -(-1 : ℂ) = ((Real.pi : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow Real.pi_pos.le,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
  norm_num
  rw [← Complex.exp_add]
  congr 1
  linear_combination ((β : ℂ) ^ 2 / 4) * Complex.I_sq

/-- The scalar printed in section 4 of the 2014 paper, `e^{iαβ/2} e^{-|γ|²/2}` in `N² = c N`, is not
the scalar `⟨0|U(α) V(β)|0⟩` of the vacuum: at `α = 2`, `β = 0` it is `e^{-1/2}` against `e^{-1}`.
This refutes the scalar, not an operator equation. -/
theorem N_sq_as_printed :
    ¬ ∀ α β : ℝ, ∫ y, conj (vacuum y) * U α (V β vacuum) y =
      cexp (α * β / 2 * I) * Real.exp (-(α ^ 2 + β ^ 2) / 8) := by
  intro h
  have h2 := h 2 0
  rw [vacuum_U_V] at h2
  norm_num at h2
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by
    norm_num, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at h2
  have := Real.exp_injective (Complex.ofReal_injective h2)
  norm_num at this

/-- The Gaussian integrals (16) of the 2014 paper:
`∫ e^{-a²x²/2} e^{iβx/2} dx ∫ e^{-b²p²/2} e^{iαp/2} dp = (2π/ab) e^{-β²/8a² - α²/8b²}`. -/
theorem gauss_integrals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α β : ℝ) :
    (∫ x : ℝ, Real.exp (-a ^ 2 * x ^ 2 / 2) * cexp (β * x / 2 * I)) *
      (∫ p : ℝ, Real.exp (-b ^ 2 * p ^ 2 / 2) * cexp (α * p / 2 * I)) =
      (2 * Real.pi / (a * b) * Real.exp (-β ^ 2 / (8 * a ^ 2) - α ^ 2 / (8 * b ^ 2)) : ℝ) := by
  have one (c : ℝ) (hc : 0 < c) (γ : ℝ) :
      ∫ x : ℝ, (Real.exp (-c ^ 2 * x ^ 2 / 2) : ℂ) * cexp (γ * x / 2 * I) =
        ((Real.sqrt (2 * Real.pi) / c : ℝ) : ℂ) * (Real.exp (-γ ^ 2 / (8 * c ^ 2)) : ℂ) := by
    have h (x : ℝ) : (Real.exp (-c ^ 2 * x ^ 2 / 2) : ℂ) * cexp (γ * x / 2 * I) =
        cexp (-(c ^ 2 / 2 : ℂ) * (x : ℂ) ^ 2 + (γ / 2 * I) * x + 0) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [h]
    rw [integral_cexp_quadratic (by
      rw [show (-(c ^ 2 / 2 : ℂ)) = ((-(c ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      have := pow_pos hc 2; linarith)]
    have hpow : ((Real.pi : ℂ) / -(-(c ^ 2 / 2 : ℂ))) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) / c : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / -(-(c ^ 2 / 2 : ℂ)) = ((2 * Real.pi / c ^ 2 : ℝ) : ℂ) by
          push_cast; field_simp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq hc.le]
    rw [hpow, Complex.ofReal_exp]
    congr 2
    push_cast
    field_simp
    linear_combination (8 * (γ : ℂ) ^ 2 / (c : ℂ) ^ 2) * Complex.I_sq
  rw [one a ha β, one b hb α]
  push_cast
  have h2 : (Real.sqrt (2 * Real.pi) : ℂ) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  rw [show (-β ^ 2 / (8 * a ^ 2) - α ^ 2 / (8 * b ^ 2) : ℂ) =
      -β ^ 2 / (8 * a ^ 2) + -α ^ 2 / (8 * b ^ 2) by ring, Complex.exp_add, ← h2]
  ring

/-- The value printed in (16), `ab e^{-β²/4a² - α²/4b²}`, is wrong even up to a constant factor,
which the paper says it ignores. -/
theorem gauss_integrals_as_printed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ C : ℂ, ∀ α β : ℝ,
      (∫ x : ℝ, Real.exp (-a ^ 2 * x ^ 2 / 2) * cexp (β * x / 2 * I)) *
        (∫ p : ℝ, Real.exp (-b ^ 2 * p ^ 2 / 2) * cexp (α * p / 2 * I)) =
        C * (a * b * Real.exp (-β ^ 2 / (4 * a ^ 2) - α ^ 2 / (4 * b ^ 2)) : ℝ) := by
  rintro ⟨C, hC⟩
  have h0 := hC 0 0
  have h1 := hC (2 * b) 0
  rw [gauss_integrals ha hb] at h0 h1
  have hab : a * b ≠ 0 := by positivity
  norm_num at h0 h1
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : (2 * (b : ℂ)) ^ 2 / (8 * (b : ℂ) ^ 2) = 1 / 2 := by field_simp <;> ring
  have e2 : (2 * (b : ℂ)) ^ 2 / (4 * (b : ℂ) ^ 2) = 1 := by field_simp <;> ring
  rw [e1, e2] at h1
  have hK : (2 * (Real.pi : ℂ) / (a * b)) ≠ 0 := by
    have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have h2 : (a : ℂ) * b ≠ 0 := by exact_mod_cast hab
    exact div_ne_zero (mul_ne_zero two_ne_zero h1) h2
  have h3 : cexp (-(1 / 2)) = cexp (-1) := by
    apply mul_left_cancel₀ hK
    linear_combination h1 - cexp (-1) * h0
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by
    norm_num, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at h3
  have := Real.exp_injective (Complex.ofReal_injective h3)
  norm_num at this

/-- Equations (19) and (20) of the 2014 paper: for `Ω = |ψ⟩⟨ψ|` the diagonal integral
`∫ ⟨x|N(α, β)|x⟩ dx` is Moyal's characteristic function up to the phase `e^{iαβ/2}`. This is the
paper's change of variables on the kernel, not a theorem about the trace of an operator. -/
theorem trace_N (ψ : ℝ → ℂ) (α β : ℝ) :
    ∫ x : ℝ, cexp (β * x * I) * ψ x * conj (ψ (x - α)) = cexp (α * β / 2 * I) * charFn ψ α β := by
  rw [charFn_eq, ← integral_const_mul, ← integral_add_right_eq_self _ (α / 2)]
  congr 1
  funext y
  rw [show y + α / 2 - α = y - α / 2 by ring]
  push_cast
  rw [show cexp (↑β * (↑y + ↑α / 2) * I) = cexp (↑α * ↑β / 2 * I) * cexp (↑β * ↑y * I) by
    rw [← Complex.exp_add]; congr 1; ring]
  ring

/-! ## Von Neumann's idempotent -/

/-- The Gaussian `g(x) = e^{-x²/2}`, the vacuum up to normalisation. -/
noncomputable def gauss (x : ℝ) : ℂ := Real.exp (-x ^ 2 / 2)

/-- Von Neumann's operator `A = ∫∫ e^{-α²/4 - β²/4} S(α, β) dα dβ`, (12) of the 2014 paper. -/
noncomputable def vonNeumann (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) * S q.1 q.2 ψ x

/-- The Gaussian `g` is integrable. -/
theorem gauss_integrable : Integrable gauss := by
  have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).ofReal (𝕜 := ℂ)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [gauss]; congr 2; ring

/-- `∫ g² = √π`. -/
theorem gauss_sq : ∫ y, gauss y * gauss y = Real.sqrt Real.pi := by
  have h (y : ℝ) : gauss y * gauss y = ((Real.exp (-1 * y ^ 2)) : ℂ) := by
    simp only [gauss, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  rw [integral_complex_ofReal, integral_gaussian]; norm_num

/-- `S(α, β) g` is integrable. -/
theorem S_gauss_integrable (α β : ℝ) : Integrable (S α β gauss) := by
  have h : Integrable (fun x => gauss (x + α)) := gauss_integrable.comp_add_right α
  refine (h.const_mul (cexp (-(α * β / 2) * I))).mono ?_ (ae_of_all _ fun x => ?_)
  · have : S α β gauss = fun x => cexp (-(α * β / 2) * I) *
        (cexp (β * ((x + α : ℝ) : ℂ) * I) * (Real.exp (-(x + α) ^ 2 / 2) : ℂ)) := by
      funext x; rfl
    rw [this]; exact Continuous.aestronglyMeasurable (by fun_prop)
  · simp only [S, U, V, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp]
    have : (↑β * ↑(x + α) * I : ℂ).re = 0 := by simp
    rw [this, Real.exp_zero, one_mul]

/-- `⟨g, U(α) V(β) g⟩ = √π e^{iαβ/2} e^{-(α² + β²)/4}`, from `vacuum_U_V`. -/
theorem gauss_U_V (α β : ℝ) : ∫ y, gauss y * U α (V β gauss) y =
    Real.sqrt Real.pi * (cexp (α * β / 2 * I) * Real.exp (-(α ^ 2 + β ^ 2) / 4)) := by
  have hc : ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) =
      ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]; norm_num
  have h := vacuum_U_V α β
  have e (y : ℝ) : conj (vacuum y) * U α (V β vacuum) y =
      ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (gauss y * U α (V β gauss) y) := by
    rw [show conj (vacuum y) = vacuum y from Complex.conj_ofReal _]
    simp only [vacuum, gauss, U, V, Complex.ofReal_mul]
    rw [← hc]; ring
  simp_rw [e] at h
  rw [integral_const_mul] at h
  have hp : ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Real.sqrt Real.pi = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; norm_num
  linear_combination (Real.sqrt Real.pi : ℂ) * h - (∫ y, gauss y * U α (V β gauss) y) * hp

/-- Von Neumann's operator is `2π` times the orthogonal projection onto the Gaussian, that is
`A ψ = 2√π ⟨g, ψ⟩ g` with the unnormalised `g`, whose squared norm is `√π`. -/
theorem vonNeumann_apply {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    vonNeumann ψ = (2 * Real.sqrt Real.pi * ∫ y, gauss y * ψ y) • gauss := by
  funext x
  have hS (α β : ℝ) : (Real.exp (-(α ^ 2 + β ^ 2) / 4) : ℂ) * S α β ψ x =
      ((Real.exp (-α ^ 2 / 4) : ℂ) * ψ (x + α)) *
        cexp (-(1 / 4 : ℂ) * β ^ 2 + (((x + α / 2 : ℝ) : ℂ) * I) * β + 0) := by
    simp only [S, U, V, Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp]
    rw [mul_comm (cexp _ * ψ _), ← mul_assoc]
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hinner (α : ℝ) : ∫ β : ℝ, (Real.exp (-(α ^ 2 + β ^ 2) / 4) : ℂ) * S α β ψ x =
      (2 * Real.sqrt Real.pi : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℂ) *
        ((Real.exp (-(x + α) ^ 2 / 2) : ℂ) * ψ (x + α))) := by
    simp_rw [hS α]
    rw [integral_const_mul, integral_cexp_quadratic (by norm_num)]
    have hpow : ((Real.pi : ℂ) / -(-(1 / 4 : ℂ))) ^ (1 / 2 : ℂ) = (2 * Real.sqrt Real.pi : ℝ) := by
      rw [show (Real.pi : ℂ) / -(-(1 / 4 : ℂ)) = ((2 ^ 2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hpow]
    simp only [Complex.ofReal_exp]
    push_cast
    have e : -(α : ℂ) ^ 2 / 4 + (0 - ((x + α / 2) * I) ^ 2 / (4 * -(1 / 4))) =
        -(x : ℂ) ^ 2 / 2 + -((x : ℂ) + α) ^ 2 / 2 := by
      linear_combination ((x : ℂ) + α / 2) ^ 2 * I_sq
    calc _ = 2 * (Real.sqrt Real.pi : ℂ) * (cexp (-(α : ℂ) ^ 2 / 4) *
          cexp (0 - ((↑x + ↑α / 2) * I) ^ 2 / (4 * -(1 / 4)))) * ψ (x + α) := by ring
      _ = _ := by rw [← Complex.exp_add, e, Complex.exp_add]; ring
  have hψx : Integrable (fun α => ψ (x + α)) := hψ.comp_add_left x
  have hg : Integrable (fun β : ℝ => ((Real.exp (-(1 / 4) * β ^ 2) : ℝ) : ℂ)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).ofReal
  have hF : Integrable (fun q : ℝ × ℝ => (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) * S q.1 q.2 ψ x)
      (volume.prod volume) := by
    have hfun : (fun q : ℝ × ℝ => (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) * S q.1 q.2 ψ x) =
        fun q => ψ (x + q.1) * ((Real.exp (-q.1 ^ 2 / 4) : ℂ) *
          cexp (-(1 / 4 : ℂ) * q.2 ^ 2 + (((x + q.1 / 2 : ℝ) : ℂ) * I) * q.2 + 0)) := by
      funext q; rw [hS]; ring
    refine (hψx.mul_prod hg).mono ?_ (ae_of_all _ fun q => ?_)
    · rw [hfun]
      exact hψx.1.comp_fst.mul (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [hS]
      simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hre : (-(1 / 4 : ℂ) * (q.2 : ℂ) ^ 2 + (((x + q.1 / 2 : ℝ) : ℂ) * I) * q.2 + 0).re =
          -(1 / 4) * q.2 ^ 2 := by
        simp [Complex.mul_re, pow_two]
      rw [hre]
      have : Real.exp (-q.1 ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.1])
      have h0 : 0 ≤ Real.exp (-(1 / 4) * q.2 ^ 2) := (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg (norm_nonneg (ψ (x + q.1))) h0)]
  rw [vonNeumann, Measure.volume_eq_prod, integral_prod _ hF]
  simp only [hinner]
  rw [integral_const_mul, integral_const_mul, Pi.smul_apply, smul_eq_mul,
    ← integral_add_left_eq_self (fun y => gauss y * ψ y) x]
  simp only [gauss]
  ring

/-- Section 4 of the 2014 paper: `A² = 2πA`. -/
theorem vonNeumann_sq {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    vonNeumann (vonNeumann ψ) = (2 * Real.pi : ℂ) • vonNeumann ψ := by
  set c := 2 * Real.sqrt Real.pi * ∫ y, gauss y * ψ y
  have hA := vonNeumann_apply hψ
  rw [hA, vonNeumann_apply (gauss_integrable.smul c)]
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ∫ y, gauss y * (c * gauss y) = c * Real.sqrt Real.pi := by
    simp_rw [show ∀ y, gauss y * (c * gauss y) = c * (gauss y * gauss y) from fun y => by ring]
    rw [integral_const_mul, gauss_sq]
  rw [this, smul_smul]
  congr 1
  have : (Real.sqrt Real.pi : ℂ) * Real.sqrt Real.pi = Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  linear_combination 2 * c * this

/-- Section 4 of the 2014 paper, the condition for primitivity:
`A S(α, β) A = 2π e^{-α²/4 - β²/4} A`. -/
theorem vonNeumann_S {ψ : ℝ → ℂ} (hψ : Integrable ψ) (α β : ℝ) :
    vonNeumann (S α β (vonNeumann ψ)) =
      (2 * Real.pi * Real.exp (-(α ^ 2 + β ^ 2) / 4) : ℂ) • vonNeumann ψ := by
  set c := 2 * Real.sqrt Real.pi * ∫ y, gauss y * ψ y
  have hSc : S α β (c • gauss) = c • S α β gauss := by
    funext x; simp only [S, U, V, Pi.smul_apply, smul_eq_mul]; ring
  rw [vonNeumann_apply hψ, hSc, vonNeumann_apply ((S_gauss_integrable α β).smul c)]
  have : ∫ y, gauss y * (c • S α β gauss) y =
      c * cexp (-(α * β / 2) * I) * ∫ y, gauss y * U α (V β gauss) y := by
    rw [← integral_const_mul]; congr 1; funext y
    simp only [S, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, gauss_U_V, smul_smul]
  congr 1
  have h1 : (Real.sqrt Real.pi : ℂ) * Real.sqrt Real.pi = Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h2 : cexp (-(α * β / 2) * I) * cexp (α * β / 2 * I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  linear_combination (2 * c * (Real.exp (-(α ^ 2 + β ^ 2) / 4) : ℂ)) *
    ((Real.sqrt Real.pi : ℂ) * Real.sqrt Real.pi * h2 + h1)

/-! ## The Moyal star product on polynomial symbols -/

open MvPolynomial

/-- The phase-space coordinates: `x` is variable `0` and `p` is variable `1`. -/
abbrev Symbol := MvPolynomial (Fin 2) ℂ

/-- Moyal's star product, the series (15) of the 2012 paper,
`a ⋆ b = a exp[(iħ/2)(∂⃖ₓ ∂⃗ₚ - ∂⃗ₓ ∂⃖ₚ)] b`, on polynomials, where the series stops at the degree
of `a`. -/
noncomputable def star (ħ : ℂ) (a b : Symbol) : Symbol :=
  ∑ k ∈ Finset.range (a.totalDegree + 1), ((ħ * I / 2) ^ k / k.factorial) •
    ∑ j ∈ Finset.range (k + 1), ((-1) ^ j * k.choose j : ℂ) •
      ((pderiv 0)^[k - j] ((pderiv 1)^[j] a) * (pderiv 0)^[j] ((pderiv 1)^[k - j] b))

/-- Section 2.7 of the 2012 paper: `x ⋆ p - p ⋆ x = iħ`. -/
theorem x_star_p (ħ : ℂ) : star ħ (X 0) (X 1) - star ħ (X 1) (X 0) = C (I * ħ) := by
  simp [star, MvPolynomial.totalDegree_X, Finset.sum_range_succ, MvPolynomial.smul_eq_C_mul]
  have h : C (ħ * I / 2) + C (ħ * I / 2) = (C (I * ħ) : Symbol) := by
    rw [← map_add]; congr 1; ring
  rw [← map_mul]
  linear_combination h

/-- The Poisson bracket `∂ₓa ∂ₚb - ∂ₚa ∂ₓb`. -/
noncomputable def poisson (a b : Symbol) : Symbol :=
  pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b

/-- The Moyal bracket `(a ⋆ b - b ⋆ a)/iħ`. -/
noncomputable def moyalBracket (ħ : ℂ) (a b : Symbol) : Symbol :=
  (I * ħ)⁻¹ • (star ħ a b - star ħ b a)

/-- The Baker bracket `(a ⋆ b + b ⋆ a)/2`. -/
noncomputable def bakerBracket (ħ : ℂ) (a b : Symbol) : Symbol :=
  (2 : ℂ)⁻¹ • (star ħ a b + star ħ b a)

/-- A partial derivative lowers the total degree. -/
theorem totalDegree_pderiv {σ : Type*} (i : σ) (F : MvPolynomial σ ℂ) :
    (pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  by_cases h : s i = 0
  · simp [h]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 := le_totalDegree hs
    have hs' : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have e : (s.sum fun _ e => e) = (s - Finsupp.single i 1).degree + 1 := by
      change s.degree = _
      conv_lhs => rw [hs']
      rw [map_add, Finsupp.degree_single]
    change (s - Finsupp.single i 1).degree ≤ _
    omega

/-- A partial derivative kills a polynomial or lowers its total degree. -/
theorem totalDegree_pderiv_lt {σ : Type*} (i : σ) (F : MvPolynomial σ ℂ) :
    pderiv i F = 0 ∨ (pderiv i F).totalDegree < F.totalDegree := by
  by_cases h0 : F.totalDegree = 0
  · left; rw [totalDegree_eq_zero_iff_eq_C.1 h0, pderiv_C]
  · right; have := totalDegree_pderiv i F; omega

section Lowers

variable {σ : Type*}

/-- An operator lowers the total degree of every polynomial it does not kill. -/
def Lowers (D : Module.End ℂ (MvPolynomial σ ℂ)) : Prop :=
  ∀ F, D F = 0 ∨ (D F).totalDegree < F.totalDegree

/-- A partial derivative lowers the total degree. -/
theorem lowers_pderiv (i : σ) :
    Lowers (pderiv i : Derivation ℂ (MvPolynomial σ ℂ) _).toLinearMap :=
  totalDegree_pderiv_lt i

/-- `Dᵏ` kills `F` or lowers its degree by at least `k`. -/
theorem Lowers.pow {D : Module.End ℂ (MvPolynomial σ ℂ)} (hD : Lowers D) (k : ℕ) (F) :
    (D ^ k) F = 0 ∨ (D ^ k) F ≠ 0 ∧ ((D ^ k) F).totalDegree + k ≤ F.totalDegree := by
  induction k with
  | zero => by_cases h : F = 0 <;> simp [h]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases ih with h | ⟨h0, h⟩
    · left; rw [h, map_zero]
    · rcases hD ((D ^ k) F) with h' | h'
      · left; exact h'
      · by_cases hz : D ((D ^ k) F) = 0
        · left; exact hz
        · right; exact ⟨hz, by omega⟩

/-- `Dᵏ` kills every polynomial of degree below `k`. -/
theorem Lowers.pow_eq_zero {D : Module.End ℂ (MvPolynomial σ ℂ)} (hD : Lowers D) {k : ℕ} {F}
    (hk : F.totalDegree < k) : (D ^ k) F = 0 :=
  (hD.pow k F).resolve_right fun ⟨_, h⟩ => by omega

end Lowers

/-- Each derivative lowers the total degree. -/
theorem totalDegree_pderiv_iterate (i : Fin 2) (a : Symbol) (m : ℕ) :
    ((pderiv i)^[m] a).totalDegree ≤ a.totalDegree - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (totalDegree_pderiv i _).trans (by omega)

/-- More derivatives than the degree kill a polynomial. -/
theorem pderiv_iterate_eq_zero (i : Fin 2) (a : Symbol) {m : ℕ} (hm : a.totalDegree < m) :
    (pderiv i)^[m] a = 0 :=
  (Module.End.pow_apply _ m a).symm.trans ((lowers_pderiv i).pow_eq_zero hm)

theorem pderiv_iterate_zero (i : Fin 2) (m : ℕ) : (pderiv i)^[m] (0 : Symbol) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- The same for derivatives in both variables. -/
theorem pderiv_iterate_iterate_eq_zero (a : Symbol) {u v : ℕ} (h : a.totalDegree < u + v) :
    (pderiv 0)^[u] ((pderiv 1)^[v] a) = 0 := by
  by_cases hv : a.totalDegree < v
  · rw [pderiv_iterate_eq_zero 1 a hv, pderiv_iterate_zero]
  · apply pderiv_iterate_eq_zero
    have := totalDegree_pderiv_iterate 1 a v; omega

/-- The `k`-th term of the series (15),
`∑ⱼ (-1)ʲ (k choose j) ∂ₓ^{k-j} ∂ₚʲ a ∂ₓʲ ∂ₚ^{k-j} b`. -/
noncomputable def term (k : ℕ) (a b : Symbol) : Symbol :=
  ∑ j ∈ Finset.range (k + 1), ((-1) ^ j * k.choose j : ℂ) •
      ((pderiv 0)^[k - j] ((pderiv 1)^[j] a) * (pderiv 0)^[j] ((pderiv 1)^[k - j] b))

theorem term_eq_zero {k : ℕ} {a : Symbol} (b : Symbol) (h : a.totalDegree < k) :
    term k a b = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [pderiv_iterate_iterate_eq_zero a (by omega), zero_mul, smul_zero]

/-- Swapping the factors changes the `k`-th term by `(-1)ᵏ`. -/
theorem term_swap (k : ℕ) (a b : Symbol) : term k b a = ((-1) ^ k : ℂ) • term k a b := by
  rw [term, ← Finset.sum_range_reflect, term, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega,
    Nat.choose_symm (by omega), smul_smul]
  congr 1
  · obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
    rw [show j + i - j = i by omega, pow_add]
    have : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-((-1 : ℂ) ^ i * ((j + i).choose j : ℂ))) * this
  · exact mul_comm _ _

/-- The series may run past the degree of `a`. -/
theorem star_eq (ħ : ℂ) (a b : Symbol) {M : ℕ} (hM : a.totalDegree < M) :
    star ħ a b = ∑ k ∈ Finset.range M, ((ħ * I / 2) ^ k / k.factorial) • term k a b := by
  change ∑ k ∈ Finset.range (a.totalDegree + 1), ((ħ * I / 2) ^ k / k.factorial) • term k a b = _
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
  simp only [Finset.mem_range] at hk hk'
  rw [term_eq_zero b (by omega), smul_zero]

theorem term_zero (a b : Symbol) : term 0 a b = a * b := by simp [term]

theorem term_one (a b : Symbol) : term 1 a b = poisson a b := by
  simp [term, Finset.sum_range_succ, poisson, sub_eq_add_neg]

/-- Section 2.7 of the 2012 paper: to first order in `ħ` the Moyal bracket is the Poisson bracket
and the Baker bracket the commutative product. Both are polynomials in `ħ` with no linear
term. -/
theorem brackets_classical (a b : Symbol) :
    ∃ (m : ℕ) (q r : ℕ → Symbol), ∀ ħ : ℂ, ħ ≠ 0 →
      moyalBracket ħ a b = poisson a b + ∑ k ∈ Finset.range m, ħ ^ (k + 2) • q k ∧
      bakerBracket ħ a b = a * b + ∑ k ∈ Finset.range m, ħ ^ (k + 2) • r k := by
  set m := a.totalDegree + b.totalDegree + 1
  refine ⟨m, fun i => ((I / 2) ^ (i + 3) / (i + 3).factorial * (1 - (-1) ^ (i + 3)) / I : ℂ) •
      term (i + 3) a b,
    fun i => ((I / 2) ^ (i + 2) / (i + 2).factorial * (1 + (-1) ^ (i + 2)) / 2 : ℂ) •
      term (i + 2) a b, fun ħ hħ => ?_⟩
  have hI : I ≠ 0 := I_ne_zero
  constructor
  · have hab := star_eq ħ a b (M := m + 3) (by omega)
    have hba := star_eq ħ b a (M := m + 3) (by omega)
    simp only [term_swap _ a b, smul_smul] at hba
    rw [moyalBracket, hab, hba, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [term_zero, smul_add, Finset.smul_sum, smul_smul]
    norm_num
    rw [add_comm]
    congr 1
    · rw [term_one, ← neg_smul, show -(ħ⁻¹ * I * (ħ * I)) = 1 by
        rw [show ħ⁻¹ * I * (ħ * I) = I * I * (ħ⁻¹ * ħ) by ring, inv_mul_cancel₀ hħ, I_mul_I]; ring,
        one_smul]
    · rw [neg_inj]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      field_simp
      ring
  · have hab := star_eq ħ a b (M := m + 2) (by omega)
    have hba := star_eq ħ b a (M := m + 2) (by omega)
    simp only [term_swap _ a b, smul_smul] at hba
    rw [bakerBracket, hab, hba, ← Finset.sum_add_distrib]
    simp only [← add_smul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [term_zero, smul_add, Finset.smul_sum, smul_smul]
    norm_num
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    field_simp
    ring

end DisCoLean.HileyMoyal
