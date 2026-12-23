import DisCoLean.Hiley.LightCone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-! # Hiley's Dirac connection, the Bohm equations and expectation values

Sections 6 and 7 of B. J. Hiley, *Process, distinction, groupoids and Clifford algebras* (2011,
[arXiv:1211.2107](https://arxiv.org/abs/1211.2107)):

- section 6.1, the square of the Dirac operator `D = Σ eⱼ ∂ⱼ`, for the Schrödinger, Pauli and Dirac
  algebras;
- section 6.2, the two dynamical equations of the Clifford density element, which in the
  Schrödinger algebra `C₀,₁ ≅ ℂ` become the conservation of probability and the quantum
  Hamilton-Jacobi equation, with the Bohm energy and momentum of section 7.5;
- section 7.1, reading the coefficients of an element off the trace;
- section 7.3, the spin vector of the Pauli algebra.

The Bohm equations are stated in one space dimension: the paper's `∇` and `∇²` become `∂ₓ` and
`∂ₓ²`, which is our restriction. `H Ψ_R` with `H` acting from the right is the conjugate of `H Ψ_L`,
since `H = p²/2m + V` is real. The Dirac operator is stated for elements `∂ⱼ` of any ring that
commute with each other and with the generators, which covers differential operators with constant
coefficients.
-/

open Complex Matrix ComplexConjugate Finset

namespace DisCoLean.Hiley

/-! ## Section 6.1: the Dirac operator -/

/-- `D² = Σ eⱼ² ∂ⱼ²` for `D = Σ eⱼ ∂ⱼ`: the Laplacian `∇²` for the Pauli algebra, where `eⱼ² = 1`, and
`-∇²` for the spatial generators of the Dirac algebra, where `γⱼ² = -1`. -/
theorem dirac_sq {A : Type*} [Ring A] [Algebra ℝ A] {n : ℕ} (e d : Fin n → A) (s : Fin n → ℝ)
    (he : ∀ i, e i * e i = algebraMap ℝ A (s i)) (hanti : ∀ i j, i ≠ j → e j * e i = -(e i * e j))
    (hd : ∀ i j, d i * d j = d j * d i) (hed : ∀ i j, d j * e i = e i * d j) :
    (∑ i, e i * d i) * (∑ i, e i * d i) = ∑ i, s i • (d i * d i) := by
  have reorder (i j) : e i * d i * (e j * d j) = e i * e j * (d i * d j) := by
    rw [mul_assoc, ← mul_assoc (d i), hed j i]; simp only [mul_assoc]
  simp only [Finset.sum_mul_sum, ← Finset.sum_product', reorder]
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag, Finset.sum_involution (s := Finset.offDiag _) fun p _ => p.swap]
  · simp [he, Algebra.smul_def]
  · rintro ⟨i, j⟩ h
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hd j i, ← add_mul, hanti i j (Finset.mem_offDiag.1 h).2.2, add_neg_cancel, zero_mul]
  · rintro ⟨i, j⟩ h _ hij
    exact (Finset.mem_offDiag.1 h).2.2 (congrArg Prod.snd hij)
  · simp +contextual [eq_comm]
  · simp

/-- The Schrödinger operator the paper prints, `D = e Σᵢ ∂ᵢ` with `e² = -1`, squares to
`-(∂₁ + ∂₂ + ∂₃)²`, which is not `±∇²`: in the polynomial ring of the symbols `∂ᵢ`, with `e = i`. -/
theorem schrodinger_operator :
    let D : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C I * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
    let Δ : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2
    D * D = -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ 2 ∧ D * D ≠ Δ ∧ D * D ≠ -Δ := by
  intro D Δ
  have hD : D * D = -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ 2 := by
    have : MvPolynomial.C I * MvPolynomial.C I = (-1 : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_mul, I_mul_I, map_neg, map_one]
    linear_combination (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ 2 * this
  refine ⟨hD, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrArg (MvPolynomial.eval ![1, 1, 0]) h
    rw [hD] at this
    simp [Δ] at this
    norm_num at this

/-! ## Section 6.2: the Schrödinger algebra -/

/-- Section 6.1: `C₀,₁ ≅ ℂ`, and with `Ψ_L = a + e b` and its Clifford conjugate `Ψ_R = a - e b`,
`Ψ_L Ψ_R = a² + b²`, the probability density. -/
theorem schrodinger_algebra (a b : ℝ) :
    Nonempty (CliffordAlgebra CliffordAlgebraComplex.Q ≃ₐ[ℝ] ℂ) ∧
    let ψ : CliffordAlgebra CliffordAlgebraComplex.Q :=
      algebraMap ℝ _ a + b • CliffordAlgebra.ι CliffordAlgebraComplex.Q 1
    CliffordAlgebra.involute ψ = algebraMap ℝ _ a - b • CliffordAlgebra.ι CliffordAlgebraComplex.Q 1 ∧
    ψ * CliffordAlgebra.involute ψ = algebraMap ℝ _ (a ^ 2 + b ^ 2) := by
  refine ⟨⟨CliffordAlgebraComplex.equiv⟩, ?_⟩
  intro ψ
  have inj : Function.Injective CliffordAlgebraComplex.toComplex :=
    Function.LeftInverse.injective CliffordAlgebraComplex.ofComplex_toComplex
  refine ⟨by simp [ψ, sub_eq_add_neg], inj ?_⟩
  simp only [ψ, map_mul, map_add, map_smul, AlgHom.commutes, CliffordAlgebra.involute_ι,
    map_neg, CliffordAlgebraComplex.toComplex_ι]
  apply Complex.ext <;> simp [sq] <;> ring

section Bohm

variable (m : ℝ) (R S V : ℝ → ℝ → ℝ)

/-- The wave `ψ(t, x) = R(t, x) e^{i S(t, x)}`. -/
noncomputable def wave (t x : ℝ) : ℂ := R t x * exp (S t x * I)

/-- The time derivative of a function of `(t, x)`. -/
noncomputable def dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → ℝ → E)
    (t x : ℝ) : E := deriv (fun t => f t x) t

/-- The space derivative of a function of `(t, x)`. -/
noncomputable def dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → ℝ → E)
    (t x : ℝ) : E := deriv (f t) x

/-- The Hamiltonian `H = p²/2m + V`, with `p = -i ∂ₓ`, applied to a function of `(t, x)`. -/
noncomputable def hamiltonian (ψ : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  -(1 / (2 * m) : ℂ) * dx (dx ψ) t x + V t x * ψ t x

/-- The quantum potential `Q = -∂ₓ²R / 2mR`. -/
noncomputable def quantumPotential (t x : ℝ) : ℝ := -dx (dx R) t x / (2 * m * R t x)

variable {R S}

/-- Smoothness enough for the equations: `R` and `S` are differentiable in `t`, and twice in `x`. -/
structure Smooth (R S : ℝ → ℝ → ℝ) : Prop where
  t_R : ∀ x, Differentiable ℝ (fun t => R t x)
  t_S : ∀ x, Differentiable ℝ (fun t => S t x)
  x_R : ∀ t, Differentiable ℝ (R t)
  x_S : ∀ t, Differentiable ℝ (S t)
  xx_R : ∀ t, Differentiable ℝ (deriv (R t))
  xx_S : ∀ t, Differentiable ℝ (deriv (S t))

theorem hasDerivAt_mul_exp {u : ℝ → ℂ} {f : ℝ → ℝ} {u' : ℂ} {f' y : ℝ} (hu : HasDerivAt u u' y)
    (hf : HasDerivAt f f' y) :
    HasDerivAt (fun y => u y * exp (f y * I)) ((u' + u y * f' * I) * exp (f y * I)) y := by
  have := hu.mul ((hf.ofReal_comp.mul_const I).cexp)
  convert this using 1; ring

theorem deriv_wave {r f : ℝ → ℝ} (hr : Differentiable ℝ r) (hf : Differentiable ℝ f) :
    deriv (fun y => (r y : ℂ) * exp (f y * I)) =
      fun y => (((deriv r y : ℝ) : ℂ) + r y * deriv f y * I) * exp (f y * I) :=
  funext fun y => (hasDerivAt_mul_exp (hr y).hasDerivAt.ofReal_comp (hf y).hasDerivAt).deriv

theorem deriv_deriv_wave {r f : ℝ → ℝ} (hr : Differentiable ℝ r) (hf : Differentiable ℝ f)
    (hr' : Differentiable ℝ (deriv r)) (hf' : Differentiable ℝ (deriv f)) (y : ℝ) :
    deriv (deriv (fun y => (r y : ℂ) * exp (f y * I))) y =
      ((deriv (deriv r) y - r y * deriv f y ^ 2 : ℝ) +
        (2 * deriv r y * deriv f y + r y * deriv (deriv f) y : ℝ) * I) * exp (f y * I) := by
  rw [deriv_wave hr hf]
  have hu := ((hr' y).hasDerivAt.ofReal_comp).add
    ((((hr y).hasDerivAt.ofReal_comp).mul (hf' y).hasDerivAt.ofReal_comp).mul_const I)
  have h2 := hasDerivAt_mul_exp hu (hf y).hasDerivAt
  simp only [Pi.add_apply, Pi.mul_apply] at h2
  rw [h2.deriv]
  push_cast
  linear_combination (r y * deriv f y ^ 2 * exp (f y * I)) * I_sq

theorem exp_mul_conj (f : ℝ) : exp (f * I) * conj (exp (f * I)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  simp

/-- Section 6.2: the first equation, `i ∂ₜρ̂ = (H Ψ_L) Ψ_R - Ψ_L (Ψ_R H)`, is the conservation of
probability `∂ₜP + ∂ₓ(P ∂ₓS / m) = 0` with `P = R²`. The mass is nonzero, so that Lean's `1 / 0 = 0`
plays no part. -/
theorem conservation (hs : Smooth R S) (_hm : m ≠ 0) (t x : ℝ) :
    I * (dt (wave R S) t x * conj (wave R S t x) + wave R S t x * conj (dt (wave R S) t x)) =
      hamiltonian m V (wave R S) t x * conj (wave R S t x) -
        wave R S t x * conj (hamiltonian m V (wave R S) t x) ↔
    dt (fun t x => R t x ^ 2) t x + dx (fun t x => R t x ^ 2 * dx S t x / m) t x = 0 := by
  have hE := exp_mul_conj (S t x)
  have ex : dx (wave R S) t x = (((dx R t x : ℝ) : ℂ) + R t x * dx S t x * I) * exp (S t x * I) := by
    simp only [dx]; rw [show wave R S t = fun y => (R t y : ℂ) * exp (S t y * I) from rfl,
      deriv_wave (hs.x_R t) (hs.x_S t)]
  have exx : dx (dx (wave R S)) t x =
      ((dx (dx R) t x - R t x * dx S t x ^ 2 : ℝ) +
        (2 * dx R t x * dx S t x + R t x * dx (dx S) t x : ℝ) * I) * exp (S t x * I) := by
    exact deriv_deriv_wave (hs.x_R t) (hs.x_S t) (hs.xx_R t) (hs.xx_S t) x
  have et : dt (wave R S) t x = (((dt R t x : ℝ) : ℂ) + R t x * dt S t x * I) * exp (S t x * I) := by
    simp only [dt]
    exact (hasDerivAt_mul_exp ((hs.t_R x) t).hasDerivAt.ofReal_comp ((hs.t_S x) t).hasDerivAt).deriv
  have rt : dt (fun t x => R t x ^ 2) t x = 2 * R t x * dt R t x := by
    change deriv ((fun t => R t x) ^ 2) t = 2 * R t x * deriv (fun t => R t x) t
    rw [(((hs.t_R x) t).hasDerivAt.pow 2).deriv]; simp <;> ring
  have rx : dx (fun t x => R t x ^ 2 * dx S t x / m) t x =
      (2 * R t x * dx R t x * dx S t x + R t x ^ 2 * dx (dx S) t x) / m := by
    change deriv (fun y => (R t ^ 2 * deriv (S t)) y / m) x =
      (2 * R t x * deriv (R t) x * deriv (S t) x + R t x ^ 2 * deriv (deriv (S t)) x) / m
    rw [(((((hs.x_R t) x).hasDerivAt.pow 2).mul ((hs.xx_S t) x).hasDerivAt).div_const m).deriv]
    simp <;> ring
  have key : I * (dt (wave R S) t x * conj (wave R S t x) + wave R S t x * conj (dt (wave R S) t x)) -
      (hamiltonian m V (wave R S) t x * conj (wave R S t x) -
        wave R S t x * conj (hamiltonian m V (wave R S) t x)) =
      I * ((dt (fun t x => R t x ^ 2) t x + dx (fun t x => R t x ^ 2 * dx S t x / m) t x : ℝ)) := by
    rw [rt, rx, hamiltonian, exx, et]
    simp only [wave, map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    push_cast
    linear_combination (I * (2 * R t x * dt R t x +
      (2 * R t x * dx R t x * dx S t x + R t x ^ 2 * dx (dx S) t x) / m : ℂ)) * hE
  rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right I_ne_zero, Complex.ofReal_eq_zero]

/-- Section 6.2: where `R ≠ 0`, the second equation,
`i [(∂ₜΨ_L) Ψ_R - Ψ_L (∂ₜΨ_R)] = (H Ψ_L) Ψ_R + Ψ_L (Ψ_R H)`, is the quantum Hamilton-Jacobi
equation `∂ₜS + (∂ₓS)²/2m + Q + V = 0`. -/
theorem hamilton_jacobi (hs : Smooth R S) (hm : m ≠ 0) {t x : ℝ} (hR : R t x ≠ 0) :
    I * (dt (wave R S) t x * conj (wave R S t x) - wave R S t x * conj (dt (wave R S) t x)) =
      hamiltonian m V (wave R S) t x * conj (wave R S t x) +
        wave R S t x * conj (hamiltonian m V (wave R S) t x) ↔
    dt S t x + dx S t x ^ 2 / (2 * m) + quantumPotential m R t x + V t x = 0 := by
  have hE := exp_mul_conj (S t x)
  have ex : dx (wave R S) t x = (((dx R t x : ℝ) : ℂ) + R t x * dx S t x * I) * exp (S t x * I) := by
    simp only [dx]; rw [show wave R S t = fun y => (R t y : ℂ) * exp (S t y * I) from rfl,
      deriv_wave (hs.x_R t) (hs.x_S t)]
  have exx : dx (dx (wave R S)) t x =
      ((dx (dx R) t x - R t x * dx S t x ^ 2 : ℝ) +
        (2 * dx R t x * dx S t x + R t x * dx (dx S) t x : ℝ) * I) * exp (S t x * I) := by
    exact deriv_deriv_wave (hs.x_R t) (hs.x_S t) (hs.xx_R t) (hs.xx_S t) x
  have et : dt (wave R S) t x = (((dt R t x : ℝ) : ℂ) + R t x * dt S t x * I) * exp (S t x * I) := by
    simp only [dt]
    exact (hasDerivAt_mul_exp ((hs.t_R x) t).hasDerivAt.ofReal_comp ((hs.t_S x) t).hasDerivAt).deriv
  have hreal : -2 * R t x ^ 2 * (dt S t x + dx S t x ^ 2 / (2 * m) + quantumPotential m R t x +
      V t x) = -2 * R t x ^ 2 * dt S t x - R t x ^ 2 * dx S t x ^ 2 / m +
        R t x * dx (dx R) t x / m - 2 * R t x ^ 2 * V t x := by
    simp only [quantumPotential]; field_simp; ring
  have key : I * (dt (wave R S) t x * conj (wave R S t x) - wave R S t x * conj (dt (wave R S) t x)) -
      (hamiltonian m V (wave R S) t x * conj (wave R S t x) +
        wave R S t x * conj (hamiltonian m V (wave R S) t x)) =
      ((-2 * R t x ^ 2 * (dt S t x + dx S t x ^ 2 / (2 * m) + quantumPotential m R t x +
        V t x) : ℝ) : ℂ) := by
    rw [hreal, hamiltonian, exx, et]
    simp only [wave, map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    push_cast
    linear_combination ((2 * I ^ 2 * R t x ^ 2 * dt S t x +
        R t x * (dx (dx R) t x - R t x * dx S t x ^ 2) / m - 2 * V t x * R t x ^ 2 : ℂ)) * hE +
      (2 * R t x ^ 2 * dt S t x : ℂ) * I_sq
  rw [← sub_eq_zero, key, Complex.ofReal_eq_zero, mul_eq_zero, or_iff_right]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)

/-- Section 7.5: the energy element `e ∂ₜ` has `2ρE = e[(∂ₜψ)ψ* - ψ(∂ₜψ*)]` with `ρ = R²`, which
gives the Bohm energy `E = -∂ₜS`, as printed. The momentum element `e ∂ₓ` gives in the same way
`P = -∂ₓS`, the opposite of the printed Bohm momentum `P = ∇S`; that one comes from `-e ∂ₓ`, the
momentum operator `-i ∂ₓ`. -/
theorem bohm_energy_momentum (hs : Smooth R S) (t x : ℝ) :
    I * (dt (wave R S) t x * conj (wave R S t x) - wave R S t x * conj (dt (wave R S) t x)) / 2 =
      (R t x ^ 2 * -dt S t x : ℝ) ∧
    I * (dx (wave R S) t x * conj (wave R S t x) - wave R S t x * conj (dx (wave R S) t x)) / 2 =
      (R t x ^ 2 * -dx S t x : ℝ) := by
  have hE := exp_mul_conj (S t x)
  have ex : dx (wave R S) t x = (((dx R t x : ℝ) : ℂ) + R t x * dx S t x * I) * exp (S t x * I) := by
    simp only [dx]; rw [show wave R S t = fun y => (R t y : ℂ) * exp (S t y * I) from rfl,
      deriv_wave (hs.x_R t) (hs.x_S t)]
  have exx : dx (dx (wave R S)) t x =
      ((dx (dx R) t x - R t x * dx S t x ^ 2 : ℝ) +
        (2 * dx R t x * dx S t x + R t x * dx (dx S) t x : ℝ) * I) * exp (S t x * I) := by
    exact deriv_deriv_wave (hs.x_R t) (hs.x_S t) (hs.xx_R t) (hs.xx_S t) x
  have et : dt (wave R S) t x = (((dt R t x : ℝ) : ℂ) + R t x * dt S t x * I) * exp (S t x * I) := by
    simp only [dt]
    exact (hasDerivAt_mul_exp ((hs.t_R x) t).hasDerivAt.ofReal_comp ((hs.t_S x) t).hasDerivAt).deriv
  constructor
  · rw [et]
    simp only [wave, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (R t x ^ 2 * dt S t x * I ^ 2 : ℂ) * hE + (R t x ^ 2 * dt S t x : ℂ) * I_sq
  · rw [ex]
    simp only [wave, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (R t x ^ 2 * dx S t x * I ^ 2 : ℂ) * hE + (R t x ^ 2 * dx S t x : ℂ) * I_sq

end Bohm

/-! ## Section 7.1: coefficients by the trace -/

/-- Section 7.1 reads the coefficient of a generator `e` off `tr (B e) / 4`, with `tr 1 = 4`. On
`B = b e` this gives `e² b`: the printed `bⁱ = tr (B eᵢ)/4` holds only for generators of square `1`,
so the five printed rules for the Dirac algebra, which multiply by the same basis element, hold
together only with every `e_μ² = 1`, the signature of `C₄,₀`, not of `C₁,₃` or `C₃,₁`. Multiplying by
the reciprocal basis element `e_μ⁻¹` instead repairs them for every signature. -/
theorem trace_coefficient {A : Type*} [Ring A] [Algebra ℝ A] (tr : A →ₗ[ℝ] ℝ) (h1 : tr 1 = 4)
    (e : A) (s b : ℝ) (he : e * e = algebraMap ℝ A s) : tr ((b • e) * e) / 4 = s * b := by
  rw [smul_mul_assoc, he, Algebra.algebraMap_eq_smul_one, smul_smul, map_smul, h1, smul_eq_mul]
  ring

/-! ## Section 7.3: the spin vector -/

/-- The trivector `e₁₂₃ = σ₁ σ₂ σ₃`, which is `i`. -/
def e123 : Matrix (Fin 2) (Fin 2) ℂ := σ₁ * σ₂ * σ₃

/-- The idempotent `ε = (1 + e₃)/2`. -/
noncomputable def idemZ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σ₃)

/-- One element `ψ_L` with `ψ_L ε` equal to the `Ψ_L` of equation (PLI),
`(a + e₁₂₃ d) + (c + e₁₂₃ b) e₁`, read off its two terms. -/
def spinorPLI (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((a : ℂ) • 1 + (d : ℂ) • e123) + ((c : ℂ) • 1 + (b : ℂ) • e123) * σ₁

/-- The even element `a + d e₁₂ + c e₁₃ + b e₂₃` with the same `Ψ_L = ψ_L ε`. -/
def spinorEven (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a : ℂ) • 1 + (d : ℂ) • (σ₁ * σ₂) + (c : ℂ) • (σ₁ * σ₃) + (b : ℂ) • (σ₂ * σ₃)

/-- The spin vector of equation (spin), with `ψ₁ = a + i d` and `ψ₂ = c + i b` from (PLIWave). -/
def spinVector (ψ₁ ψ₂ : ℂ) : Fin 3 → ℝ :=
  ![(ψ₁ * conj ψ₂ + ψ₂ * conj ψ₁).re, (I * (ψ₁ * conj ψ₂ - ψ₂ * conj ψ₁)).re,
    normSq ψ₁ - normSq ψ₂]

/-- Both elements give the `Ψ_L` of equation (PLI), `ψ_L ε`. -/
theorem spinor_ideal (a b c d : ℝ) :
    spinorPLI a b c d * idemZ = spinorEven a b c d * idemZ ∧
    spinorPLI a b c d * idemZ = ((a : ℂ) • 1 + (d : ℂ) • e123) * idemZ +
      ((c : ℂ) • 1 + (b : ℂ) • e123) * ((1 / 2 : ℂ) • (σ₁ + σ₁ * σ₃)) := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinorPLI, spinorEven, idemZ, e123, pauli3, spinVector, σ₁, σ₂, σ₃, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, normSq_apply] <;>
      first | (left; norm_num) | (apply Complex.ext <;> simp <;> ring))

/-- Section 7.3: with the even `ψ_L`, `ρS = ψ_L e₃ ψ̃_L` is the printed spin vector. -/
theorem spin_even (a b c d : ℝ) :
    spinorEven a b c d * σ₃ * (spinorEven a b c d)ᴴ =
      pauli3 (spinVector (a + d * I) (c + b * I)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinorPLI, spinorEven, idemZ, e123, pauli3, spinVector, σ₁, σ₂, σ₃, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, normSq_apply] <;>
      apply Complex.ext <;> simp <;> ring

/-- `ρS = ψ_L e₃ ψ_R` depends on `ψ_L`, not only on `Ψ_L`. Equation (PLI) fixes `Ψ_L` and not
`ψ_L`, so this neither refutes nor reads the paper: it shows that the lift `spinorPLI`, unlike the
even lift `spinorEven`, misses the printed spin vector. For `ψ₁ = ψ₂ = 1` it gives `0` with the
reversion and `2e₃ + 2e₁₃` with the Clifford conjugate, while the printed spin vector is `2e₁`. -/
theorem spin_PLI :
    spinorPLI 1 0 1 0 * σ₃ * (spinorPLI 1 0 1 0)ᴴ = 0 ∧
    spinorPLI 1 0 1 0 * σ₃ * (spinorPLI 1 0 1 0).adjugate = (2 : ℂ) • σ₃ + (2 : ℂ) • (σ₁ * σ₃) ∧
    pauli3 (spinVector 1 1) = (2 : ℂ) • σ₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinorPLI, spinorEven, idemZ, e123, pauli3, spinVector, σ₁, σ₂, σ₃, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, normSq_apply] <;>
      first | (left; norm_num) | (apply Complex.ext <;> simp <;> ring))

end DisCoLean.Hiley
