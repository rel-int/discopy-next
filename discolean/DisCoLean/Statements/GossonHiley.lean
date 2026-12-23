import DisCoLean.GossonHiley

/-! # Hamilton's equations and Schrödinger's equation

M. A. de Gosson and B. J. Hiley, *Imprints of the quantum world in classical mechanics*
([arXiv:1001.4632v2](https://arxiv.org/abs/1001.4632v2)). For quadratic Hamiltonians the
Weyl quantisation lifts Hamilton's equations to Heisenberg's exactly; beyond them it is not a
Lie algebra map, and the correspondence of Theorem 7 between flows and unitary groups is not
well defined. -/

open DisCoLean.GossonHiley Matrix Complex

namespace DisCoLean.Statements.GossonHiley

section Quadratic

variable {ι K A : Type*} [Fintype ι] [CommRing K] [Ring A] [Algebra K A]
variable {z : ι → A} {c : K} {ω : Matrix ι ι K}

/-- Section 2.1: for a quadratic Hamiltonian, Heisenberg's equation is Hamilton's equation
`ż = ω M z`. -/
theorem heisenberg_hamilton (hz : CCR z c ω) {M : Matrix ι ι K} (hM : Mᵀ = M) (k : ι) :
    z k * quad z M - quad z M * z k = (2 * c) • ∑ l, (ω * M) k l • z l :=
  DisCoLean.GossonHiley.quad_comm hz hM k

/-- Section 2.1: on quadratic forms the Weyl quantisation is a Lie algebra map, the
infinitesimal metaplectic representation. -/
theorem metaplectic_algebra (hz : CCR z c ω) (hω : ωᵀ = -ω) {M : Matrix ι ι K} (hM : Mᵀ = M)
    (N : Matrix ι ι K) :
    quad z M * quad z N - quad z N * quad z M = (2 * c) • quad z (M * ω * N - N * ω * M) :=
  DisCoLean.GossonHiley.quad_comm_quad hz hω hM N

/-- The Poisson bracket of quadratic forms is the quadratic form `2 zᵀ(MωN - NωM)z`. -/
theorem poisson_quadratic [DecidableEq ι] (hω : ωᵀ = -ω) {M N : Matrix ι ι K} (hM : Mᵀ = M)
    (hN : Nᵀ = N) :
    poisson ω (quadPoly M) (quadPoly N) = 2 • quadPoly (M * ω * N - N * ω * M) :=
  DisCoLean.GossonHiley.poisson_quadratic hω hM hN

end Quadratic

section Schrodinger

open Polynomial

/-- Position and momentum on `ℂ[x]` satisfy `[x, p] = iħ`. -/
theorem ccr (ħ : ℝ) : xop * pop ħ - pop ħ * xop = (I * ħ) • 1 :=
  DisCoLean.GossonHiley.ccr ħ

/-- Beyond quadratics: `[x̂³, p̂³] = iħ W({x³, p³}) - (3/2) iħ³`. -/
theorem weyl_cubic (ħ : ℝ) :
    xop ^ 3 * pop ħ ^ 3 - pop ħ ^ 3 * xop ^ 3 =
      (I * ħ) • ((9 : ℂ) • weylX2P2 ħ) - (3 / 2 * I * ħ ^ 3 : ℂ) • 1 :=
  DisCoLean.GossonHiley.weyl_cubic ħ

/-- Beyond quadratics the Weyl quantisation is not a Lie algebra map. -/
theorem weyl_not_lie (ħ : ℝ) (hħ : ħ ≠ 0) :
    xop ^ 3 * pop ħ ^ 3 - pop ħ ^ 3 * xop ^ 3 ≠ (I * ħ) • ((9 : ℂ) • weylX2P2 ħ) :=
  DisCoLean.GossonHiley.weyl_cubic_ne ħ hħ

end Schrodinger

section Hamilton

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- Proposition 1 (p. 9): Hamilton's equations are covariant under symplectic matrices. -/
theorem symplectic_covariance {s : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hs : s ∈ symplecticGroup l ℝ)
    {H : ℝ → (l ⊕ l → ℝ) → ℝ} (hH : ∀ t, Differentiable ℝ (H t)) (z : ℝ → l ⊕ l → ℝ) :
    IsHamiltonCurve H z ↔
      IsHamiltonCurve (fun t w => H t (s⁻¹ *ᵥ w)) (fun t => s *ᵥ z t) :=
  DisCoLean.GossonHiley.symplectic_covariance hs hH z

/-- Equation (10): the solutions of the variational equation are symplectic. -/
theorem variational_symplectic (S Hs : ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hHs : ∀ t, (Hs t)ᵀ = Hs t)
    (hS : ∀ t i j, HasDerivAt (fun s => S s i j) ((-(J l ℝ) * Hs t * S t) i j) t) (h0 : S 0 = 1) :
    ∀ t, S t ∈ symplecticGroup l ℝ :=
  DisCoLean.GossonHiley.variational_symplectic S Hs hHs hS h0

/-- Adding a function of time to `H` changes no solution of Hamilton's equations. -/
theorem hamilton_add_const (H : ℝ → (l ⊕ l → ℝ) → ℝ) (c : ℝ → ℝ) (z : ℝ → l ⊕ l → ℝ) :
    IsHamiltonCurve H z ↔ IsHamiltonCurve (fun t w => H t w + c t) z :=
  DisCoLean.GossonHiley.hamilton_add_const H c z

end Hamilton

/-- Theorem 7 is not well defined on flows: `H = 0` and `H = 1` have the same flow and different
unitary groups. -/
theorem theorem_7_not_well_defined {l : Type*} [Fintype l] [DecidableEq l] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] (ħ : ℝ) (hħ : ħ ≠ 0) :
    let U : ℝ → E →L[ℂ] E := fun t => exp (-(I * t / ħ)) • ContinuousLinearMap.id ℂ E
    (∀ z : ℝ → l ⊕ l → ℝ,
      IsHamiltonCurve (fun _ _ => (0 : ℝ)) z ↔ IsHamiltonCurve (fun _ _ => (1 : ℝ)) z) ∧
    (∀ s t, U (s + t) = U s * U t) ∧ U 0 = 1 ∧ (∀ t v, ‖U t v‖ = ‖v‖) ∧
    (∀ t, HasDerivAt U ((I * ħ)⁻¹ • ((1 : E →L[ℂ] E) * U t)) t) ∧
    (∀ t, HasDerivAt (fun _ : ℝ => (1 : E →L[ℂ] E)) ((I * ħ)⁻¹ • ((0 : E →L[ℂ] E) * 1)) t) ∧
    U (Real.pi * ħ) ≠ 1 :=
  DisCoLean.GossonHiley.flow_not_determines_group ħ hħ

/-- Section 5.2: `sign`, the Weyl symbol the paper's surjectivity would need for the bounded
generator `sign x̂`, is not differentiable at `0`; that identification is not proved here. -/
theorem sign_not_differentiable : ¬ DifferentiableAt ℝ (fun x : ℝ => (SignType.sign x : ℝ)) 0 :=
  DisCoLean.GossonHiley.sign_not_differentiable

/-- Section 5.3, Lemma 8 (p. 22): separation of variables in the extended Schrödinger equation. -/
theorem extended_schrodinger {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Hop : E →ₗ[ℂ] E) (ψ : ℝ → E) (ψ' : E) (t t' ε ħ : ℝ) (hħ : ħ ≠ 0)
    (hψ : HasDerivAt ψ ψ' t) :
    (I * ħ) • deriv (fun s' : ℝ => exp (I * ε * (t - s') / ħ) • ψ t) t' =
        Hop (exp (I * ε * (t - t') / ħ) • ψ t) -
          (I * ħ) • deriv (fun s : ℝ => exp (I * ε * (s - t') / ħ) • ψ s) t ↔
      (I * ħ) • ψ' = Hop (ψ t) :=
  DisCoLean.GossonHiley.extended_schrodinger Hop ψ ψ' t t' ε ħ hħ hψ

/-- Position and momentum with `[x, p] = c ≠ 0` cannot lie in a normed algebra (Wintner,
Wielandt). -/
theorem no_bounded_ccr {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]
    (x p : A) (c : ℂ) (hc : c ≠ 0) : x * p - p * x ≠ c • 1 :=
  DisCoLean.GossonHiley.no_bounded_ccr x p c hc

section Uniqueness

open MvPolynomial

/-- The analogue of Theorem 5, uniqueness, for polynomial symbols and the free flow. -/
theorem weyl_unique {A : Type*} [Ring A] [Algebra ℂ A] (x q : A) (c : ℂ) (hc : c ≠ 0)
    (M M' : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] A)
    (hM : ∀ k, M (X 0 ^ k) = x ^ k) (hM' : ∀ k, M' (X 0 ^ k) = x ^ k)
    (cov : ∀ a, c • M (poisson₂ (C (1 / 2) * X 1 ^ 2) a) = q * M a - M a * q)
    (cov' : ∀ a, c • M' (poisson₂ (C (1 / 2) * X 1 ^ 2) a) = q * M' a - M' a * q) :
    M = M' :=
  DisCoLean.GossonHiley.weyl_unique x q c hc M M' hM hM' cov cov'

/-- The analogue of Theorem 5, existence: the Weyl quantisation is covariant under the free flow. -/
theorem weyl_covariant {A : Type*} [Ring A] [Algebra ℂ A] (x p : A) (c : ℂ)
    (h : x * p - p * x = c • 1) :
    (∀ k, weyl x p (X 0 ^ k) = x ^ k) ∧
      ∀ a, c • weyl x p (poisson₂ (C (1 / 2) * X 1 ^ 2) a) =
        (1 / 2 : ℂ) • (p * p) * weyl x p a - weyl x p a * ((1 / 2 : ℂ) • (p * p)) :=
  DisCoLean.GossonHiley.weyl_covariant x p c h

end Uniqueness

end DisCoLean.Statements.GossonHiley
