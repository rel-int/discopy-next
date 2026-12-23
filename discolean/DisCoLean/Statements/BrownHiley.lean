import DisCoLean.BrownHiley

/-! # What follows from the algebra in *Schrödinger revisited*

M. R. Brown and B. J. Hiley, *Schrödinger revisited: an algebraic approach*
([arXiv:quant-ph/0005026v5](https://arxiv.org/abs/quant-ph/0005026v5)), equation numbers of v5.
The left and right ideal equations imply the Liouville equation; the converse step of the paper
fails for a given lift and holds for a rank-one idempotent up to a complex scalar; the
Schrödinger equation in polar form is the quantum Hamilton-Jacobi equation with the quantum
potential and the continuity equation. -/

open DisCoLean.BrownHiley Complex

namespace DisCoLean.Statements.BrownHiley

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- (9) and (10) imply the Liouville equation (6) for `ρ = B ε C`. -/
theorem liouville {ε B C B' C' H : A} (h9 : I • (B' * ε) = H * B * ε)
    (h10 : -(I • (ε * C')) = ε * C * H) :
    I • (B' * ε * C + B * ε * C') = H * (B * ε * C) - B * ε * C * H :=
  liouville_of_ideals h9 h10

/-- The step from (6) to (9) fails for a given lift `B`, even with `C = B†` and `B† B = 1`. -/
theorem schrodinger_not_of_liouville :
    ¬ ∀ (B : ℝ → ℂ) (ε H : ℂ), IsIdempotentElem ε → ε ≠ 0 → star H = H → Differentiable ℝ B →
      (∀ t, star (B t) * B t = 1) →
      (∀ t, HasDerivAt (fun s => B s * ε * star (B s))
        (I⁻¹ * (H * (B t * ε * star (B t)) - B t * ε * star (B t) * H)) t) →
      ∀ t, I * deriv B t * ε = H * B t * ε :=
  schrodinger_of_liouville_false

open Matrix in
/-- For a rank-one idempotent `ε = e fᵀ` in `Mₙ(ℂ)` and invertible `B`, `C`, (6) gives (9) and (10)
for `H + λ`, with a complex scalar `λ`. -/
theorem schrodinger_of_liouville {n : Type*} [Fintype n] [DecidableEq n] (e f : n → ℂ)
    (hfe : f ⬝ᵥ e = 1) {B C B' C' H : Matrix n n ℂ} (hB : IsUnit B) (hC : IsUnit C)
    (hL : I • (B' * vecMulVec e f * C + B * vecMulVec e f * C') =
      H * (B * vecMulVec e f * C) - B * vecMulVec e f * C * H) :
    ∃ l : ℂ, I • (B' * vecMulVec e f) = (H + l • 1) * B * vecMulVec e f ∧
      -(I • (vecMulVec e f * C')) = vecMulVec e f * C * (H + l • 1) :=
  schrodinger_of_liouville_of_rankOne e f hfe hB hC hL

/-- (16) and (17) are equivalent to the density and phase equations (19) and (20). -/
theorem phase_equations {ε B C Bd Cd S' Sd' H : A} (hε : ε * ε = ε) (hB : Bd * B = 1)
    (hC : C * Cd = 1) :
    (-(S' * (B * ε * C)) + B * ε * C * Sd' = H * (B * ε * C) - B * ε * C * H ∧
      -(S' * (B * ε * C)) - B * ε * C * Sd' = H * (B * ε * C) + B * ε * C * H) ↔
    (-(S' * B * ε) = H * B * ε ∧ -(ε * C * Sd') = ε * C * H) :=
  phase_equations_iff hε hB hC

/-- The printed gauge transformation (26), together with (20), forces `V₀ ρ = 0`. -/
theorem gauge_as_printed {ρ S' Sd' H : A} (V₀ : ℂ) (h7 : -(S' * ρ) - ρ * Sd' = H * ρ + ρ * H)
    (printed : (-S' + V₀ • 1) * ρ - ρ * (Sd' + V₀ • 1) =
      (H * ρ + ρ * H) + (V₀ • 1 * ρ + ρ * (V₀ • 1))) : V₀ • ρ = 0 :=
  phase_equation_gauge_as_printed V₀ h7 printed

/-- The Schrödinger equation for `ψ = R e^{iS}` is the quantum Hamilton-Jacobi equation (22), in
its explicit `x` form (25), with the quantum potential `-a R''/R`, and the continuity equation
(23), where `R ≠ 0`. -/
theorem schrodinger_polar (a : ℝ) (V : ℝ → ℝ) (R S : ℝ → ℝ → ℝ) (t x : ℝ)
    (hRx : Differentiable ℝ (R t)) (hSx : Differentiable ℝ (S t))
    (hRxx : DifferentiableAt ℝ (deriv (R t)) x) (hSxx : DifferentiableAt ℝ (deriv (S t)) x)
    (hRt : DifferentiableAt ℝ (fun s => R s x) t) (hSt : DifferentiableAt ℝ (fun s => S s x) t)
    (hR : R t x ≠ 0) :
    I * deriv (fun s => polar R S s x) t =
        -a * deriv (deriv (polar R S t)) x + V x * polar R S t x ↔
      quantumHJ a V R S t x = 0 ∧ continuity a R S t x = 0 :=
  schrodinger_iff_polar a V R S t x hRx hSx hRxx hSxx hRt hSt hR

/-- Section 3.2: both representations of the oscillator give the zero-point energy `ω/2`. -/
theorem zero_point (m ω E : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    ((∀ t x, quantumHJ (1 / (2 * m)) (fun x => m * ω ^ 2 * x ^ 2 / 2)
      (fun _ x => Real.exp (-(m * ω / 2 * x ^ 2))) (fun t _ => -(E * t)) t x = 0) ↔ E = ω / 2) ∧
    ((∀ t p, quantumHJ (m * ω ^ 2 / 2) (fun p => p ^ 2 / (2 * m))
      (fun _ p => Real.exp (-(1 / (2 * m * ω) * p ^ 2))) (fun t _ => -(E * t)) t p = 0) ↔
      E = ω / 2) :=
  ⟨oscillator_ground_x m ω E hm, oscillator_ground_p m ω E hm hω⟩

/-- Section 6.1: the spreading Gaussian packet has quantum potential `1/(4mD) - x²/(8mD²)` and
solves the quantum Hamilton-Jacobi and continuity equations of the free particle. -/
theorem gaussian_packet (m σ t x : ℝ) (hm : 0 < m) (hσ : 0 < σ) :
    -(1 / (2 * m)) * deriv (deriv (packetR m σ t)) x / packetR m σ t x =
        1 / (4 * m * width m σ t) - x ^ 2 / (8 * m * width m σ t ^ 2) ∧
      quantumHJ (1 / (2 * m)) (fun _ => 0) (packetR m σ) (packetS m σ) t x = 0 ∧
      continuity (1 / (2 * m)) (packetR m σ) (packetS m σ) t x = 0 :=
  ⟨packet_potential m σ t x hm.ne' hσ, packet_solves m σ t x hm hσ⟩

end DisCoLean.Statements.BrownHiley
