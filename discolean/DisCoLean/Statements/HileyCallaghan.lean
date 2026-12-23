import DisCoLean.HileyCallaghan.PauliDynamics

/-! # The Clifford algebra approach to quantum mechanics

The main algebraic statements of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach
to quantum mechanics A: the Schrödinger and Pauli particles* (2010,
[arXiv:1011.4031](https://arxiv.org/abs/1011.4031)): the primitive idempotents and minimal left
ideals of `C(0,1)` and `C(3,0)`, the ideal of `C(3,0)` as the space of Pauli spinors, and the
Clifford density element as the density matrix; and of *B: the Dirac particle* (2010,
[arXiv:1011.4033](https://arxiv.org/abs/1011.4033)): the primitive idempotents of `C(1,3)` and of
`C(4,1)`, with `C(1,3) ≅ M₂(ℍ)` and `C(4,1) ≅ M₄(ℂ)`, the ideal as the space of Dirac spinors,
the bilinear invariants, and the formulas of B that are wrong as printed.
Then the dynamics: the starting equations of A are equivalent to the wave equation, which the
papers thus assume, and from it and the polar form the continuity and quantum Hamilton–Jacobi
equations follow, the quantum potential included; the momentum's sign as printed is refuted. For
the free Pauli particle of A section 5: the quantum Hamilton–Jacobi equation with its spin
potential, in the spin vector and in Euler angles, the torque and the spin equations, with
(5.18), (5.23) and (5.24) corrected. -/

open CliffordAlgebra Matrix DisCoLean.HileyCallaghan Quaternion

namespace DisCoLean.Statements.HileyCallaghan

/-- Section 3.1: `1` is the only primitive idempotent of `C(0,1)`. -/
theorem schrodinger_idempotent (x : Schrodinger.C01) : IsPrimitiveIdempotent x ↔ x = 1 :=
  Schrodinger.isPrimitiveIdempotent_iff x

/-- Section 3.1: the density element of `Φ_L = R (g₀ + g₁ e)` is the probability `ψ* ψ`. -/
theorem schrodinger_cde (R g₀ g₁ : ℝ) :
    CliffordAlgebraComplex.toComplex (Schrodinger.Φ R g₀ g₁ * Schrodinger.conj (Schrodinger.Φ R g₀ g₁)) =
      starRingEnd ℂ (R * (g₀ + g₁ * Complex.I)) * (R * (g₀ + g₁ * Complex.I)) :=
  Schrodinger.toComplex_cde R g₀ g₁

/-- Section 4.1: `ε = (1 + e₃)/2` is a primitive idempotent of `C(3,0)` generating a minimal left
ideal. -/
theorem pauli_idempotent : IsPrimitiveIdempotent Pauli.ε ∧
    IsMinimalLeftIdeal (Submodule.span Pauli.C30 {Pauli.ε}) :=
  ⟨Pauli.isPrimitiveIdempotent_ε, Pauli.isMinimalLeftIdeal_ε⟩

/-- Section 4.1: the minimal left ideal is the space of Pauli spinors, as modules. -/
theorem pauli_spinor : ∃ T : Submodule.span Pauli.C30 {Pauli.ε} ≃ₗ[ℝ] (Fin 2 → ℂ),
    (∀ Φ, T Φ = Pauli.col (Pauli.toMatrix Φ)) ∧
      ∀ (x : Pauli.C30) Φ, T (x • Φ) = Pauli.toMatrix x *ᵥ T Φ :=
  Pauli.spinor_equiv

/-- Sections 2.1 and 4.1, as printed: with Clifford conjugation the density element vanishes. -/
theorem pauli_cde_printed (Φ : Pauli.C30) (hΦ : Φ ∈ Submodule.span Pauli.C30 {Pauli.ε}) :
    Φ * conj Pauli.q Φ = 0 :=
  Pauli.mul_conj_eq_zero Φ hΦ

/-- (4.11), with reversion: the density element is the density matrix of the spinor, and the
expectation values of page 7 are complex traces against it. It is unnormalised unless the spinor
is a unit vector. -/
theorem pauli_cde (B Φ : Pauli.C30) (hΦ : Φ ∈ Submodule.span Pauli.C30 {Pauli.ε}) :
    Pauli.toMatrix (Φ * reverse Φ) =
        vecMulVec (Pauli.col (Pauli.toMatrix Φ)) (star (Pauli.col (Pauli.toMatrix Φ))) ∧
      trace (Pauli.toMatrix (B * (Φ * reverse Φ))) =
        star (Pauli.col (Pauli.toMatrix Φ)) ⬝ᵥ (Pauli.toMatrix B *ᵥ Pauli.col (Pauli.toMatrix Φ)) :=
  ⟨Pauli.toMatrix_cde Φ hΦ, Pauli.expectation B Φ hΦ⟩

/-- Paper B, section 3.2: the three idempotents of `C(1,3)` are primitive, and `ε₁` generates a
minimal left ideal. -/
theorem dirac_real_idempotents :
    (IsPrimitiveIdempotent Dirac.ε₁ ∧ IsPrimitiveIdempotent Dirac.ε₂ ∧
      IsPrimitiveIdempotent Dirac.ε₃) ∧ IsMinimalLeftIdeal (Submodule.span Dirac.C13 {Dirac.ε₁}) :=
  ⟨Dirac.isPrimitiveIdempotent_ε, Dirac.isMinimalLeftIdeal_ε₁⟩

/-- Paper B, sections 3.5 to 3.7: `ε_γ` is primitive in `C(4,1)`, and its minimal left ideal is the
space of Dirac spinors, as modules. -/
theorem dirac_spinor : IsPrimitiveIdempotent Dirac.εγ ∧
    IsMinimalLeftIdeal (Submodule.span Dirac.C41 {Dirac.εγ}) ∧
    ∃ T : Submodule.span Dirac.C41 {Dirac.εγ} ≃ₗ[ℝ] (Fin 4 → ℂ),
      (∀ Φ, T Φ = Dirac.col (Dirac.toDirac Φ)) ∧
        ∀ (x : Dirac.C41) Φ, T (x • Φ) = Dirac.toDirac x *ᵥ T Φ :=
  ⟨Dirac.isPrimitiveIdempotent_εγ, Dirac.isMinimalLeftIdeal_εγ, Dirac.spinor_equiv⟩

/-- Paper B, section 4.2: the bilinear invariants `Ω + Ω̂ γ₅ = φ_L φ_R` and `J = φ_L γ₀ φ_R`, with
the first of Takabayasi's identities, `J·J = ρ²`, with the sign corrected. -/
theorem dirac_invariants (a b c d f g h n : ℝ) :
    Dirac.φL a b c d f g h n * conj Dirac.q (Dirac.φL a b c d f g h n) =
      Dirac.Ω a b c d f g h n • 1 + Dirac.Ωh a b c d f g h n • Dirac.γ₅ ∧
    Dirac.φL a b c d f g h n * e Dirac.q 0 * conj Dirac.q (Dirac.φL a b c d f g h n) =
      ∑ ν, Dirac.J a b c d f g h n ν • e Dirac.q ν ∧
    Dirac.dot (Dirac.J a b c d f g h n) (Dirac.J a b c d f g h n) =
      Dirac.Ω a b c d f g h n ^ 2 + Dirac.Ωh a b c d f g h n ^ 2 :=
  ⟨Dirac.scalar .., Dirac.current .., (Dirac.fierz ..).1⟩

/-- Paper B, section 3.9, corrected: the Dirac adjoint gives `Φ̄ Φ = ψ̄ψ ε_γ`. -/
theorem dirac_adjoint (Φ : Dirac.C41) (hΦ : Φ ∈ Submodule.span Dirac.C41 {Dirac.εγ}) :
    Dirac.toDirac (Dirac.bar Φ * Φ) =
      (star (Dirac.col (Dirac.toDirac Φ)) ⬝ᵥ (Dirac.γ0D *ᵥ Dirac.col (Dirac.toDirac Φ))) •
        Matrix.single 0 0 1 :=
  Dirac.bar_mul Φ hΦ

/-- Paper B, section 3.2: `C(1,3)` is the algebra of `2 × 2` quaternion matrices. -/
theorem dirac_quaternion : ∃ T : Dirac.C13 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ], ⇑T = ⇑Dirac.toQuat :=
  ⟨Dirac.equivQuat, rfl⟩

/-- Paper B, sections 3.4 to 3.6: `C(4,1)` is the algebra of complex `4 × 4` matrices, by the
Dirac representation. -/
theorem dirac_complex : ∃ T : Dirac.C41 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ, ⇑T = ⇑Dirac.toDirac :=
  ⟨Dirac.equivDirac, rfl⟩

/-- Paper B, section 3.2, as printed: `(1 - γ₃)ε₁(1 + γ₃)/2` is not `ε₂`. -/
theorem dirac_ε₂_printed :
    (1 - e Dirac.q 3) * Dirac.ε₁ * ((1 / 2 : ℝ) • (1 + e Dirac.q 3)) ≠ Dirac.ε₂ :=
  Dirac.ε₂_printed.2

/-- Paper B, (3.5), as printed: `γ₅γ₁₂ = γ₀₁` fails, even on the ideal of `1 + γ₀`. -/
theorem dirac_γ₅_printed : Dirac.γ₅ * (e Dirac.q 1 * e Dirac.q 2) * (1 + e Dirac.q 0) ≠
    e Dirac.q 0 * e Dirac.q 1 * (1 + e Dirac.q 0) :=
  Dirac.γ₅_mul_printed

/-- Paper B, (3.12), as printed: the element is not `(1 + γ₀)φ_R`. -/
theorem dirac_ideal_printed : ¬ ∀ a b c d f g h n : ℝ,
    a • (1 + e Dirac.q 0) - b • (e Dirac.q 1 * e Dirac.q 2 + e Dirac.q 0 * (e Dirac.q 1 * e Dirac.q 2)) -
      c • (e Dirac.q 2 * e Dirac.q 3 - e Dirac.q 0 * (e Dirac.q 2 * e Dirac.q 3)) -
      d • (e Dirac.q 1 * e Dirac.q 3 - e Dirac.q 0 * (e Dirac.q 1 * e Dirac.q 3)) -
      f • (e Dirac.q 0 * e Dirac.q 1 - e Dirac.q 1) - g • (e Dirac.q 0 * e Dirac.q 2 - e Dirac.q 2) -
      h • (e Dirac.q 0 * e Dirac.q 3 - e Dirac.q 3) +
      n • (Dirac.γ₅ - e Dirac.q 1 * (e Dirac.q 2 * e Dirac.q 3)) =
        (1 + e Dirac.q 0) * conj Dirac.q (Dirac.φL a b c d f g h n) :=
  Dirac.minRI_printed

/-- Paper B, (3.9), as printed: with `γ₃₀` for `γ₀₃`, the third component of the spinor is
`-h + i n`, not the `h - i n` of (3.11). -/
theorem dirac_spinor_printed (a b c d f g h n : ℝ) :
    Dirac.col (Dirac.toDirac ((a • 1 - b • Dirac.i₅) * Dirac.εγ +
      (c • 1 - d • Dirac.i₅) * (Dirac.γ 2 * Dirac.γ 3) * Dirac.εγ +
      (h • 1 - n • Dirac.i₅) * (Dirac.γ 3 * Dirac.γ 0) * Dirac.εγ +
      (f • 1 + g • Dirac.i₅) * (Dirac.γ 0 * Dirac.γ 1) * Dirac.εγ)) =
      ![a - b * Complex.I, -d - c * Complex.I, -h + n * Complex.I, f + g * Complex.I] :=
  Dirac.col_Φγ_printed a b c d f g h n

/-- Paper B, section 4.2, as printed: the current fails at `d = h = 1`. -/
theorem dirac_current_printed : ¬ ∀ a b c d f g h n : ℝ,
    Dirac.φL a b c d f g h n * e Dirac.q 0 * conj Dirac.q (Dirac.φL a b c d f g h n) =
      ∑ ν, Dirac.Jprinted a b c d f g h n ν • e Dirac.q ν :=
  Dirac.current_printed

/-- Paper B, section 4.2, as printed: `J·J = -ρ²` and `Ĵ·Ĵ = ρ²` fail. -/
theorem dirac_fierz_printed :
    Dirac.dot (Dirac.J 1 0 0 0 0 0 0 0) (Dirac.J 1 0 0 0 0 0 0 0) ≠
      -(Dirac.Ω 1 0 0 0 0 0 0 0 ^ 2 + Dirac.Ωh 1 0 0 0 0 0 0 0 ^ 2) ∧
    Dirac.dot (Dirac.Jh 1 0 0 0 0 0 0 0) (Dirac.Jh 1 0 0 0 0 0 0 0) ≠
      Dirac.Ω 1 0 0 0 0 0 0 0 ^ 2 + Dirac.Ωh 1 0 0 0 0 0 0 0 ^ 2 :=
  Dirac.fierz_printed

/-- Paper B, footnote 3 and section 3.9, read literally: `Φ_R = (Φ̃_L)*` gives `Φ_R Φ_L = 0` at
`Φ_L = ε_γ`, where `ψ̄ψ = 1`. -/
theorem dirac_adjoint_printed : conj Dirac.q41 Dirac.εγ * Dirac.εγ = 0 :=
  Dirac.conj_printed.1

/-- Paper A, (2.10) and (2.11): the two defining dynamical equations are together the wave
equation `i ∂ₜΦ_L = H Φ_L` and its conjugate: the papers assume the Schrödinger equation in the
form of their starting equations. -/
theorem defining_equations {A : Type*} [Ring A] [Algebra ℝ A] (i ε : A) (w u : Aˣ)
    (hi : ∀ x, i * x = x * i) (a b h k : A) (ha : a * ε = a) (hh : h * ε = h) (hb : ε * b = b)
    (hk : ε * k = k) :
    (i * (a * (ε * u) + (w * ε) * b) = h * (ε * u) - (w * ε) * k ∧
      i * (a * (ε * u) - (w * ε) * b) = h * (ε * u) + (w * ε) * k) ↔
    (i * a = h ∧ i * b = -k) :=
  Dynamics.defining_iff i ε w u hi a b h k ha hh hb hk

variable {K : Type*} [CommRing K] [Algebra ℝ K]

/-- Paper A, (3.10): the Schrödinger equation gives the quantum Hamilton–Jacobi equation
`∂ₜS + (∇S)²/2m + Q + V = 0`, with the quantum potential `Q = -∇²R/2mR`. -/
theorem quantum_hamilton_jacobi {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K)
    (m : ℝ) (V a b R S c s Rinv : K) (hR : R * Rinv = 1) (hp : ∀ j, Dynamics.Polar (d j) a b R S c s)
    (hpt : Dynamics.Polar dt a b R S c s) (h1 : -dt b = Dynamics.ham d m V a)
    (h2 : dt a = Dynamics.ham d m V b) :
    dt S + (1 / (2 * m) : ℝ) • ∑ j, d j S ^ 2 + (-(1 / (2 * m) : ℝ) • Dynamics.lap d R * Rinv) +
      V = 0 :=
  Dynamics.hamilton_jacobi_Q dt d m V a b R S c s Rinv hR hp hpt h1 h2

/-- Paper A, (3.11): the Schrödinger equation gives the continuity equation
`∂ₜρ + ∇·(ρ∇S/m) = 0`. -/
theorem continuity {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V a b R S c s : K) (hp : ∀ j, Dynamics.Polar (d j) a b R S c s)
    (hsq : a ^ 2 + b ^ 2 = R ^ 2) (h1 : -dt b = Dynamics.ham d m V a)
    (h2 : dt a = Dynamics.ham d m V b) :
    dt (R ^ 2) + (1 / m : ℝ) • ∑ j, d j (R ^ 2 * d j S) = 0 :=
  Dynamics.liouville dt d m hm V a b R S c s hp hsq h1 h2

/-- Paper A, (2.7) and (3.6): with `∂^j = -∂ⱼ`, the momentum density is `-R² ∂ⱼS`, so
`P = -∇S`, not `∇S`. -/
theorem momentum_sign (D : Derivation ℝ K K) (a b R S c s : K) (hp : Dynamics.Polar D a b R S c s) :
    -Dynamics.ê * ((1 / 2 : ℝ) • (Dynamics.Φ (-D a) (-D b) * conj _ (Dynamics.Φ a b) -
      Dynamics.Φ a b * conj _ (Dynamics.Φ (-D a) (-D b)))) = (-(R ^ 2 * D S)) • 1 :=
  Dynamics.momentum D a b R S c s hp

/-- Paper A, section 3.1: the Schrödinger equation `e ∂ₜΦ = H Φ` in `C(0,1)` is the pair of real
equations `-∂ₜb = H a` and `∂ₜa = H b`. -/
theorem schrodinger_equation {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K)
    (m : ℝ) (V a b : K) :
    Dynamics.ê * Dynamics.Φ (dt a) (dt b) = Dynamics.Φ (Dynamics.ham d m V a) (Dynamics.ham d m V b) ↔
      -dt b = Dynamics.ham d m V a ∧ dt a = Dynamics.ham d m V b :=
  Dynamics.schrodinger_iff dt d m V a b

/-- Paper A, (2.8) and (3.8): the energy density is `-R² ∂ₜS`, so `E = -∂ₜS`. -/
theorem energy_sign (D : Derivation ℝ K K) (a b R S c s : K) (hp : Dynamics.Polar D a b R S c s) :
    Dynamics.ê * ((1 / 2 : ℝ) • (Dynamics.Φ (D a) (D b) * conj _ (Dynamics.Φ a b) -
      Dynamics.Φ a b * conj _ (Dynamics.Φ (D a) (D b)))) = (-(R ^ 2 * D S)) • 1 :=
  Dynamics.energy D a b R S c s hp

/-- Paper A, (3.12) as printed: `(∂Φ)Φ̃ + Φ(∂Φ̃)` is `∂(R²)`, the gradient of the density, not the
phase current `ρ ∂S`. -/
theorem schrodinger_current_printed (D : Derivation ℝ K K) (a b R S c s : K)
    (hp : Dynamics.Polar D a b R S c s) :
    Dynamics.Φ (D a) (D b) * conj _ (Dynamics.Φ a b) + Dynamics.Φ a b * conj _ (Dynamics.Φ (D a) (D b)) =
      (D (R ^ 2)) • 1 :=
  Dynamics.current_printed D a b R S c s hp

/-- Paper A, (4.17) against (4.18), and B section 4.3: the phase current of one component is
`i[(∂ψ)ψ* - (∂ψ*)ψ] = -2 R² ∂S`, so `ρ P_B = -(ρ₁∇S₁ + ρ₂∇S₂)`. -/
theorem phase_current (D : Derivation ℝ K K) (a b R S c s : K) (hp : Dynamics.Polar D a b R S c s) :
    Dynamics.ê * (Dynamics.Φ (D a) (D b) * conj _ (Dynamics.Φ a b) -
      conj _ (Dynamics.Φ (D a) (D b)) * Dynamics.Φ a b) = (-(2 * (R ^ 2 * D S))) • 1 :=
  Dynamics.phase_current D a b R S c s hp

/-- Paper A, (5.22): the Liouville equation of the free Pauli particle is the sum of those of its
two components. -/
theorem pauli_continuity {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V a₁ b₁ R₁ S₁ c₁ s₁ a₂ b₂ R₂ S₂ c₂ s₂ : K)
    (hp₁ : ∀ j, Dynamics.Polar (d j) a₁ b₁ R₁ S₁ c₁ s₁) (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = R₁ ^ 2)
    (hp₂ : ∀ j, Dynamics.Polar (d j) a₂ b₂ R₂ S₂ c₂ s₂) (hsq₂ : a₂ ^ 2 + b₂ ^ 2 = R₂ ^ 2)
    (h₁ : -dt b₁ = Dynamics.ham d m V a₁) (h₂ : dt a₁ = Dynamics.ham d m V b₁)
    (h₃ : -dt b₂ = Dynamics.ham d m V a₂) (h₄ : dt a₂ = Dynamics.ham d m V b₂) :
    dt (R₁ ^ 2 + R₂ ^ 2) + (1 / m : ℝ) • ∑ j, d j (R₁ ^ 2 * d j S₁ + R₂ ^ 2 * d j S₂) = 0 :=
  Dynamics.pauli_liouville dt d m hm V a₁ b₁ R₁ S₁ c₁ s₁ a₂ b₂ R₂ S₂ c₂ s₂ hp₁ hsq₁ hp₂ hsq₂ h₁ h₂ h₃ h₄

/-- Paper B, (5.1) to (5.4): from `i D Φ_L = m Φ_L` and `i Φ_R D = -m Φ_R` with `D² = □`, the sum
(5.3) and the difference (5.4) of the Klein–Gordon equations hold. -/
theorem klein_gordon {A : Type*} [Ring A] [Algebra ℝ A] (i D box ΦL ΦR : A) (m : ℝ)
    (hi : ∀ x, i * x = x * i) (hii : i * i = -1) (hD : D * D = box)
    (hL : i * (D * ΦL) = m • ΦL) (hR : i * (ΦR * D) = -(m • ΦR)) :
    (box * ΦL) * ΦR + ΦL * (ΦR * box) + (2 * m ^ 2) • (ΦL * ΦR) = 0 ∧
      ΦL * (ΦR * box) - (box * ΦL) * ΦR = 0 :=
  Dynamics.klein_gordon i D box ΦL ΦR m hi hii hD hL hR

/-- Paper B, (4.11): `φ_L ↔∂ γ₀₁₂ φ_R` is the vector with components `Dynamics.A`. -/
theorem dirac_tensor (D : Derivation ℝ K K) (a b c d f g h n : K) :
    Dynamics.φK (D a) (D b) (D c) (D d) (D f) (D g) (D h) (D n) *
        (e Dynamics.qK 0 * (e Dynamics.qK 1 * e Dynamics.qK 2)) * conj Dynamics.qK (Dynamics.φK a b c d f g h n) -
      Dynamics.φK a b c d f g h n * (e Dynamics.qK 0 * (e Dynamics.qK 1 * e Dynamics.qK 2)) *
        conj Dynamics.qK (Dynamics.φK (D a) (D b) (D c) (D d) (D f) (D g) (D h) (D n)) =
      ∑ i, Dynamics.A D a b c d f g h n i • e Dynamics.qK i :=
  Dynamics.tensor D a b c d f g h n

/-- Paper B, (4.11) as printed: the printed `A₀` is no constant multiple of the computed one. -/
theorem dirac_tensor_printed : ¬ ∃ k : ℝ, ∀ a b c d f g h n da db dc dd df dg dh dn : ℝ,
    -2 * ((a * db - b * da) + (c * dd - d * dc) - (f * dg - g * df) + (h * dn - n * dh)) =
      k * ((a * db - b * da) + (c * dd - d * dc) + (f * dg - g * df) + (h * dn - n * dh)) :=
  Dynamics.tensor_printed

/-- Paper B, (4.11) as printed: the printed `A₁, A₂, A₃` are `-1/2` times the computed ones. -/
theorem dirac_tensor_printed_spatial (D : Derivation ℝ K K) (a b c d f g h n : K) :
    Dynamics.A D a b c d f g h n 1 =
        -2 * -(Dynamics.lr D a g + Dynamics.lr D b f + Dynamics.lr D c h + Dynamics.lr D d n) ∧
      Dynamics.A D a b c d f g h n 2 =
        -2 * (Dynamics.lr D a f - Dynamics.lr D b g - Dynamics.lr D c n + Dynamics.lr D d h) ∧
      Dynamics.A D a b c d f g h n 3 =
        -2 * (Dynamics.lr D a n - Dynamics.lr D b h + Dynamics.lr D c f - Dynamics.lr D d g) :=
  Dynamics.tensor_printed_spatial D a b c d f g h n

/-- Paper A (2.9) and B section 5.1: the Dirac operators square to `∇²` and `□`. -/
theorem dirac_operator_sq {A : Type*} [Ring A] [Algebra ℝ A] {n : ℕ} (γ d : Fin n → A)
    (q : Fin n → ℝ) (hγ : ∀ i, γ i * γ i = algebraMap ℝ A (q i))
    (hanti : ∀ i j, i ≠ j → γ j * γ i = -(γ i * γ j)) (hd : ∀ i j, d i * d j = d j * d i)
    (hγd : ∀ i j, d j * γ i = γ i * d j) :
    (∑ i, γ i * d i) * (∑ i, γ i * d i) = ∑ i, q i • (d i * d i) :=
  Dynamics.dirac_sq γ d q hγ hanti hd hγd

open Dynamics in
/-- Paper A, (5.14): the free Pauli equation gives the Pauli quantum Hamilton–Jacobi equation
`E_B = P_B²/2m + Q₁ + Q₂ + V`, with `Q₁ = -∇²R/2mR` and `Q₂ = (∇s)²/2m`. -/
theorem pauli_quantum_hamilton_jacobi {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) (R Rinv ρinv : K)
    (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    -flux dt a b * ρinv =
      (1 / (2 * m) : ℝ) • ∑ j, (flux (d j) a b * ρinv) ^ 2 + Q₁ d m R Rinv + Q₂ d m a b ρinv +
        V :=
  Dynamics.pauli_qhj dt d m hm V a b h R Rinv ρinv hR2 hR hρ

open Dynamics in
/-- Paper A, (5.10): with `S = i s`, `{S²[2∇²ln ρ + (∇ln ρ)²] + S·∇²S}/2m` is `Q₁ + Q₂`. -/
theorem pauli_potential_510 {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (a b : Fin 2 → K)
    (R Rinv ρinv : K) (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    Q₁ d m R Rinv + Q₂ d m a b ρinv =
      (1 / (2 * m) : ℝ) • (-(∑ i, sv a b ρinv i ^ 2) *
          (2 * ∑ j, d j (d j (rho a b) * ρinv) + ∑ j, (d j (rho a b) * ρinv) ^ 2) -
        ∑ i, sv a b ρinv i * lap d (sv a b ρinv i)) :=
  Dynamics.q_printed_510 d m a b R Rinv ρinv hR2 hR hρ

open Dynamics in
/-- Paper A, (5.9), in our reading of its contractions: `(∇W·S)/m + W²/2m` is `Q₁ + Q₂`. -/
theorem pauli_potential_59 {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (a b : Fin 2 → K)
    (R Rinv ρinv : K) (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    Q₁ d m R Rinv + Q₂ d m a b ρinv =
      -((1 / m : ℝ) • ∑ j, ∑ i, sv a b ρinv i * d j (ρinv * d j (rho a b * sv a b ρinv i))) -
        (1 / (2 * m) : ℝ) • ∑ j, ∑ i, (ρinv * d j (rho a b * sv a b ρinv i)) ^ 2 :=
  Dynamics.q_printed_59 d m a b R Rinv ρinv hR2 hR hρ

open Dynamics in
/-- Paper A, (4.23) and (4.24): in Euler angles `ρ = R²` and `ρP = R²(∂χ + cos θ ∂φ)/2`. -/
theorem pauli_euler_density (D : Derivation ℝ K K) (R χ φ θ cθ sθ cα sα cβ sβ : K)
    (hθ : HalfAngle D θ cθ sθ) (hα : HalfAngle D (χ + φ) cα sα) (hβ : HalfAngle D (χ - φ) cβ sβ) :
    rho (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) = R ^ 2 ∧
      flux D (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) =
        R ^ 2 * (1 / 2 : ℝ) • (D χ + (cθ ^ 2 - sθ ^ 2) * D φ) :=
  Dynamics.euler_flux D R χ φ θ cθ sθ cα sα cβ sβ hθ hα hβ

open Dynamics in
/-- Paper A, (5.12): in Euler angles `(∂s)² = [(∂θ)² + sin²θ(∂φ)²]/4`. -/
theorem pauli_euler_spin (D : Derivation ℝ K K) (R Rinv χ φ θ cθ sθ cα sα cβ sβ : K) (hR : R * Rinv = 1)
    (hθ : HalfAngle D θ cθ sθ) (hα : HalfAngle D (χ + φ) cα sα) (hβ : HalfAngle D (χ - φ) cβ sβ) :
    ∑ i, D (sv (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) i) ^ 2 =
      (1 / 4 : ℝ) • (D θ ^ 2 + (2 * cθ * sθ) ^ 2 * D φ ^ 2) :=
  Dynamics.euler_spin D R Rinv χ φ θ cθ sθ cα sα cβ sβ hR hθ hα hβ

open Dynamics in
/-- Paper A, (5.13): the Pauli quantum Hamilton–Jacobi equation in Euler angles. -/
theorem pauli_quantum_hamilton_jacobi_euler {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V R Rinv χ φ θ cθ sθ cα sα cβ sβ : K) (hR : R * Rinv = 1)
    (hθ : HalfAngle dt θ cθ sθ) (hα : HalfAngle dt (χ + φ) cα sα) (hβ : HalfAngle dt (χ - φ) cβ sβ)
    (hθj : ∀ j, HalfAngle (d j) θ cθ sθ) (hαj : ∀ j, HalfAngle (d j) (χ + φ) cα sα)
    (hβj : ∀ j, HalfAngle (d j) (χ - φ) cβ sβ)
    (h : PauliEq dt d m V (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ)) :
    (1 / 2 : ℝ) • (dt χ + (cθ ^ 2 - sθ ^ 2) * dt φ) +
      (1 / (2 * m) : ℝ) • ∑ j, ((1 / 2 : ℝ) • (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ)) ^ 2 +
      Q₁ d m R Rinv + Q₂ d m (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) + V = 0 :=
  Dynamics.pauli_qhj_euler dt d m hm V R Rinv χ φ θ cθ sθ cα sα cβ sβ hR hθ hα hβ hθj hαj hβj h

open Dynamics in
/-- Paper A, (5.22), in the spinor components: `∂ₜρ = -∇·(ρP_B)/m`. This is `pauli_continuity`
without the polar form of each component, and so without `m ≠ 0`. -/
theorem pauli_density_continuity {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) :
    dt (rho a b) = -((1 / m : ℝ) • ∑ j, d j (flux (d j) a b)) :=
  Dynamics.density_continuity dt d m V a b h

open Dynamics in
/-- Paper A, (5.28), the spin equation: `(∂ₜ + P_B·∇/m)s = (s/m) × [∇²s + (∇ln ρ)·∇s]`. -/
theorem pauli_spin_equation {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) (ρinv : K) (hρ : rho a b * ρinv = 1)
    (i : Fin 3) :
    dt (sv a b ρinv i) + (1 / m : ℝ) • ∑ j, flux (d j) a b * ρinv * d j (sv a b ρinv i) =
      (1 / m : ℝ) • cross (sv a b ρinv) (fun k => lap d (sv a b ρinv k) +
        ∑ j, d j (rho a b) * ρinv * d j (sv a b ρinv k)) i :=
  Dynamics.spin_equation dt d m V a b h ρinv hρ i

open Dynamics in
/-- Paper A, (5.23), corrected in our componentwise reading: the printed right side has the
opposite sign. -/
theorem pauli_spin_balance {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) (ρinv : K)
    (hρ : rho a b * ρinv = 1) (i : Fin 3) :
    m • dt (rho a b * sv a b ρinv i) =
      -(rho a b * ∑ j, d j (flux (d j) a b * ρinv)) * sv a b ρinv i +
        rho a b * cross (sv a b ρinv) (fun k => ∑ j, d j (ρinv * d j (rho a b * sv a b ρinv k))) i -
        rho a b * ∑ j, flux (d j) a b * ρinv * (ρinv * d j (rho a b * sv a b ρinv i)) :=
  Dynamics.spin_balance dt d m hm V a b h ρinv hρ i

open Dynamics in
/-- Paper A, (5.24), corrected in our componentwise reading: `P·W = (P·∇ln ρ)S + (P·∇)S`, where
the printed `2P·W = (∇ln ρ)P·S + 2(P·∇)S` lacks a factor `2`. -/
theorem pauli_p_dot_w {n : ℕ} (d : Fin n → Derivation ℝ K K) (P : Fin n → K) (ρ ρinv : K)
    (hρ : ρ * ρinv = 1) (s : K) :
    ∑ j, P j * (ρinv * d j (ρ * s)) = (∑ j, P j * (d j ρ * ρinv)) * s + ∑ j, P j * d j s :=
  Dynamics.p_dot_w d P ρ ρinv hρ s

open Dynamics in
/-- Paper A, (5.17): `∂ₜP + ∇E = [∂ₜ(cos θ)∇φ - ∇(cos θ)∂ₜφ]/2`. -/
theorem pauli_torque_kinematic (dt D : Derivation ℝ K K) (χ φ κ : K) (hχ : dt (D χ) = D (dt χ))
    (hφ : dt (D φ) = D (dt φ)) :
    dt ((1 / 2 : ℝ) • (D χ + κ * D φ)) + D (-((1 / 2 : ℝ) • (dt χ + κ * dt φ))) =
      (1 / 2 : ℝ) • (dt κ * D φ - D κ * dt φ) :=
  Dynamics.torque_kinematic dt D χ φ κ hχ hφ

open Dynamics in
/-- Paper A, (5.18), corrected and derived from the free Pauli equation in Euler angles:
`dP/dt = -∇Q + T - P × (∇ × P)/m`, with the `T` of (5.17). -/
theorem pauli_torque_euler {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V R Rinv χ φ θ cθ sθ cα sα cβ sβ : K) (hR : R * Rinv = 1)
    (hθ : HalfAngle dt θ cθ sθ) (hα : HalfAngle dt (χ + φ) cα sα) (hβ : HalfAngle dt (χ - φ) cβ sβ)
    (hθj : ∀ j, HalfAngle (d j) θ cθ sθ) (hαj : ∀ j, HalfAngle (d j) (χ + φ) cα sα)
    (hβj : ∀ j, HalfAngle (d j) (χ - φ) cβ sβ)
    (h : PauliEq dt d m V (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ))
    (hχ : ∀ j, dt (d j χ) = d j (dt χ)) (hφ : ∀ j, dt (d j φ) = d j (dt φ)) (j : Fin n) :
    dt ((1 / 2 : ℝ) • (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ)) +
        (1 / m : ℝ) • ∑ k, (1 / 2 : ℝ) • (d k χ + (cθ ^ 2 - sθ ^ 2) * d k φ) *
          d k ((1 / 2 : ℝ) • (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ)) =
      -d j (Q₁ d m R Rinv + Q₂ d m (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) + V) +
        (1 / 2 : ℝ) • (dt (cθ ^ 2 - sθ ^ 2) * d j φ - d j (cθ ^ 2 - sθ ^ 2) * dt φ) +
        (1 / m : ℝ) • ∑ k, (1 / 2 : ℝ) • (d k χ + (cθ ^ 2 - sθ ^ 2) * d k φ) *
          (d k ((1 / 2 : ℝ) • (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ)) -
            d j ((1 / 2 : ℝ) • (d k χ + (cθ ^ 2 - sθ ^ 2) * d k φ))) :=
  Dynamics.torque_euler dt d m hm V R Rinv χ φ θ cθ sθ cα sα cβ sβ hR hθ hα hβ hθj hαj hβj h hχ hφ j

open Dynamics in
/-- Paper A, (5.18), corrected: `dP/dt = -∇Q + T - P × (∇ × P)/m`, where the paper prints `-T`
and no curl term. -/
theorem pauli_torque {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (P : Fin n → K) (E Q : K) (T : Fin n → K) (hT : ∀ j, dt (P j) + d j E = T j)
    (hE : E = (1 / (2 * m) : ℝ) • ∑ k, P k ^ 2 + Q) (j : Fin n) :
    dt (P j) + (1 / m : ℝ) • ∑ k, P k * d k (P j) =
      -d j Q + T j + (1 / m : ℝ) • ∑ k, P k * (d k (P j) - d j (P k)) :=
  Dynamics.torque dt d m P E Q T hT hE j

end DisCoLean.Statements.HileyCallaghan
