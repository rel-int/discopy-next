import DisCoLean.HileyCallaghan.Dirac

/-! # The Clifford algebra approach to quantum mechanics

The main algebraic statements of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach
to quantum mechanics A: the Schrödinger and Pauli particles* (2010,
[arXiv:1011.4031](https://arxiv.org/abs/1011.4031)): the primitive idempotents and minimal left
ideals of `C(0,1)` and `C(3,0)`, the ideal of `C(3,0)` as the space of Pauli spinors, and the
Clifford density element as the density matrix; and of *B: the Dirac particle* (2010,
[arXiv:1011.4033](https://arxiv.org/abs/1011.4033)): the primitive idempotents of `C(1,3)` and of
`C(4,1)`, with `C(1,3) ≅ M₂(ℍ)` and `C(4,1) ≅ M₄(ℂ)`, the ideal as the space of Dirac spinors,
the bilinear invariants, and the formulas of B that are wrong as printed. -/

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

end DisCoLean.Statements.HileyCallaghan
