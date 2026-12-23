import DisCoLean.HileyCallaghan.Pauli

/-! # The Clifford algebra approach to quantum mechanics

The main algebraic statements of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach
to quantum mechanics A: the Schrödinger and Pauli particles* (2010,
[arXiv:1011.4031](https://arxiv.org/abs/1011.4031)): the primitive idempotents and minimal left
ideals of `C(0,1)` and `C(3,0)`, the ideal of `C(3,0)` as the space of Pauli spinors, and the
Clifford density element as the density matrix. -/

open CliffordAlgebra Matrix DisCoLean.HileyCallaghan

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

end DisCoLean.Statements.HileyCallaghan
