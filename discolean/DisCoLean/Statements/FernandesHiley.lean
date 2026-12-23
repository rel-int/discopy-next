import DisCoLean.FernandesHiley

/-! # The metaplectic group, the symplectic spinor and the Gouy phase

M. Fernandes and B. J. Hiley, *The metaplectic group, the symplectic spinor and the Gouy phase*
([arXiv:1304.7347](https://arxiv.org/abs/1304.7347)). What holds of the symplectic Lie algebra,
the extended Heisenberg algebra, the boson operators and the double cover of the rotations of
phase space, and where the paper's printed formulas fail. -/

open DisCoLean.FernandesHiley Matrix Complex

namespace DisCoLean.Statements.FernandesHiley

section SL2

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Section 3.2: with `[Q, P] = c`, the quadratic elements `Q²/2`, `P²/2` and `(PQ + QP)/2` satisfy
the brackets of `sp(2)` scaled by `c`. -/
theorem sp2 (Q P : A) (c : ℂ) (h : Q * P - P * Q = c • 1) :
    let X := (1 / 2 : ℂ) • (Q * Q)
    let Y := (1 / 2 : ℂ) • (P * P)
    let H := (1 / 2 : ℂ) • (P * Q + Q * P)
    X * Y - Y * X = c • H ∧ H * X - X * H = (-2 * c) • X ∧ H * Y - Y * H = (2 * c) • Y :=
  DisCoLean.FernandesHiley.sp2_relations Q P c h

/-- Section 3.2: the brackets the paper prints hold for no `c` in the Schrödinger representation. -/
theorem sp2_as_printed (c : ℂ) :
    let Q : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X
    let P : Module.End ℂ (Polynomial ℂ) := (-c) • Polynomial.derivative
    let X := (1 / 2 : ℂ) • (Q * Q)
    let Y := (1 / 2 : ℂ) • (P * P)
    let H := (1 / 2 : ℂ) • (P * Q + Q * P)
    Q * P - P * Q = c • 1 ∧
      ¬ (X * Y - Y * X = H ∧ H * X - X * H = (2 : ℂ) • X ∧ H * Y - Y * H = (-2 : ℂ) • Y) :=
  DisCoLean.FernandesHiley.sp2_as_printed_false c

end SL2

section Dec

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- Section 3.2, corrected: a symplectic `(A B; C D)` with `D` invertible is
`(I, BD⁻¹; 0, I) (D⁻ᵀ, 0; 0, D) (I, 0; D⁻¹C, I)`. -/
theorem decomposition {A B C D : Matrix r r ℝ} (hS : fromBlocks A B C D ∈ symplecticGroup r ℝ)
    (hD : IsUnit D) :
    fromBlocks A B C D =
      fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks (D⁻¹)ᵀ 0 0 D * fromBlocks 1 0 (D⁻¹ * C) 1 :=
  DisCoLean.FernandesHiley.decomposition hS hD

/-- Section 3.2: the paper's decomposition holds for `2 × 2` matrices. -/
theorem decomposition_two {A B C D : Matrix (Fin 1) (Fin 1) ℝ}
    (hS : fromBlocks A B C D ∈ symplecticGroup (Fin 1) ℝ) (hD : IsUnit D) :
    fromBlocks A B C D =
      fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks D⁻¹ 0 0 D * fromBlocks 1 0 (C * D⁻¹) 1 :=
  DisCoLean.FernandesHiley.decomposition_two hS hD

/-- Section 3.2: the paper's decomposition fails for `4 × 4` matrices. -/
theorem decomposition_as_printed :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ, fromBlocks A B C D ∈ symplecticGroup (Fin 2) ℝ ∧
      IsUnit D ∧
      fromBlocks A B C D ≠
        fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks D⁻¹ 0 0 D * fromBlocks 1 0 (C * D⁻¹) 1 :=
  DisCoLean.FernandesHiley.decomposition_as_printed_false

end Dec

section Ext

variable {A : Type*} [Ring A] {Q D E : A}

/-- Section 5.2, (28): in the extended Heisenberg algebra the `Q^m E D^n` multiply as matrix units,
with a factor `n!`. -/
theorem matrix_units (h : IsExtended Q D E) (m n i j : ℕ) :
    (Q ^ m * E * D ^ n) * (Q ^ i * E * D ^ j) =
      if n = i then (n.factorial : A) * (Q ^ m * E * D ^ j) else 0 :=
  DisCoLean.FernandesHiley.unit_mul h m n i j

/-- Section 5.2: the rule (29) the paper prints, which reverses the multiplication, fails. -/
theorem matrix_units_as_printed :
    let Q : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X
    let D : Module.End ℂ (Polynomial ℂ) := Polynomial.derivative
    let E := evalZero
    (Q ^ 0 * E * D ^ 1) * (Q ^ 1 * E * D ^ 0) ≠ Q ^ 1 * E * D ^ 1 :=
  DisCoLean.FernandesHiley.unit_mul_as_printed_false

/-- Section 4: the extension by `E` is consistent, in the Schrödinger representation on `ℂ[x]`. -/
theorem extension_consistent :
    IsExtended (LinearMap.mulLeft ℂ Polynomial.X : Module.End ℂ (Polynomial ℂ))
      Polynomial.derivative evalZero ∧ evalZero ≠ 0 :=
  DisCoLean.FernandesHiley.schrodinger_ext

end Ext

/-- Section 5.3, (32)–(33): the boson operators satisfy `[a, a†] = 1`, and the Weyl oscillator is
`a† a + ½`. -/
theorem boson {A : Type*} [Ring A] [Algebra ℂ A] (Q D : A) (h : D * Q - Q * D = 1) :
    let a := ((Real.sqrt 2 : ℂ)⁻¹) • (Q + D)
    let ad := ((Real.sqrt 2 : ℂ)⁻¹) • (Q - D)
    let P := (-I) • D
    a * ad - ad * a = 1 ∧ (1 / 2 : ℂ) • (Q * Q + P * P) = ad * a + (1 / 2 : ℂ) • 1 :=
  DisCoLean.FernandesHiley.boson Q D h

/-- Section 6.1, (42)–(43): the lens system is the symplectic `S = (0 f; -1/f 0)` with `S² = -1`. -/
theorem lens (f : ℝ) (hf : f ≠ 0) :
    !![1, f; 0, 1] * !![1, 0; -1 / f, 1] * !![1, f; 0, 1] = !![0, f; -1 / f, 0] ∧
      (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = -1 ∧
      (!![0, f; -1 / f, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = 1 :=
  DisCoLean.FernandesHiley.lens f hf

open Polynomial in
/-- Section 6, in a Fock model: the lift of the rotation by `θ` covers it. -/
theorem rotation_cover (θ : ℝ) :
    rotate θ * derivative = exp (I * θ) • (derivative * rotate θ) ∧
      rotate θ * LinearMap.mulLeft ℂ X = exp (-(I * θ)) • (LinearMap.mulLeft ℂ X * rotate θ) :=
  DisCoLean.FernandesHiley.rotate_cover θ

open Polynomial in
/-- Section 6.4, in the Fock model: the lift of the rotation by `2π` is `-1`. -/
theorem rotation_two_pi : rotate (2 * Real.pi) = -1 :=
  DisCoLean.FernandesHiley.rotate_two_pi

open Polynomial in
/-- Section 6.1, in the Fock model: the half turn lifts to `-i` on even states and `i` on odd ones,
the Gouy phase `π/2`. The paper's `E` matches the even states, and `Q E` the odd ones, only by
parity. -/
theorem gouy_phase (n : ℕ) : rotate Real.pi (X ^ n) = (-I * (-1) ^ n) • X ^ n :=
  DisCoLean.FernandesHiley.rotate_pi n

open Polynomial in
/-- The rephased family `e^{-iθN}` implements the same rotations and is `1` at `2π`. -/
theorem rotation_normal_order :
    (∀ θ : ℝ, exp (I * θ / 2) • rotate θ * derivative =
      exp (I * θ) • (derivative * (exp (I * θ / 2) • rotate θ)) ∧
      exp (I * θ / 2) • rotate θ * LinearMap.mulLeft ℂ X =
        exp (-(I * θ)) • (LinearMap.mulLeft ℂ X * (exp (I * θ / 2) • rotate θ))) ∧
      exp (I * (2 * Real.pi : ℝ) / 2) • rotate (2 * Real.pi) = 1 :=
  DisCoLean.FernandesHiley.rotate_normal_two_pi

/-- Section 2.2, (1)–(2): the Clifford relation as printed forces `Q(eᵢ)` to vanish in the
algebra. -/
theorem clifford_as_printed {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (q : QuadraticForm R M) (v : M)
    (h : CliffordAlgebra.ι q v * CliffordAlgebra.ι q v + CliffordAlgebra.ι q v *
      CliffordAlgebra.ι q v = algebraMap R _ (q v)) :
    algebraMap R (CliffordAlgebra q) (q v) = 0 :=
  DisCoLean.FernandesHiley.clifford_as_printed q v h

end DisCoLean.Statements.FernandesHiley
