import DisCoLean.HileyCallaghan.Dynamics

/-! # The dynamics of the Pauli particle

The rest of section 5 of B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach to quantum
mechanics A* (2010, [arXiv:1011.4031](https://arxiv.org/abs/1011.4031)), for the free Pauli
particle, whose Hamiltonian `H = -∇²/2m` acts on each component of the spinor `ψₖ = aₖ + i bₖ`:
the quantum Hamilton–Jacobi equation (5.8) to (5.14), with the quantum potential `Q = Q₁ + Q₂`,
the quantum torque (5.15) to (5.18) and the spin equations (5.23) to (5.28). The fields are those
of `DisCoLean.HileyCallaghan.Dynamics`, with inverses `ρinv`, `Rinv` where the paper divides.

**What holds as printed.** The quantum Hamilton–Jacobi equation (5.14) with `Q₁ = -∇²R/2mR`
(5.11) and the spin part `Q₂ = (∇s)²/2m`; the forms (5.9) and (5.10) of `Q`, with `S = is`; the
Euler-angle forms (4.23), (4.24), (5.12), (5.13) and (5.17); and the spin equation (5.28).

**Readings that are ours.** The paper writes (5.9), (5.23) and (5.24) in the Clifford algebra
without saying how `∇` meets the bivectors `S` and `W`. We read `∇W·S` as `∑ⱼ ⟨(∂ⱼWⱼ)S⟩`, `W²` as
`∑ⱼ ⟨WⱼWⱼ⟩` and `P·W` as `∑ⱼ PⱼWⱼ`, with `Wⱼ = ρ⁻¹∂ⱼ(ρS)`, and state them in the spin vector
`s`, with `S = is`. The two corrections below hold in this reading; they do not refute every
other contraction of the printed formulas.

**Errors as printed.**
* (5.23) has the opposite sign on its right side, with the `P = +∇S` of (4.18) and (5.22)
  (`spin_balance`).
* (5.24) lacks a factor `2` on the term `(∇ln ρ)P·S` (`p_dot_w`).
* (5.18) has `-T` where (5.17) gives `+T`, and it drops the term `-P × (∇ × P)/m`, which is not
  zero here: it takes `∇(P²)/2m` for `(P·∇)P/m` (`torque`).
-/

open CliffordAlgebra

noncomputable section

namespace DisCoLean.HileyCallaghan.Dynamics

section Pauli

variable {K : Type*} [CommRing K] [Algebra ℝ K]

/-- The density `ρ = ψ†ψ` of the spinor `ψₖ = aₖ + i bₖ`. -/
def rho (a b : Fin 2 → K) : K := ∑ k, (a k ^ 2 + b k ^ 2)

/-- The spin density `ψ†σψ = 2ρs`. For a normalised spinor, `ρ = 1`, this is the vector
`(a₁, a₂, a₃)` of A (4.10); in general it is that vector times `ρ`. -/
def spin (a b : Fin 2 → K) : Fin 3 → K :=
  ![2 * (a 0 * a 1 + b 0 * b 1), 2 * (a 0 * b 1 - b 0 * a 1), a 0 ^ 2 + b 0 ^ 2 - a 1 ^ 2 - b 1 ^ 2]

/-- `ρ P_B` along `D`: `∑ₖ (aₖ ∂bₖ - bₖ ∂aₖ) = ρ₁∂S₁ + ρ₂∂S₂`, the weighted mean of (4.18)
with the positive sign of (4.18) and (5.22). -/
def flux (D : Derivation ℝ K K) (a b : Fin 2 → K) : K := ∑ k, (a k * D (b k) - b k * D (a k))

/-- The cross product. -/
def cross (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The spin vector `s = ψ†σψ/2ρ` of A (4.5), for `ρinv = ρ⁻¹`. -/
def sv (a b : Fin 2 → K) (ρinv : K) (i : Fin 3) : K := (1 / 2 : ℝ) • (spin a b i * ρinv)

/-- The free Pauli equation, A section 5: `H = -∇²/2m + V` acts on each component. -/
def PauliEq {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ) (V : K)
    (a b : Fin 2 → K) : Prop :=
  ∀ k, -dt (b k) = ham d m V (a k) ∧ dt (a k) = ham d m V (b k)

/-- The Schrödinger part `Q₁ = -∇²R/2mR` of the quantum potential, (5.11). -/
def Q₁ {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (R Rinv : K) : K :=
  -(1 / (2 * m) : ℝ) • lap d R * Rinv

/-- The spin part `Q₂ = (∇s)²/2m` of the quantum potential, in the spin vector. -/
def Q₂ {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (a b : Fin 2 → K) (ρinv : K) : K :=
  (1 / (2 * m) : ℝ) • ∑ j, ∑ i, d j (sv a b ρinv i) ^ 2

omit [Algebra ℝ K] in
/-- A (4.4) and (4.5): `|ψ†σψ| = ρ`, i.e. `|s| = 1/2`. -/
theorem spin_sq (a b : Fin 2 → K) : ∑ i, spin a b i ^ 2 = rho a b ^ 2 := by
  simp only [spin, rho, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The pointwise identity behind (5.14), for one derivation:
`-4ρ ∑ₖ (aₖ∂²aₖ + bₖ∂²bₖ) = 4(ρP)² - 2ρ∂²ρ + |∂(ψ†σψ)|²`. -/
theorem qhj_core (D : Derivation ℝ K K) (a b : Fin 2 → K) :
    -4 * rho a b * ∑ k, (a k * D (D (a k)) + b k * D (D (b k))) =
      4 * flux D a b ^ 2 - 2 * rho a b * D (D (rho a b)) + ∑ i, D (spin a b i) ^ 2 := by
  have h2 : D (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap ℝ K) 2, Derivation.map_algebraMap]
  simp only [h2, mul_zero, add_zero, rho, flux, spin, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add,
    map_sub, pow_two, Derivation.leibniz, smul_eq_mul]
  ring

/-- `-∑ₖ (aₖ∂ₜbₖ - bₖ∂ₜaₖ) = -∑ₖ(aₖ∇²aₖ + bₖ∇²bₖ)/2m + Vρ` under the free Pauli equation. -/
theorem energy_eq {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) :
    -flux dt a b = -(algebraMap ℝ K (1 / (2 * m)) *
      ∑ k, (a k * lap d (a k) + b k * lap d (b k))) + V * rho a b := by
  simp only [flux, rho, Fin.sum_univ_two]
  rw [(h 0).2, (h 1).2, show dt (b 0) = -ham d m V (a 0) by rw [← (h 0).1, neg_neg],
    show dt (b 1) = -ham d m V (a 1) by rw [← (h 1).1, neg_neg]]
  simp only [ham, Algebra.smul_def]
  ring

theorem sum_qhj_core {n : ℕ} (d : Fin n → Derivation ℝ K K) (a b : Fin 2 → K) :
    -4 * rho a b * ∑ k, (a k * lap d (a k) + b k * lap d (b k)) =
      4 * ∑ j, flux (d j) a b ^ 2 - 2 * rho a b * lap d (rho a b) +
        ∑ j, ∑ i, d j (spin a b i) ^ 2 := by
  have e1 : -4 * rho a b * ∑ k, (a k * lap d (a k) + b k * lap d (b k)) =
      ∑ j, -4 * rho a b * ∑ k, (a k * d j (d j (a k)) + b k * d j (d j (b k))) := by
    simp only [lap, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  have e2 : 4 * ∑ j, flux (d j) a b ^ 2 - 2 * rho a b * lap d (rho a b) +
      ∑ j, ∑ i, d j (spin a b i) ^ 2 =
      ∑ j, (4 * flux (d j) a b ^ 2 - 2 * rho a b * d j (d j (rho a b)) +
        ∑ i, d j (spin a b i) ^ 2) := by
    simp only [lap, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [e1, e2]
  exact Finset.sum_congr rfl fun j _ => qhj_core (d j) a b

/-- A (5.14) without dividing: the free Pauli equation gives
`8m ρ (ρE_B) = 4 ∑ⱼ (ρPⱼ)² - 2ρ∇²ρ + ∑ⱼ |∂ⱼ(ψ†σψ)|² + 8m V ρ²`, with `ρE_B = -∑ₖ (aₖ∂ₜbₖ - bₖ∂ₜaₖ)`.
-/
theorem pauli_qhj_density {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) :
    (8 * m : ℝ) • (rho a b * -flux dt a b) =
      4 * ∑ j, flux (d j) a b ^ 2 - 2 * rho a b * lap d (rho a b) +
        ∑ j, ∑ i, d j (spin a b i) ^ 2 + (8 * m : ℝ) • (V * rho a b ^ 2) := by
  rw [energy_eq dt d m V a b h, ← sum_qhj_core]
  have hk : algebraMap ℝ K (8 * m) * algebraMap ℝ K (1 / (2 * m)) = 4 := by
    rw [← map_mul, show (8 * m) * (1 / (2 * m)) = (4 : ℝ) by field_simp; ring, map_ofNat]
  simp only [Algebra.smul_def]
  linear_combination (-(rho a b * ∑ k, (a k * lap d (a k) + b k * lap d (b k)))) * hk

theorem deriv_inv (D : Derivation ℝ K K) {ρ ρinv : K} (h : ρ * ρinv = 1) :
    D ρinv = -(ρinv ^ 2 * D ρ) := by
  have h' := congrArg D h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h'
  linear_combination ρinv * h' - D ρinv * h

theorem two_half : algebraMap ℝ K (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℝ K) 2, ← map_mul]; norm_num

theorem spin_dot (D : Derivation ℝ K K) (a b : Fin 2 → K) :
    ∑ i, spin a b i * D (spin a b i) = rho a b * D (rho a b) := by
  have h2 : D (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap ℝ K) 2, Derivation.map_algebraMap]
  simp only [h2, mul_zero, add_zero, rho, spin, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, map_add, map_sub, pow_two, Derivation.leibniz, smul_eq_mul]
  ring

/-- `4 |∂s|² = ρ⁻² (|∂(ψ†σψ)|² - (∂ρ)²)`. -/
theorem sum_dsv_sq (D : Derivation ℝ K K) (a b : Fin 2 → K) {ρinv : K} (hρ : rho a b * ρinv = 1) :
    4 * ∑ i, D (sv a b ρinv i) ^ 2 =
      ρinv ^ 2 * (∑ i, D (spin a b i) ^ 2 - D (rho a b) ^ 2) := by
  have hsq := spin_sq a b
  have hdot := spin_dot D a b
  simp only [sv, Derivation.leibniz, smul_eq_mul, deriv_inv D hρ,
    Algebra.smul_def, Derivation.map_algebraMap, mul_zero, add_zero] at hsq hdot ⊢
  simp only [Fin.sum_univ_three] at hsq hdot ⊢
  linear_combination (algebraMap ℝ K (1 / 2) * 2 + 1) * (D (rho a b) ^ 2 * ρinv ^ 2 +
      ρinv ^ 2 * (D (spin a b 0) ^ 2 + D (spin a b 1) ^ 2 + D (spin a b 2) ^ 2) -
      2 * ρinv ^ 3 * D (rho a b) * (rho a b * D (rho a b))) * two_half (K := K) +
    4 * algebraMap ℝ K (1 / 2) ^ 2 * (-2 * ρinv ^ 3 * D (rho a b) * hdot +
      ρinv ^ 4 * D (rho a b) ^ 2 * hsq + D (rho a b) ^ 2 * ρinv ^ 2 * (rho a b * ρinv - 1) * hρ) +
    (8 * algebraMap ℝ K (1 / 2) ^ 2 - 2) * ρinv ^ 2 * D (rho a b) ^ 2 * hρ

/-- `4 (∂²R)/R = 2∂²ρ/ρ - (∂ρ/ρ)²` for `R² = ρ`. -/
theorem dd_root (D : Derivation ℝ K K) {R Rinv ρ ρinv : K} (hR2 : R ^ 2 = ρ) (hR : R * Rinv = 1)
    (hρ : ρ * ρinv = 1) :
    4 * (D (D R) * Rinv) = 2 * (ρinv * D (D ρ)) - ρinv ^ 2 * D ρ ^ 2 := by
  subst hR2
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_add] at hρ ⊢
  linear_combination (-4 * D (D R) * Rinv + 4 * ρinv * D R ^ 2) * hρ + 4 * D (D R) * ρinv * R * hR

theorem eq_of_four_mul {x y : K} (h : 4 * (x - y) = 0) : x = y := by
  have h4 : algebraMap ℝ K (1 / 4) * 4 = 1 := by
    rw [← map_ofNat (algebraMap ℝ K) 4, ← map_mul]; norm_num
  linear_combination algebraMap ℝ K (1 / 4) * h - (x - y) * h4

/-- A (5.14), the Pauli quantum Hamilton–Jacobi equation, with the spin vector:
`E_B = P_B²/2m + Q₁ + Q₂ + V`, where `R² = ρ`, `E_B = -flux ∂ₜ/ρ`, `P_B = flux ∂/ρ`, `Q₁` is
(5.11) and `Q₂ = (∇s)²/2m`. The paper's case is `V = 0`. -/
theorem pauli_qhj {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) (R Rinv ρinv : K)
    (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    -flux dt a b * ρinv =
      (1 / (2 * m) : ℝ) • ∑ j, (flux (d j) a b * ρinv) ^ 2 + Q₁ d m R Rinv + Q₂ d m a b ρinv +
        V := by
  have hd := pauli_qhj_density dt d m hm V a b h
  have h1 : 4 * (lap d R * Rinv) =
      2 * (ρinv * lap d (rho a b)) - ρinv ^ 2 * ∑ j, d j (rho a b) ^ 2 := by
    simp only [lap, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => dd_root (d j) hR2 hR hρ
  have h2 : 4 * ∑ j, ∑ i, d j (sv a b ρinv i) ^ 2 =
      ρinv ^ 2 * (∑ j, ∑ i, d j (spin a b i) ^ 2 - ∑ j, d j (rho a b) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, sum_dsv_sq (d j) a b hρ]
  have h3 : ∑ j, (flux (d j) a b * ρinv) ^ 2 = ρinv ^ 2 * ∑ j, flux (d j) a b ^ 2 := by
    simp only [mul_pow, Finset.mul_sum, mul_comm]
  have hk : algebraMap ℝ K (8 * m) * algebraMap ℝ K (1 / (2 * m)) = 4 := by
    rw [← map_mul, show (8 * m) * (1 / (2 * m)) = (4 : ℝ) by field_simp; ring, map_ofNat]
  apply eq_of_four_mul
  simp only [Q₁, Q₂, h3, Algebra.smul_def, map_neg] at hd ⊢
  linear_combination algebraMap ℝ K (1 / (2 * m)) * h1 - algebraMap ℝ K (1 / (2 * m)) * h2 +
    algebraMap ℝ K (1 / (2 * m)) * ρinv ^ 2 * hd +
    (flux dt a b * ρinv ^ 2 * rho a b + V * rho a b ^ 2 * ρinv ^ 2) * hk +
    (4 * flux dt a b * ρinv - 2 * algebraMap ℝ K (1 / (2 * m)) * ρinv * lap d (rho a b) +
      4 * V * (rho a b * ρinv + 1)) * hρ

theorem quarter : algebraMap ℝ K (1 / 4) = algebraMap ℝ K (1 / 2) * algebraMap ℝ K (1 / 2) := by
  rw [← map_mul]; norm_num

/-- `|s|² = 1/4`. -/
theorem sum_sv_sq (a b : Fin 2 → K) {ρinv : K} (hρ : rho a b * ρinv = 1) :
    ∑ i, sv a b ρinv i ^ 2 = algebraMap ℝ K (1 / 4) := by
  have hsq := spin_sq a b
  simp only [sv, Algebra.smul_def, Fin.sum_univ_three] at hsq ⊢
  linear_combination algebraMap ℝ K (1 / 2) ^ 2 * ρinv ^ 2 * hsq +
    algebraMap ℝ K (1 / 2) ^ 2 * (rho a b * ρinv + 1) * hρ - quarter (K := K)

/-- `s·∂²s = -|∂s|²`, since `|s|²` is constant. -/
theorem sum_sv_dd (D : Derivation ℝ K K) (a b : Fin 2 → K) {ρinv : K} (hρ : rho a b * ρinv = 1) :
    ∑ i, sv a b ρinv i * D (D (sv a b ρinv i)) = -∑ i, D (sv a b ρinv i) ^ 2 := by
  have h := congrArg (fun x => D (D x)) (sum_sv_sq a b hρ)
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_add,
    Derivation.map_algebraMap, map_zero, Fin.sum_univ_three] at h ⊢
  linear_combination algebraMap ℝ K (1 / 2) * h -
    (sv a b ρinv 0 * D (D (sv a b ρinv 0)) + sv a b ρinv 1 * D (D (sv a b ρinv 1)) +
      sv a b ρinv 2 * D (D (sv a b ρinv 2)) + D (sv a b ρinv 0) ^ 2 + D (sv a b ρinv 1) ^ 2 +
      D (sv a b ρinv 2) ^ 2) * two_half (K := K)

/-- A (5.10) as printed: with `S = i s`, the convention of the text before (5.28) (the text
before (4.5) has `S = 2is` instead), so that `S² = -s·s` and `S·∇²S = -s·∇²s`,
`Q = {S²[2∇²ln ρ + (∇ln ρ)²] + S·∇²S}/2m` is `Q₁ + Q₂`. Here `∂ⱼ ln ρ = ∂ⱼρ/ρ`. -/
theorem q_printed_510 {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (a b : Fin 2 → K)
    (R Rinv ρinv : K) (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    Q₁ d m R Rinv + Q₂ d m a b ρinv =
      (1 / (2 * m) : ℝ) • (-(∑ i, sv a b ρinv i ^ 2) *
          (2 * ∑ j, d j (d j (rho a b) * ρinv) + ∑ j, (d j (rho a b) * ρinv) ^ 2) -
        ∑ i, sv a b ρinv i * lap d (sv a b ρinv i)) := by
  have h1 : 4 * (lap d R * Rinv) =
      2 * (ρinv * lap d (rho a b)) - ρinv ^ 2 * ∑ j, d j (rho a b) ^ 2 := by
    simp only [lap, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => dd_root (d j) hR2 hR hρ
  have hA : ∑ j, d j (d j (rho a b) * ρinv) =
      ρinv * lap d (rho a b) - ρinv ^ 2 * ∑ j, d j (rho a b) ^ 2 := by
    simp only [lap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, deriv_inv _ hρ, smul_eq_mul, smul_eq_mul]; ring
  have hB : ∑ j, (d j (rho a b) * ρinv) ^ 2 = ρinv ^ 2 * ∑ j, d j (rho a b) ^ 2 := by
    simp only [mul_pow, Finset.mul_sum, mul_comm]
  have hC : ∑ i, sv a b ρinv i * lap d (sv a b ρinv i) = -∑ j, ∑ i, d j (sv a b ρinv i) ^ 2 := by
    simp only [lap, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => sum_sv_dd (d j) a b hρ
  apply eq_of_four_mul
  rw [hA, hB, hC, sum_sv_sq a b hρ]
  have h4 : algebraMap ℝ K (1 / 4) * 4 = 1 := by
    rw [← map_ofNat (algebraMap ℝ K) 4, ← map_mul]; norm_num
  simp only [Q₁, Q₂, Algebra.smul_def, map_neg]
  linear_combination -algebraMap ℝ K (1 / (2 * m)) * h1 + algebraMap ℝ K (1 / (2 * m)) *
    (2 * (ρinv * lap d (rho a b)) - ρinv ^ 2 * ∑ j, d j (rho a b) ^ 2) * h4

/-- The pointwise identity behind (5.9), for one derivation, with `wᵢ = ρ⁻¹∂(ρsᵢ)`:
`-∂²R/R + |∂s|² + 2 s·∂w + |w|² = 0`. -/
theorem q59_core (D : Derivation ℝ K K) (a b : Fin 2 → K) {R Rinv ρinv : K}
    (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    -(D (D R) * Rinv) + ∑ i, D (sv a b ρinv i) ^ 2 +
      2 * ∑ i, sv a b ρinv i * D (ρinv * D (rho a b * sv a b ρinv i)) +
      ∑ i, (ρinv * D (rho a b * sv a b ρinv i)) ^ 2 = 0 := by
  have hs := sum_sv_sq a b hρ
  have hdd := sum_sv_dd D a b hρ
  have hd1 := congrArg D hs
  have hRR := dd_root D hR2 hR hρ
  have h4 : algebraMap ℝ K (1 / 4) * 4 = 1 := by
    rw [← map_ofNat (algebraMap ℝ K) 4, ← map_mul]; norm_num
  apply eq_of_four_mul
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_add, deriv_inv D hρ,
    Derivation.map_algebraMap, Fin.sum_univ_three] at hs hdd hd1 hRR ⊢
  linear_combination (-1) * hRR +
    (8 * ρinv * D (D (rho a b)) - 4 * ρinv ^ 2 * D (rho a b) ^ 2) * hs +
    8 * ρinv * D (rho a b) * hd1 + 8 * ρinv * rho a b * hdd +
    (2 * (ρinv * D (D (rho a b))) - ρinv ^ 2 * D (rho a b) ^ 2) * h4 +
    4 * (D (sv a b ρinv 0) ^ 2 + D (sv a b ρinv 1) ^ 2 + D (sv a b ρinv 2) ^ 2) *
      (rho a b * ρinv - 1) * hρ

/-- A (5.9), with `S = i s` as in (5.10), in our reading of `∇W·S` as `∑ⱼ ⟨(∂ⱼWⱼ) S⟩` and of
`W²` as `∑ⱼ ⟨Wⱼ Wⱼ⟩`, with `Wⱼ = ρ⁻¹∂ⱼ(ρS)`: in the spin vector, `Wⱼ = i wⱼ` with
`wⱼ = ρ⁻¹∂ⱼ(ρs)`, and
`Q = (∇W·S)/m + W²/2m = -(∑ⱼ s·∂ⱼwⱼ)/m - (∑ⱼ wⱼ·wⱼ)/2m` is `Q₁ + Q₂`. -/
theorem q_printed_59 {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (a b : Fin 2 → K)
    (R Rinv ρinv : K) (hR2 : R ^ 2 = rho a b) (hR : R * Rinv = 1) (hρ : rho a b * ρinv = 1) :
    Q₁ d m R Rinv + Q₂ d m a b ρinv =
      -((1 / m : ℝ) • ∑ j, ∑ i, sv a b ρinv i * d j (ρinv * d j (rho a b * sv a b ρinv i))) -
        (1 / (2 * m) : ℝ) • ∑ j, ∑ i, (ρinv * d j (rho a b * sv a b ρinv i)) ^ 2 := by
  have hsum := Finset.sum_eq_zero (s := Finset.univ) fun j _ => q59_core (d j) a b hR2 hR hρ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
    ← Finset.sum_mul] at hsum
  rw [show (1 / m : ℝ) = 2 * (1 / (2 * m)) by ring]
  simp only [Q₁, Q₂, lap, Algebra.smul_def, map_neg, map_mul, map_ofNat]
  linear_combination algebraMap ℝ K (1 / (2 * m)) * hsum

/-- A (5.22) in the components of the spinor: the free Pauli equation gives
`∂ₜρ = -∇·(ρP_B)/m`, with `ρP_B = flux`. This is `pauli_liouville` without the polar form of each
component, where `flux` is `R₁²∇S₁ + R₂²∇S₂`, and so without `m ≠ 0`. -/
theorem density_continuity {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) :
    dt (rho a b) = -((1 / m : ℝ) • ∑ j, d j (flux (d j) a b)) := by
  have hta (k : Fin 2) : dt (a k) = ham d m V (b k) := (h k).2
  have htb (k : Fin 2) : dt (b k) = -ham d m V (a k) := by rw [← (h k).1, neg_neg]
  rw [show (1 / m : ℝ) = 2 * (1 / (2 * m)) by ring, ← sub_eq_zero]
  simp only [rho, flux, lap, ham, hta, htb, Fin.sum_univ_two, Derivation.leibniz, map_add, map_sub,
    pow_two, map_mul, map_ofNat, smul_eq_mul, Algebra.smul_def]
  ring_nf
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring

set_option maxHeartbeats 4000000 in
/-- A (5.28), the spin equation: `(∂ₜ + P_B·∇/m) s = (s/m) × [∇²s + (∇ln ρ)·∇s]`. -/
theorem spin_equation {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) (ρinv : K) (hρ : rho a b * ρinv = 1)
    (i : Fin 3) :
    dt (sv a b ρinv i) + (1 / m : ℝ) • ∑ j, flux (d j) a b * ρinv * d j (sv a b ρinv i) =
      (1 / m : ℝ) • cross (sv a b ρinv) (fun k => lap d (sv a b ρinv k) +
        ∑ j, d j (rho a b) * ρinv * d j (sv a b ρinv k)) i := by
  have hinv (D : Derivation ℝ K K) : D ρinv = -(ρinv ^ 2 * D (rho a b)) := deriv_inv D hρ
  have h2 (D : Derivation ℝ K K) : D (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap ℝ K) 2, Derivation.map_algebraMap]
  have hta (k : Fin 2) : dt (a k) = ham d m V (b k) := (h k).2
  have htb (k : Fin 2) : dt (b k) = -ham d m V (a k) := by rw [← (h k).1, neg_neg]
  rw [show (1 / m : ℝ) = 2 * (1 / (2 * m)) by ring, ← sub_eq_zero]
  simp only [rho] at hρ hinv
  simp only [Fin.sum_univ_two] at hρ hinv
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · simp only [cross, sv, spin, rho, flux, lap, ham, hinv, h2, hta, htb, Fin.sum_univ_two,
      Derivation.leibniz, map_add, map_sub, map_neg, pow_two, map_mul, map_ofNat,
      smul_eq_mul, Algebra.smul_def, mul_zero, add_zero, Derivation.map_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    set c := algebraMap ℝ K (1 / (2 * m))
    set h := algebraMap ℝ K (1 / 2)
    ring_nf
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    linear_combination c * h * (-2*(d j (d j (a 0)))*(b 1)*(ρinv) - 2*(d j (d j (a 1)))*(b 0)*(ρinv)
        + 2*(d j (d j (b 0)))*(a 1)*(ρinv) + 2*(d j (d j (b 1)))*(a 0)*(ρinv) + 4*(d j (a 0))^2*(a
        0)*(b 1)*(ρinv)^2 + 4*(d j (a 0))*(d j (a 1))*(a 0)*(b 0)*(ρinv)^2 + 4*(d j (a 0))*(d j (a
        1))*(a 1)*(b 1)*(ρinv)^2 - 4*(d j (a 0))*(d j (b 0))*(a 0)*(a 1)*(ρinv)^2 + 4*(d j (a 0))*(d
        j (b 0))*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (a 0))*(d j (b 1))*(a 0)^2*(ρinv)^2 + 4*(d j (a
        0))*(d j (b 1))*(b 1)^2*(ρinv)^2 + 4*(d j (a 1))^2*(a 1)*(b 0)*(ρinv)^2 - 4*(d j (a 1))*(d j
        (b 0))*(a 1)^2*(ρinv)^2 + 4*(d j (a 1))*(d j (b 0))*(b 0)^2*(ρinv)^2 - 4*(d j (a 1))*(d j (b
        1))*(a 0)*(a 1)*(ρinv)^2 + 4*(d j (a 1))*(d j (b 1))*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (b
        0))^2*(a 1)*(b 0)*(ρinv)^2 - 4*(d j (b 0))*(d j (b 1))*(a 0)*(b 0)*(ρinv)^2 - 4*(d j (b
        0))*(d j (b 1))*(a 1)*(b 1)*(ρinv)^2 - 4*(d j (b 1))^2*(a 0)*(b 1)*(ρinv)^2) * hρ - c * h *
        (2*(d j (d j (a 0)))*(a 0)^2*(b 1)*(ρinv)^2 - 4*(d j (d j (a 0)))*(a 0)*(a 1)*(b 0)*(ρinv)^2
        + 2*(d j (d j (a 0)))*(a 1)^2*(b 1)*(ρinv)^2 - 2*(d j (d j (a 0)))*(b 0)^2*(b 1)*(ρinv)^2 +
        2*(d j (d j (a 0)))*(b 1)^3*(ρinv)^2 + 2*(d j (d j (a 1)))*(a 0)^2*(b 0)*(ρinv)^2 - 4*(d j
        (d j (a 1)))*(a 0)*(a 1)*(b 1)*(ρinv)^2 + 2*(d j (d j (a 1)))*(a 1)^2*(b 0)*(ρinv)^2 + 2*(d
        j (d j (a 1)))*(b 0)^3*(ρinv)^2 - 2*(d j (d j (a 1)))*(b 0)*(b 1)^2*(ρinv)^2 + 2*(d j (d j
        (b 0)))*(a 0)^2*(a 1)*(ρinv)^2 + 4*(d j (d j (b 0)))*(a 0)*(b 0)*(b 1)*(ρinv)^2 - 2*(d j (d
        j (b 0)))*(a 1)^3*(ρinv)^2 - 2*(d j (d j (b 0)))*(a 1)*(b 0)^2*(ρinv)^2 - 2*(d j (d j (b
        0)))*(a 1)*(b 1)^2*(ρinv)^2 - 2*(d j (d j (b 1)))*(a 0)^3*(ρinv)^2 + 2*(d j (d j (b 1)))*(a
        0)*(a 1)^2*(ρinv)^2 - 2*(d j (d j (b 1)))*(a 0)*(b 0)^2*(ρinv)^2 - 2*(d j (d j (b 1)))*(a
        0)*(b 1)^2*(ρinv)^2 + 4*(d j (d j (b 1)))*(a 1)*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (a 0))^2*(a
        0)^3*(b 1)*(ρinv)^3 + 8*(d j (a 0))^2*(a 0)^2*(a 1)*(b 0)*(ρinv)^3 - 4*(d j (a 0))^2*(a
        0)*(a 1)^2*(b 1)*(ρinv)^3 + 4*(d j (a 0))^2*(a 0)*(b 0)^2*(b 1)*(ρinv)^3 - 4*(d j (a
        0))^2*(a 0)*(b 1)^3*(ρinv)^3 + 4*(d j (a 0))^2*(a 0)*(b 1)*(ρinv)^2 - 4*(d j (a 0))^2*(a
        1)*(b 0)*(ρinv)^2 - 4*(d j (a 0))*(d j (a 1))*(a 0)^3*(b 0)*(ρinv)^3 + 4*(d j (a 0))*(d j (a
        1))*(a 0)^2*(a 1)*(b 1)*(ρinv)^3 + 4*(d j (a 0))*(d j (a 1))*(a 0)*(a 1)^2*(b 0)*(ρinv)^3 -
        4*(d j (a 0))*(d j (a 1))*(a 0)*(b 0)^3*(ρinv)^3 + 4*(d j (a 0))*(d j (a 1))*(a 0)*(b 0)*(b
        1)^2*(ρinv)^3 - 4*(d j (a 0))*(d j (a 1))*(a 1)^3*(b 1)*(ρinv)^3 + 4*(d j (a 0))*(d j (a
        1))*(a 1)*(b 0)^2*(b 1)*(ρinv)^3 - 4*(d j (a 0))*(d j (a 1))*(a 1)*(b 1)^3*(ρinv)^3 - 4*(d j
        (a 0))*(d j (b 0))*(a 0)^3*(a 1)*(ρinv)^3 - 12*(d j (a 0))*(d j (b 0))*(a 0)^2*(b 0)*(b
        1)*(ρinv)^3 + 4*(d j (a 0))*(d j (b 0))*(a 0)*(a 1)^3*(ρinv)^3 + 12*(d j (a 0))*(d j (b
        0))*(a 0)*(a 1)*(b 0)^2*(ρinv)^3 + 4*(d j (a 0))*(d j (b 0))*(a 0)*(a 1)*(b 1)^2*(ρinv)^3 -
        4*(d j (a 0))*(d j (b 0))*(a 1)^2*(b 0)*(b 1)*(ρinv)^3 + 4*(d j (a 0))*(d j (b 0))*(b
        0)^3*(b 1)*(ρinv)^3 - 4*(d j (a 0))*(d j (b 0))*(b 0)*(b 1)^3*(ρinv)^3 + 4*(d j (a 0))*(d j
        (b 1))*(a 0)^4*(ρinv)^3 - 4*(d j (a 0))*(d j (b 1))*(a 0)^2*(a 1)^2*(ρinv)^3 + 4*(d j (a
        0))*(d j (b 1))*(a 0)^2*(b 0)^2*(ρinv)^3 - 4*(d j (a 0))*(d j (b 1))*(a 0)^2*(ρinv)^2 - 4*(d
        j (a 0))*(d j (b 1))*(a 1)^2*(b 1)^2*(ρinv)^3 + 4*(d j (a 0))*(d j (b 1))*(a 1)^2*(ρinv)^2 +
        4*(d j (a 0))*(d j (b 1))*(b 0)^2*(b 1)^2*(ρinv)^3 - 4*(d j (a 0))*(d j (b 1))*(b
        0)^2*(ρinv)^2 - 4*(d j (a 0))*(d j (b 1))*(b 1)^4*(ρinv)^3 + 4*(d j (a 0))*(d j (b 1))*(b
        1)^2*(ρinv)^2 - 4*(d j (a 1))^2*(a 0)^2*(a 1)*(b 0)*(ρinv)^3 + 8*(d j (a 1))^2*(a 0)*(a
        1)^2*(b 1)*(ρinv)^3 - 4*(d j (a 1))^2*(a 0)*(b 1)*(ρinv)^2 - 4*(d j (a 1))^2*(a 1)^3*(b
        0)*(ρinv)^3 - 4*(d j (a 1))^2*(a 1)*(b 0)^3*(ρinv)^3 + 4*(d j (a 1))^2*(a 1)*(b 0)*(b
        1)^2*(ρinv)^3 + 4*(d j (a 1))^2*(a 1)*(b 0)*(ρinv)^2 - 4*(d j (a 1))*(d j (b 0))*(a 0)^2*(a
        1)^2*(ρinv)^3 - 4*(d j (a 1))*(d j (b 0))*(a 0)^2*(b 0)^2*(ρinv)^3 + 4*(d j (a 1))*(d j (b
        0))*(a 0)^2*(ρinv)^2 + 4*(d j (a 1))*(d j (b 0))*(a 1)^4*(ρinv)^3 + 4*(d j (a 1))*(d j (b
        0))*(a 1)^2*(b 1)^2*(ρinv)^3 - 4*(d j (a 1))*(d j (b 0))*(a 1)^2*(ρinv)^2 - 4*(d j (a 1))*(d
        j (b 0))*(b 0)^4*(ρinv)^3 + 4*(d j (a 1))*(d j (b 0))*(b 0)^2*(b 1)^2*(ρinv)^3 + 4*(d j (a
        1))*(d j (b 0))*(b 0)^2*(ρinv)^2 - 4*(d j (a 1))*(d j (b 0))*(b 1)^2*(ρinv)^2 + 4*(d j (a
        1))*(d j (b 1))*(a 0)^3*(a 1)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(a 0)^2*(b 0)*(b
        1)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(a 0)*(a 1)^3*(ρinv)^3 + 4*(d j (a 1))*(d j (b
        1))*(a 0)*(a 1)*(b 0)^2*(ρinv)^3 + 12*(d j (a 1))*(d j (b 1))*(a 0)*(a 1)*(b 1)^2*(ρinv)^3 -
        12*(d j (a 1))*(d j (b 1))*(a 1)^2*(b 0)*(b 1)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(b
        0)^3*(b 1)*(ρinv)^3 + 4*(d j (a 1))*(d j (b 1))*(b 0)*(b 1)^3*(ρinv)^3 - 4*(d j (b 0))^2*(a
        0)^2*(a 1)*(b 0)*(ρinv)^3 - 8*(d j (b 0))^2*(a 0)*(b 0)^2*(b 1)*(ρinv)^3 + 4*(d j (b
        0))^2*(a 0)*(b 1)*(ρinv)^2 + 4*(d j (b 0))^2*(a 1)^3*(b 0)*(ρinv)^3 + 4*(d j (b 0))^2*(a
        1)*(b 0)^3*(ρinv)^3 + 4*(d j (b 0))^2*(a 1)*(b 0)*(b 1)^2*(ρinv)^3 - 4*(d j (b 0))^2*(a
        1)*(b 0)*(ρinv)^2 + 4*(d j (b 0))*(d j (b 1))*(a 0)^3*(b 0)*(ρinv)^3 - 4*(d j (b 0))*(d j (b
        1))*(a 0)^2*(a 1)*(b 1)*(ρinv)^3 - 4*(d j (b 0))*(d j (b 1))*(a 0)*(a 1)^2*(b 0)*(ρinv)^3 +
        4*(d j (b 0))*(d j (b 1))*(a 0)*(b 0)^3*(ρinv)^3 - 4*(d j (b 0))*(d j (b 1))*(a 0)*(b 0)*(b
        1)^2*(ρinv)^3 + 4*(d j (b 0))*(d j (b 1))*(a 1)^3*(b 1)*(ρinv)^3 - 4*(d j (b 0))*(d j (b
        1))*(a 1)*(b 0)^2*(b 1)*(ρinv)^3 + 4*(d j (b 0))*(d j (b 1))*(a 1)*(b 1)^3*(ρinv)^3 + 4*(d j
        (b 1))^2*(a 0)^3*(b 1)*(ρinv)^3 - 4*(d j (b 1))^2*(a 0)*(a 1)^2*(b 1)*(ρinv)^3 + 4*(d j (b
        1))^2*(a 0)*(b 0)^2*(b 1)*(ρinv)^3 + 4*(d j (b 1))^2*(a 0)*(b 1)^3*(ρinv)^3 - 4*(d j (b
        1))^2*(a 0)*(b 1)*(ρinv)^2 - 8*(d j (b 1))^2*(a 1)*(b 0)*(b 1)^2*(ρinv)^3 + 4*(d j (b
        1))^2*(a 1)*(b 0)*(ρinv)^2) * two_half (K := K)
  · simp only [cross, sv, spin, rho, flux, lap, ham, hinv, h2, hta, htb, Fin.sum_univ_two,
      Derivation.leibniz, map_add, map_sub, map_neg, pow_two, map_mul, map_ofNat,
      smul_eq_mul, Algebra.smul_def, mul_zero, add_zero, Derivation.map_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    set c := algebraMap ℝ K (1 / (2 * m))
    set h := algebraMap ℝ K (1 / 2)
    ring_nf
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    linear_combination c * h * (2*(d j (d j (a 0)))*(a 1)*(ρinv) - 2*(d j (d j (a 1)))*(a 0)*(ρinv)
        + 2*(d j (d j (b 0)))*(b 1)*(ρinv) - 2*(d j (d j (b 1)))*(b 0)*(ρinv) - 4*(d j (a 0))^2*(a
        0)*(a 1)*(ρinv)^2 + 4*(d j (a 0))*(d j (a 1))*(a 0)^2*(ρinv)^2 - 4*(d j (a 0))*(d j (a
        1))*(a 1)^2*(ρinv)^2 - 4*(d j (a 0))*(d j (b 0))*(a 0)*(b 1)*(ρinv)^2 - 4*(d j (a 0))*(d j
        (b 0))*(a 1)*(b 0)*(ρinv)^2 + 4*(d j (a 0))*(d j (b 1))*(a 0)*(b 0)*(ρinv)^2 - 4*(d j (a
        0))*(d j (b 1))*(a 1)*(b 1)*(ρinv)^2 + 4*(d j (a 1))^2*(a 0)*(a 1)*(ρinv)^2 + 4*(d j (a
        1))*(d j (b 0))*(a 0)*(b 0)*(ρinv)^2 - 4*(d j (a 1))*(d j (b 0))*(a 1)*(b 1)*(ρinv)^2 + 4*(d
        j (a 1))*(d j (b 1))*(a 0)*(b 1)*(ρinv)^2 + 4*(d j (a 1))*(d j (b 1))*(a 1)*(b 0)*(ρinv)^2 -
        4*(d j (b 0))^2*(b 0)*(b 1)*(ρinv)^2 + 4*(d j (b 0))*(d j (b 1))*(b 0)^2*(ρinv)^2 - 4*(d j
        (b 0))*(d j (b 1))*(b 1)^2*(ρinv)^2 + 4*(d j (b 1))^2*(b 0)*(b 1)*(ρinv)^2) * hρ - c * h *
        (-2*(d j (d j (a 0)))*(a 0)^2*(a 1)*(ρinv)^2 - 4*(d j (d j (a 0)))*(a 0)*(b 0)*(b
        1)*(ρinv)^2 - 2*(d j (d j (a 0)))*(a 1)^3*(ρinv)^2 + 2*(d j (d j (a 0)))*(a 1)*(b
        0)^2*(ρinv)^2 - 2*(d j (d j (a 0)))*(a 1)*(b 1)^2*(ρinv)^2 + 2*(d j (d j (a 1)))*(a
        0)^3*(ρinv)^2 + 2*(d j (d j (a 1)))*(a 0)*(a 1)^2*(ρinv)^2 + 2*(d j (d j (a 1)))*(a 0)*(b
        0)^2*(ρinv)^2 - 2*(d j (d j (a 1)))*(a 0)*(b 1)^2*(ρinv)^2 + 4*(d j (d j (a 1)))*(a 1)*(b
        0)*(b 1)*(ρinv)^2 + 2*(d j (d j (b 0)))*(a 0)^2*(b 1)*(ρinv)^2 - 4*(d j (d j (b 0)))*(a
        0)*(a 1)*(b 0)*(ρinv)^2 - 2*(d j (d j (b 0)))*(a 1)^2*(b 1)*(ρinv)^2 - 2*(d j (d j (b
        0)))*(b 0)^2*(b 1)*(ρinv)^2 - 2*(d j (d j (b 0)))*(b 1)^3*(ρinv)^2 + 2*(d j (d j (b 1)))*(a
        0)^2*(b 0)*(ρinv)^2 + 4*(d j (d j (b 1)))*(a 0)*(a 1)*(b 1)*(ρinv)^2 - 2*(d j (d j (b
        1)))*(a 1)^2*(b 0)*(ρinv)^2 + 2*(d j (d j (b 1)))*(b 0)^3*(ρinv)^2 + 2*(d j (d j (b 1)))*(b
        0)*(b 1)^2*(ρinv)^2 + 4*(d j (a 0))^2*(a 0)^3*(a 1)*(ρinv)^3 + 8*(d j (a 0))^2*(a 0)^2*(b
        0)*(b 1)*(ρinv)^3 + 4*(d j (a 0))^2*(a 0)*(a 1)^3*(ρinv)^3 - 4*(d j (a 0))^2*(a 0)*(a 1)*(b
        0)^2*(ρinv)^3 + 4*(d j (a 0))^2*(a 0)*(a 1)*(b 1)^2*(ρinv)^3 - 4*(d j (a 0))^2*(a 0)*(a
        1)*(ρinv)^2 - 4*(d j (a 0))^2*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (a 0))*(d j (a 1))*(a
        0)^4*(ρinv)^3 - 4*(d j (a 0))*(d j (a 1))*(a 0)^2*(b 0)^2*(ρinv)^3 + 4*(d j (a 0))*(d j (a
        1))*(a 0)^2*(b 1)^2*(ρinv)^3 + 4*(d j (a 0))*(d j (a 1))*(a 0)^2*(ρinv)^2 + 4*(d j (a 0))*(d
        j (a 1))*(a 1)^4*(ρinv)^3 - 4*(d j (a 0))*(d j (a 1))*(a 1)^2*(b 0)^2*(ρinv)^3 + 4*(d j (a
        0))*(d j (a 1))*(a 1)^2*(b 1)^2*(ρinv)^3 - 4*(d j (a 0))*(d j (a 1))*(a 1)^2*(ρinv)^2 + 4*(d
        j (a 0))*(d j (a 1))*(b 0)^2*(ρinv)^2 - 4*(d j (a 0))*(d j (a 1))*(b 1)^2*(ρinv)^2 - 4*(d j
        (a 0))*(d j (b 0))*(a 0)^3*(b 1)*(ρinv)^3 + 12*(d j (a 0))*(d j (b 0))*(a 0)^2*(a 1)*(b
        0)*(ρinv)^3 + 4*(d j (a 0))*(d j (b 0))*(a 0)*(a 1)^2*(b 1)*(ρinv)^3 + 12*(d j (a 0))*(d j
        (b 0))*(a 0)*(b 0)^2*(b 1)*(ρinv)^3 + 4*(d j (a 0))*(d j (b 0))*(a 0)*(b 1)^3*(ρinv)^3 +
        4*(d j (a 0))*(d j (b 0))*(a 1)^3*(b 0)*(ρinv)^3 - 4*(d j (a 0))*(d j (b 0))*(a 1)*(b
        0)^3*(ρinv)^3 + 4*(d j (a 0))*(d j (b 0))*(a 1)*(b 0)*(b 1)^2*(ρinv)^3 - 4*(d j (a 0))*(d j
        (b 1))*(a 0)^3*(b 0)*(ρinv)^3 - 4*(d j (a 0))*(d j (b 1))*(a 0)^2*(a 1)*(b 1)*(ρinv)^3 +
        4*(d j (a 0))*(d j (b 1))*(a 0)*(a 1)^2*(b 0)*(ρinv)^3 - 4*(d j (a 0))*(d j (b 1))*(a 0)*(b
        0)^3*(ρinv)^3 + 4*(d j (a 0))*(d j (b 1))*(a 0)*(b 0)*(b 1)^2*(ρinv)^3 + 4*(d j (a 0))*(d j
        (b 1))*(a 1)^3*(b 1)*(ρinv)^3 - 4*(d j (a 0))*(d j (b 1))*(a 1)*(b 0)^2*(b 1)*(ρinv)^3 +
        4*(d j (a 0))*(d j (b 1))*(a 1)*(b 1)^3*(ρinv)^3 - 4*(d j (a 1))^2*(a 0)^3*(a 1)*(ρinv)^3 -
        4*(d j (a 1))^2*(a 0)*(a 1)^3*(ρinv)^3 - 4*(d j (a 1))^2*(a 0)*(a 1)*(b 0)^2*(ρinv)^3 + 4*(d
        j (a 1))^2*(a 0)*(a 1)*(b 1)^2*(ρinv)^3 + 4*(d j (a 1))^2*(a 0)*(a 1)*(ρinv)^2 - 8*(d j (a
        1))^2*(a 1)^2*(b 0)*(b 1)*(ρinv)^3 + 4*(d j (a 1))^2*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (a 1))*(d
        j (b 0))*(a 0)^3*(b 0)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 0))*(a 0)^2*(a 1)*(b 1)*(ρinv)^3 +
        4*(d j (a 1))*(d j (b 0))*(a 0)*(a 1)^2*(b 0)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 0))*(a 0)*(b
        0)^3*(ρinv)^3 + 4*(d j (a 1))*(d j (b 0))*(a 0)*(b 0)*(b 1)^2*(ρinv)^3 + 4*(d j (a 1))*(d j
        (b 0))*(a 1)^3*(b 1)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 0))*(a 1)*(b 0)^2*(b 1)*(ρinv)^3 +
        4*(d j (a 1))*(d j (b 0))*(a 1)*(b 1)^3*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(a 0)^3*(b
        1)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(a 0)^2*(a 1)*(b 0)*(ρinv)^3 - 12*(d j (a 1))*(d j
        (b 1))*(a 0)*(a 1)^2*(b 1)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(a 0)*(b 0)^2*(b 1)*(ρinv)^3
        + 4*(d j (a 1))*(d j (b 1))*(a 0)*(b 1)^3*(ρinv)^3 + 4*(d j (a 1))*(d j (b 1))*(a 1)^3*(b
        0)*(ρinv)^3 - 4*(d j (a 1))*(d j (b 1))*(a 1)*(b 0)^3*(ρinv)^3 - 12*(d j (a 1))*(d j (b
        1))*(a 1)*(b 0)*(b 1)^2*(ρinv)^3 - 4*(d j (b 0))^2*(a 0)^2*(b 0)*(b 1)*(ρinv)^3 + 8*(d j (b
        0))^2*(a 0)*(a 1)*(b 0)^2*(ρinv)^3 - 4*(d j (b 0))^2*(a 0)*(a 1)*(ρinv)^2 + 4*(d j (b
        0))^2*(a 1)^2*(b 0)*(b 1)*(ρinv)^3 + 4*(d j (b 0))^2*(b 0)^3*(b 1)*(ρinv)^3 + 4*(d j (b
        0))^2*(b 0)*(b 1)^3*(ρinv)^3 - 4*(d j (b 0))^2*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (b 0))*(d j (b
        1))*(a 0)^2*(b 0)^2*(ρinv)^3 - 4*(d j (b 0))*(d j (b 1))*(a 0)^2*(b 1)^2*(ρinv)^3 + 4*(d j
        (b 0))*(d j (b 1))*(a 0)^2*(ρinv)^2 + 4*(d j (b 0))*(d j (b 1))*(a 1)^2*(b 0)^2*(ρinv)^3 +
        4*(d j (b 0))*(d j (b 1))*(a 1)^2*(b 1)^2*(ρinv)^3 - 4*(d j (b 0))*(d j (b 1))*(a
        1)^2*(ρinv)^2 - 4*(d j (b 0))*(d j (b 1))*(b 0)^4*(ρinv)^3 + 4*(d j (b 0))*(d j (b 1))*(b
        0)^2*(ρinv)^2 + 4*(d j (b 0))*(d j (b 1))*(b 1)^4*(ρinv)^3 - 4*(d j (b 0))*(d j (b 1))*(b
        1)^2*(ρinv)^2 - 4*(d j (b 1))^2*(a 0)^2*(b 0)*(b 1)*(ρinv)^3 - 8*(d j (b 1))^2*(a 0)*(a
        1)*(b 1)^2*(ρinv)^3 + 4*(d j (b 1))^2*(a 0)*(a 1)*(ρinv)^2 + 4*(d j (b 1))^2*(a 1)^2*(b
        0)*(b 1)*(ρinv)^3 - 4*(d j (b 1))^2*(b 0)^3*(b 1)*(ρinv)^3 - 4*(d j (b 1))^2*(b 0)*(b
        1)^3*(ρinv)^3 + 4*(d j (b 1))^2*(b 0)*(b 1)*(ρinv)^2) * two_half (K := K)
  · simp only [cross, sv, spin, rho, flux, lap, ham, hinv, h2, hta, htb, Fin.sum_univ_two,
      Derivation.leibniz, map_add, map_sub, map_neg, pow_two, map_mul, map_ofNat,
      smul_eq_mul, Algebra.smul_def, mul_zero, add_zero, Derivation.map_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    set c := algebraMap ℝ K (1 / (2 * m))
    set h := algebraMap ℝ K (1 / 2)
    ring_nf
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    linear_combination c * h * (-2*(d j (d j (a 0)))*(b 0)*(ρinv) + 2*(d j (d j (a 1)))*(b 1)*(ρinv)
        + 2*(d j (d j (b 0)))*(a 0)*(ρinv) - 2*(d j (d j (b 1)))*(a 1)*(ρinv) + 4*(d j (a 0))^2*(a
        0)*(b 0)*(ρinv)^2 - 4*(d j (a 0))*(d j (a 1))*(a 0)*(b 1)*(ρinv)^2 + 4*(d j (a 0))*(d j (a
        1))*(a 1)*(b 0)*(ρinv)^2 - 4*(d j (a 0))*(d j (b 0))*(a 0)^2*(ρinv)^2 + 4*(d j (a 0))*(d j
        (b 0))*(b 0)^2*(ρinv)^2 + 4*(d j (a 0))*(d j (b 1))*(a 0)*(a 1)*(ρinv)^2 + 4*(d j (a 0))*(d
        j (b 1))*(b 0)*(b 1)*(ρinv)^2 - 4*(d j (a 1))^2*(a 1)*(b 1)*(ρinv)^2 - 4*(d j (a 1))*(d j (b
        0))*(a 0)*(a 1)*(ρinv)^2 - 4*(d j (a 1))*(d j (b 0))*(b 0)*(b 1)*(ρinv)^2 + 4*(d j (a 1))*(d
        j (b 1))*(a 1)^2*(ρinv)^2 - 4*(d j (a 1))*(d j (b 1))*(b 1)^2*(ρinv)^2 - 4*(d j (b 0))^2*(a
        0)*(b 0)*(ρinv)^2 - 4*(d j (b 0))*(d j (b 1))*(a 0)*(b 1)*(ρinv)^2 + 4*(d j (b 0))*(d j (b
        1))*(a 1)*(b 0)*(ρinv)^2 + 4*(d j (b 1))^2*(a 1)*(b 1)*(ρinv)^2) * hρ - c * h * (4*(d j (d j
        (a 0)))*(a 1)^2*(b 0)*(ρinv)^2 + 4*(d j (d j (a 0)))*(b 0)*(b 1)^2*(ρinv)^2 - 4*(d j (d j (a
        1)))*(a 0)^2*(b 1)*(ρinv)^2 - 4*(d j (d j (a 1)))*(b 0)^2*(b 1)*(ρinv)^2 - 4*(d j (d j (b
        0)))*(a 0)*(a 1)^2*(ρinv)^2 - 4*(d j (d j (b 0)))*(a 0)*(b 1)^2*(ρinv)^2 + 4*(d j (d j (b
        1)))*(a 0)^2*(a 1)*(ρinv)^2 + 4*(d j (d j (b 1)))*(a 1)*(b 0)^2*(ρinv)^2 - 8*(d j (a
        0))^2*(a 0)*(a 1)^2*(b 0)*(ρinv)^3 - 8*(d j (a 0))^2*(a 0)*(b 0)*(b 1)^2*(ρinv)^3 + 8*(d j
        (a 0))*(d j (a 1))*(a 0)^3*(b 1)*(ρinv)^3 + 8*(d j (a 0))*(d j (a 1))*(a 0)*(b 0)^2*(b
        1)*(ρinv)^3 - 8*(d j (a 0))*(d j (a 1))*(a 0)*(b 1)*(ρinv)^2 - 8*(d j (a 0))*(d j (a 1))*(a
        1)^3*(b 0)*(ρinv)^3 - 8*(d j (a 0))*(d j (a 1))*(a 1)*(b 0)*(b 1)^2*(ρinv)^3 + 8*(d j (a
        0))*(d j (a 1))*(a 1)*(b 0)*(ρinv)^2 + 8*(d j (a 0))*(d j (b 0))*(a 0)^2*(a 1)^2*(ρinv)^3 +
        8*(d j (a 0))*(d j (b 0))*(a 0)^2*(b 1)^2*(ρinv)^3 - 8*(d j (a 0))*(d j (b 0))*(a 1)^2*(b
        0)^2*(ρinv)^3 - 8*(d j (a 0))*(d j (b 0))*(b 0)^2*(b 1)^2*(ρinv)^3 - 8*(d j (a 0))*(d j (b
        1))*(a 0)^3*(a 1)*(ρinv)^3 - 8*(d j (a 0))*(d j (b 1))*(a 0)*(a 1)*(b 0)^2*(ρinv)^3 + 8*(d j
        (a 0))*(d j (b 1))*(a 0)*(a 1)*(ρinv)^2 - 8*(d j (a 0))*(d j (b 1))*(a 1)^2*(b 0)*(b
        1)*(ρinv)^3 - 8*(d j (a 0))*(d j (b 1))*(b 0)*(b 1)^3*(ρinv)^3 + 8*(d j (a 0))*(d j (b
        1))*(b 0)*(b 1)*(ρinv)^2 + 8*(d j (a 1))^2*(a 0)^2*(a 1)*(b 1)*(ρinv)^3 + 8*(d j (a 1))^2*(a
        1)*(b 0)^2*(b 1)*(ρinv)^3 + 8*(d j (a 1))*(d j (b 0))*(a 0)^2*(b 0)*(b 1)*(ρinv)^3 + 8*(d j
        (a 1))*(d j (b 0))*(a 0)*(a 1)^3*(ρinv)^3 + 8*(d j (a 1))*(d j (b 0))*(a 0)*(a 1)*(b
        1)^2*(ρinv)^3 - 8*(d j (a 1))*(d j (b 0))*(a 0)*(a 1)*(ρinv)^2 + 8*(d j (a 1))*(d j (b
        0))*(b 0)^3*(b 1)*(ρinv)^3 - 8*(d j (a 1))*(d j (b 0))*(b 0)*(b 1)*(ρinv)^2 - 8*(d j (a
        1))*(d j (b 1))*(a 0)^2*(a 1)^2*(ρinv)^3 + 8*(d j (a 1))*(d j (b 1))*(a 0)^2*(b
        1)^2*(ρinv)^3 - 8*(d j (a 1))*(d j (b 1))*(a 1)^2*(b 0)^2*(ρinv)^3 + 8*(d j (a 1))*(d j (b
        1))*(b 0)^2*(b 1)^2*(ρinv)^3 + 8*(d j (b 0))^2*(a 0)*(a 1)^2*(b 0)*(ρinv)^3 + 8*(d j (b
        0))^2*(a 0)*(b 0)*(b 1)^2*(ρinv)^3 - 8*(d j (b 0))*(d j (b 1))*(a 0)^2*(a 1)*(b 0)*(ρinv)^3
        + 8*(d j (b 0))*(d j (b 1))*(a 0)*(a 1)^2*(b 1)*(ρinv)^3 + 8*(d j (b 0))*(d j (b 1))*(a
        0)*(b 1)^3*(ρinv)^3 - 8*(d j (b 0))*(d j (b 1))*(a 0)*(b 1)*(ρinv)^2 - 8*(d j (b 0))*(d j (b
        1))*(a 1)*(b 0)^3*(ρinv)^3 + 8*(d j (b 0))*(d j (b 1))*(a 1)*(b 0)*(ρinv)^2 - 8*(d j (b
        1))^2*(a 0)^2*(a 1)*(b 1)*(ρinv)^3 - 8*(d j (b 1))^2*(a 1)*(b 0)^2*(b 1)*(ρinv)^3) *
        two_half (K := K)

/-- A (5.23), corrected, in our componentwise reading and in the spin vector:
`m ∂ₜ(ρs) = -ρ(∇·P)s + ρ s × ∑ⱼ∂ⱼwⱼ - ρ ∑ⱼ Pⱼwⱼ`, with `wⱼ = ρ⁻¹∂ⱼ(ρs)`. As a bivector this is
`m ∂ₜ(ρS) = -ρ[(∇·P)S + S∧∇W + P·W]`: the printed (5.23) has the opposite sign on the right. It
follows from the spin equation (5.28) and the continuity equation (5.22). -/
theorem spin_balance {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V : K) (a b : Fin 2 → K) (h : PauliEq dt d m V a b) (ρinv : K)
    (hρ : rho a b * ρinv = 1) (i : Fin 3) :
    m • dt (rho a b * sv a b ρinv i) =
      -(rho a b * ∑ j, d j (flux (d j) a b * ρinv)) * sv a b ρinv i +
        rho a b * cross (sv a b ρinv) (fun k => ∑ j, d j (ρinv * d j (rho a b * sv a b ρinv k))) i -
        rho a b * ∑ j, flux (d j) a b * ρinv * (ρinv * d j (rho a b * sv a b ρinv i)) := by
  have hcont := density_continuity dt d m V a b h
  have hspin := spin_equation dt d m V a b h ρinv hρ i
  have hinner (D : Derivation ℝ K K) (x : K) :
      ρinv * D (rho a b * x) = D (rho a b) * ρinv * x + D x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination D x * hρ
  have e1 : ∑ j, d j (flux (d j) a b * ρinv) = ρinv * ∑ j, d j (flux (d j) a b) -
      ρinv ^ 2 * ∑ j, flux (d j) a b * d j (rho a b) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, deriv_inv _ hρ, smul_eq_mul, smul_eq_mul]
    ring
  have e2 : ∑ j, flux (d j) a b * ρinv * (ρinv * d j (rho a b * sv a b ρinv i)) =
      ρinv ^ 2 * (∑ j, flux (d j) a b * d j (rho a b)) * sv a b ρinv i +
        ∑ j, flux (d j) a b * ρinv * d j (sv a b ρinv i) := by
    simp only [hinner, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hw (k : Fin 3) : ∑ j, d j (ρinv * d j (rho a b * sv a b ρinv k)) =
      (∑ j, d j (d j (rho a b) * ρinv)) * sv a b ρinv k +
        (lap d (sv a b ρinv k) + ∑ j, d j (rho a b) * ρinv * d j (sv a b ρinv k)) := by
    simp only [hinner]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, lap, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : cross (sv a b ρinv) (fun k => ∑ j, d j (ρinv * d j (rho a b * sv a b ρinv k))) i =
      cross (sv a b ρinv) (fun k => lap d (sv a b ρinv k) +
        ∑ j, d j (rho a b) * ρinv * d j (sv a b ρinv k)) i := by
    simp only [hw]
    fin_cases i <;> simp [cross] <;> ring
  have hk : algebraMap ℝ K m * algebraMap ℝ K (1 / m) = 1 := by
    rw [← map_mul, mul_one_div_cancel hm, map_one]
  rw [e1, e2, e3, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  simp only [Algebra.smul_def] at hcont hspin ⊢
  linear_combination algebraMap ℝ K m * rho a b * hspin + algebraMap ℝ K m * sv a b ρinv i * hcont +
    (rho a b * cross (sv a b ρinv) (fun k => lap d (sv a b ρinv k) +
        ∑ j, d j (rho a b) * ρinv * d j (sv a b ρinv k)) i -
      rho a b * ∑ j, flux (d j) a b * ρinv * d j (sv a b ρinv i) -
      sv a b ρinv i * ∑ j, d j (flux (d j) a b)) * hk +
    sv a b ρinv i * (∑ j, d j (flux (d j) a b)) * hρ

/-- A (5.24), corrected, in our componentwise reading `P·W = ∑ⱼ PⱼWⱼ`:
`P·W = (P·∇ln ρ)S + (P·∇)S`, here in the spin vector; the printed
`2P·W = (∇ln ρ)P·S + 2(P·∇)S` lacks a factor `2` on its first term. -/
theorem p_dot_w {n : ℕ} (d : Fin n → Derivation ℝ K K) (P : Fin n → K) (ρ ρinv : K)
    (hρ : ρ * ρinv = 1) (s : K) :
    ∑ j, P j * (ρinv * d j (ρ * s)) = (∑ j, P j * (d j ρ * ρinv)) * s + ∑ j, P j * d j s := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (P j * d j s) * hρ

/-- A half angle: `c = cos(θ/2)` and `s = sin(θ/2)` as far as `D` sees them. -/
structure HalfAngle (D : Derivation ℝ K K) (θ c s : K) : Prop where
  hcs : c ^ 2 + s ^ 2 = 1
  dc : D c = -((1 / 2 : ℝ) • (s * D θ))
  ds : D s = (1 / 2 : ℝ) • (c * D θ)

/-- The spinor (4.22) in Euler angles, `R (cos(θ/2) e^{i(χ+φ)/2}, i sin(θ/2) e^{i(χ-φ)/2})`, with
`cθ, sθ` the half angles of `θ`, `cα, sα` of `χ + φ` and `cβ, sβ` of `χ - φ`. The paper writes
`ψ` for `χ` and omits `R`. -/
def eulerA (R cθ sθ cα sβ : K) : Fin 2 → K := ![R * cθ * cα, -(R * sθ * sβ)]

def eulerB (R cθ sθ sα cβ : K) : Fin 2 → K := ![R * cθ * sα, R * sθ * cβ]

/-- A (4.23) and (4.24): in Euler angles, `ρ = R²` and `ρ P = R² (∂χ + cos θ ∂φ)/2` along any
derivation, `cos θ = cθ² - sθ²`; with `∂ₜ`, `ρE_B = -flux ∂ₜ` gives (4.24). -/
theorem euler_flux (D : Derivation ℝ K K) (R χ φ θ cθ sθ cα sα cβ sβ : K)
    (hθ : HalfAngle D θ cθ sθ) (hα : HalfAngle D (χ + φ) cα sα) (hβ : HalfAngle D (χ - φ) cβ sβ) :
    rho (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) = R ^ 2 ∧
      flux D (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) =
        R ^ 2 * (1 / 2 : ℝ) • (D χ + (cθ ^ 2 - sθ ^ 2) * D φ) := by
  simp only [rho, flux, eulerA, eulerB, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · linear_combination R ^ 2 * cθ ^ 2 * hα.hcs + R ^ 2 * sθ ^ 2 * hβ.hcs + R ^ 2 * hθ.hcs
  · simp only [map_neg, Derivation.leibniz, smul_eq_mul, hα.dc, hα.ds, hβ.dc, hβ.ds, map_add,
      map_sub, Algebra.smul_def]
    linear_combination algebraMap ℝ K (1 / 2) * R ^ 2 * cθ ^ 2 * (D χ + D φ) * hα.hcs +
      algebraMap ℝ K (1 / 2) * R ^ 2 * sθ ^ 2 * (D χ - D φ) * hβ.hcs +
      algebraMap ℝ K (1 / 2) * R ^ 2 * D χ * hθ.hcs

/-- The spin density `ψ†σψ/R²` of the spinor (4.22) in Euler angles. -/
def eulerN (cθ sθ cα sα cβ sβ : K) : Fin 3 → K :=
  ![2 * (cθ * cα * -(sθ * sβ) + cθ * sα * (sθ * cβ)), 2 * (cθ * cα * (sθ * cβ) - cθ * sα * -(sθ *
      sβ)),
    (cθ * cα) ^ 2 + (cθ * sα) ^ 2 - (sθ * sβ) ^ 2 - (sθ * cβ) ^ 2]

/-- A (5.12): in Euler angles `(∂s)² = [(∂θ)² + sin²θ (∂φ)²]/4`, `sin θ = 2 cθ sθ`, so that
`Q₂ = [(∇θ)² + sin²θ (∇φ)²]/8m`. -/
theorem euler_spin (D : Derivation ℝ K K) (R Rinv χ φ θ cθ sθ cα sα cβ sβ : K) (hR : R * Rinv = 1)
    (hθ : HalfAngle D θ cθ sθ) (hα : HalfAngle D (χ + φ) cα sα) (hβ : HalfAngle D (χ - φ) cβ sβ) :
    ∑ i, D (sv (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) i) ^ 2 =
      (1 / 4 : ℝ) • (D θ ^ 2 + (2 * cθ * sθ) ^ 2 * D φ ^ 2) := by
  have hsv (i : Fin 3) : sv (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) i =
      (1 / 2 : ℝ) • eulerN cθ sθ cα sα cβ sβ i := by
    have hspin : spin (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) i =
        R ^ 2 * eulerN cθ sθ cα sα cβ sβ i := by
      fin_cases i <;> simp [spin, eulerA, eulerB, eulerN] <;> ring
    rw [sv, hspin]
    congr 1
    linear_combination (eulerN cθ sθ cα sα cβ sβ i * (R * Rinv + 1)) * hR
  have h2 : D (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap ℝ K) 2, Derivation.map_algebraMap]
  simp only [hsv]
  simp only [Derivation.map_smul, Fin.sum_univ_three, eulerN, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_neg, pow_two,
    Derivation.leibniz, smul_eq_mul, h2, mul_zero, add_zero, hθ.dc, hθ.ds, hα.dc, hα.ds, hβ.dc,
    hβ.ds]
  simp only [Algebra.smul_def, quarter]
  set h := algebraMap ℝ K (1 / 2)
  have hθc := hθ.hcs; have hαc := hα.hcs; have hβc := hβ.hcs
  linear_combination h^4 * (4*(4*(D φ)^2*cα^2*cβ^2*sθ^2 + 4*(D φ)^2*cα^2*sβ^2*sθ^2 + 4*(D
      φ)^2*cβ^2*sα^2*sθ^2 + 4*(D φ)^2*sα^2*sβ^2*sθ^2 - 4*(D φ)^2*sθ^2 + (D θ)^2*cα^4*sθ^2 + (D
      θ)^2*cα^2*cβ^2*cθ^2 - (D θ)^2*cα^2*cβ^2*sθ^2 + (D θ)^2*cα^2*cβ^2 + (D θ)^2*cα^2*cθ^2*sβ^2 +
      2*(D θ)^2*cα^2*sα^2*sθ^2 - (D θ)^2*cα^2*sβ^2*sθ^2 + (D θ)^2*cα^2*sβ^2 + (D θ)^2*cβ^4*sθ^2 + (D
      θ)^2*cβ^2*cθ^2*sα^2 - (D θ)^2*cβ^2*sα^2*sθ^2 + (D θ)^2*cβ^2*sα^2 + 2*(D θ)^2*cβ^2*sβ^2*sθ^2 +
      (D θ)^2*cθ^2*sα^2*sβ^2 + (D θ)^2*sα^4*sθ^2 - (D θ)^2*sα^2*sβ^2*sθ^2 + (D θ)^2*sα^2*sβ^2 + (D
      θ)^2*sβ^4*sθ^2)) * hθ.hcs +
      h^4 * (-4*(4*(D φ)^2*cβ^2*sθ^4 - 4*(D φ)^2*cβ^2*sθ^2 + 4*(D φ)^2*sβ^2*sθ^4 - 4*(D
      φ)^2*sβ^2*sθ^2 + (D θ)^2*cα^2*sθ^4 - (D θ)^2*cα^2*sθ^2 - 2*(D θ)^2*cβ^2*sθ^4 + 2*(D
      θ)^2*cβ^2*sθ^2 - (D θ)^2*cβ^2 + (D θ)^2*sα^2*sθ^4 - (D θ)^2*sα^2*sθ^2 - 2*(D θ)^2*sβ^2*sθ^4 +
      2*(D θ)^2*sβ^2*sθ^2 - (D θ)^2*sβ^2 + (D θ)^2*sθ^4 - (D θ)^2*sθ^2)) * hα.hcs +
      h^4 * (-4*(4*(D φ)^2*sθ^4 - 4*(D φ)^2*sθ^2 + (D θ)^2*cβ^2*sθ^4 - (D θ)^2*cβ^2*sθ^2 + (D
      θ)^2*sβ^2*sθ^4 - (D θ)^2*sβ^2*sθ^2 - (D θ)^2*sθ^4 + (D θ)^2*sθ^2 - (D θ)^2)) * hβ.hcs +
      h^2 * (2 * h + 1) * (4*(D φ)^2*cθ^2*sθ^2 + (D θ)^2) * two_half (K := K)

/-- A (5.13), the Pauli quantum Hamilton–Jacobi equation in Euler angles:
`(∂ₜχ + cos θ ∂ₜφ)/2 + P_B²/2m + Q₁ + Q₂ + V = 0`, with `P_B = (∇χ + cos θ ∇φ)/2` by (4.23).
The paper writes `ψ` for `χ`, and its case is `V = 0`; (5.12) gives `Q₂` in the angles
(`euler_spin`). -/
theorem pauli_qhj_euler {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V R Rinv χ φ θ cθ sθ cα sα cβ sβ : K) (hR : R * Rinv = 1)
    (hθ : HalfAngle dt θ cθ sθ) (hα : HalfAngle dt (χ + φ) cα sα) (hβ : HalfAngle dt (χ - φ) cβ sβ)
    (hθj : ∀ j, HalfAngle (d j) θ cθ sθ) (hαj : ∀ j, HalfAngle (d j) (χ + φ) cα sα)
    (hβj : ∀ j, HalfAngle (d j) (χ - φ) cβ sβ)
    (h : PauliEq dt d m V (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ)) :
    (1 / 2 : ℝ) • (dt χ + (cθ ^ 2 - sθ ^ 2) * dt φ) +
      (1 / (2 * m) : ℝ) • ∑ j, ((1 / 2 : ℝ) • (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ)) ^ 2 +
      Q₁ d m R Rinv + Q₂ d m (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) + V = 0 := by
  obtain ⟨hρ2, hft⟩ := euler_flux dt R χ φ θ cθ sθ cα sα cβ sβ hθ hα hβ
  have hρ : rho (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) * Rinv ^ 2 = 1 := by
    rw [hρ2]; linear_combination (R * Rinv + 1) * hR
  have q := pauli_qhj dt d m hm V _ _ h R Rinv (Rinv ^ 2) hρ2.symm hR hρ
  have hP (j : Fin n) : flux (d j) (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) * Rinv ^ 2 =
      (1 / 2 : ℝ) • (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ) := by
    rw [(euler_flux (d j) R χ φ θ cθ sθ cα sα cβ sβ (hθj j) (hαj j) (hβj j)).2]
    simp only [Algebra.smul_def]
    linear_combination algebraMap ℝ K (1 / 2) * (d j χ + (cθ ^ 2 - sθ ^ 2) * d j φ) *
      (R * Rinv + 1) * hR
  simp only [hP, hft] at q
  simp only [Algebra.smul_def] at q ⊢
  linear_combination (-1) * q - algebraMap ℝ K (1 / 2) * (dt χ + (cθ ^ 2 - sθ ^ 2) * dt φ) *
    (R * Rinv + 1) * hR

/-- A (5.17): with `P = (∂χ + κ∂φ)/2` and `E = -(∂ₜχ + κ∂ₜφ)/2`, `κ = cos θ`, and `∂ₜ` commuting
with `∂` on `χ` and `φ`, `∂ₜP + ∂E = [∂ₜκ ∂φ - ∂κ ∂ₜφ]/2`. -/
theorem torque_kinematic (dt D : Derivation ℝ K K) (χ φ κ : K) (hχ : dt (D χ) = D (dt χ))
    (hφ : dt (D φ) = D (dt φ)) :
    dt ((1 / 2 : ℝ) • (D χ + κ * D φ)) + D (-((1 / 2 : ℝ) • (dt χ + κ * dt φ))) =
      (1 / 2 : ℝ) • (dt κ * D φ - D κ * dt φ) := by
  simp only [map_add, map_neg, Derivation.leibniz, smul_eq_mul, hχ, hφ, Algebra.smul_def,
    Derivation.map_algebraMap]
  ring

/-- A (5.18), corrected: if `∂ₜPⱼ + ∂ⱼE = Tⱼ`, as (5.17) gives, and `E = P²/2m + Q` (5.14), then
`dPⱼ/dt = ∂ₜPⱼ + (P·∇)Pⱼ/m = -∂ⱼQ + Tⱼ + ∑ₖ Pₖ(∂ₖPⱼ - ∂ⱼPₖ)/m`, the last term `-(P × (∇ × P))ⱼ/m`
in three dimensions. The printed (5.18) has `-Tⱼ` and no curl term. -/
theorem torque {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (P : Fin n → K) (E Q : K) (T : Fin n → K) (hT : ∀ j, dt (P j) + d j E = T j)
    (hE : E = (1 / (2 * m) : ℝ) • ∑ k, P k ^ 2 + Q) (j : Fin n) :
    dt (P j) + (1 / m : ℝ) • ∑ k, P k * d k (P j) =
      -d j Q + T j + (1 / m : ℝ) • ∑ k, P k * (d k (P j) - d j (P k)) := by
  have h := hT j
  rw [hE] at h
  have hk : algebraMap ℝ K (1 / (2 * m)) * 2 = algebraMap ℝ K (1 / m) := by
    rw [← map_ofNat (algebraMap ℝ K) 2, ← map_mul]; congr 1; field_simp
  simp only [map_add, map_sum, pow_two, Derivation.leibniz, smul_eq_mul,
    Algebra.smul_def, Derivation.map_algebraMap, mul_zero, add_zero, ← two_mul, ← Finset.mul_sum,
        mul_sub, Finset.sum_sub_distrib] at h ⊢
  linear_combination h - (∑ k, P k * d j (P k)) * hk

/-- A (5.17) and (5.18) for the Pauli particle, corrected: if the spinor (4.22) in Euler angles
obeys the free Pauli equation, and `∂ₜ` commutes with each `∂ⱼ` on `χ` and `φ`, then
`P = (∇χ + cos θ ∇φ)/2` obeys `dPⱼ/dt = -∂ⱼQ + Tⱼ - (P × (∇ × P))ⱼ/m`, with `Q = Q₁ + Q₂ + V`
and `Tⱼ = [∂ₜ(cos θ) ∂ⱼφ - ∂ⱼ(cos θ) ∂ₜφ]/2` the `T` of (5.17). The printed (5.18) has `-Tⱼ` and
no curl term. -/
theorem torque_euler {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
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
            d j ((1 / 2 : ℝ) • (d k χ + (cθ ^ 2 - sθ ^ 2) * d k φ))) := by
  have hq := pauli_qhj_euler dt d m hm V R Rinv χ φ θ cθ sθ cα sα cβ sβ hR hθ hα hβ hθj hαj hβj h
  have hE : -((1 / 2 : ℝ) • (dt χ + (cθ ^ 2 - sθ ^ 2) * dt φ)) =
      (1 / (2 * m) : ℝ) • ∑ k, ((1 / 2 : ℝ) • (d k χ + (cθ ^ 2 - sθ ^ 2) * d k φ)) ^ 2 +
        (Q₁ d m R Rinv + Q₂ d m (eulerA R cθ sθ cα sβ) (eulerB R cθ sθ sα cβ) (Rinv ^ 2) + V) := by
    linear_combination (-1) * hq
  exact torque dt d m (fun k => (1 / 2 : ℝ) • (d k χ + (cθ ^ 2 - sθ ^ 2) * d k φ)) _ _
    (fun k => (1 / 2 : ℝ) • (dt (cθ ^ 2 - sθ ^ 2) * d k φ - d k (cθ ^ 2 - sθ ^ 2) * dt φ))
    (fun k => torque_kinematic dt (d k) χ φ _ (hχ k) (hφ k)) hE j

end Pauli

end DisCoLean.HileyCallaghan.Dynamics

end
