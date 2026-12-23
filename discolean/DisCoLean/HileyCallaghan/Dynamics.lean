import DisCoLean.HileyCallaghan.Dirac
import Mathlib.RingTheory.Derivation.Basic

/-! # The dynamics of the Schrödinger, Pauli and Dirac particles

The time evolution in B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach to quantum
mechanics A* (2010, [arXiv:1011.4031](https://arxiv.org/abs/1011.4031)), sections 2.4 to 2.6, 3.2
to 3.4 and 4.2, and *B* (2010, [arXiv:1011.4033](https://arxiv.org/abs/1011.4033)), sections 4.3
and 5.1.

**Fields.** The coefficients of an algebra-valued field are elements of a commutative `ℝ`-algebra
`K`, the ring of real fields on space-time, with derivations `∂ₜ` and `∂ⱼ : Derivation ℝ K K`.
This is purely algebraic: it assumes of real fields only that they form a commutative ring with
the product rule, which smooth functions satisfy. Where the derivations must commute (the
Laplacian of a product) this is a hypothesis. The polar form `ψ = R e^{eS}` is the hypothesis
`Polar`: elements `c, s` with `c² + s² = 1`, `a = R c`, `b = R s`, and the chain rule
`∂c = -s ∂S`, `∂s = c ∂S`, which `cos S` and `sin S` satisfy. A field `a + b e` of `C(0,1)` has
derivative `∂a + ∂b e`, taken coefficientwise.

**What is assumed and what is derived.**
* (2.10) and (2.11), which the paper calls its "defining dynamical equations", are together
  equivalent to the wave equation `i ∂ₜΦ = H Φ` and its conjugate (`defining_iff`), in any real
  algebra with `i` central, for `Φ_L = w ε` and `Φ_R = ε u` with `w, u` units, and with `∂ₜΦ_L`
  and `HΦ_L` in the left ideal of `ε` and `∂ₜΦ_R` and `Φ_R H` in its right ideal; nothing is
  assumed of `H` beyond that. So these papers assume the Schrödinger and Pauli equations:
  (2.10) and (2.11) are their sum and difference after multiplying by `Φ̃`. B assumes the Dirac
  equation outright, as (5.1) and (5.2). This does not rule out another derivation of them.
* Granting the Schrödinger equation and the polar form, the quantum potential follows: the
  quantum Hamilton–Jacobi equation (3.10) holds with `Q = -∇²R/2mR` (`hamilton_jacobi`, and
  `hamilton_jacobi_Q` where `R` is invertible), and so does the continuity equation
  `∂ₜρ + ∇·(ρ∇S/m) = 0` (`liouville`), which is what the paper reads off the Liouville equation
  (3.11). These are derived, by the computation of Madelung and Bohm, and are consequences of the
  Schrödinger equation, not equivalent to it. Only `liouville` takes `m ≠ 0`, to cancel the `2m`
  of the Hamiltonian; the Hamilton–Jacobi theorems hold for every `m`, where at `m = 0` Lean's
  `1/0 = 0` makes their kinetic and quantum terms vanish.
* For the free Pauli particle of A section 5, whose Hamiltonian acts on each component, the
  Liouville equation (5.22) is the sum of those of the two components (`pauli_liouville`). The
  rest of section 5, the Pauli quantum Hamilton–Jacobi, spin and torque equations, is left out.
* B's energy constraint (5.3)–(5.4) follows from the Dirac equation `i D Φ_L = m Φ_L` for any `D`
  with `D² = □` (`klein_gordon`); that the Dirac operator of `C(1,3)` squares to `□` is the
  separate theorem `dirac_sq`.

**Errors as printed.**
* (2.7) with `α = 1/2` gives `P^j = ∂^jS`, the first half of A (3.6), but with `∂^j = -∂ⱼ` as
  section 2.4 says that is `P = -∇S`, not the `P = ∇S` of the second half of (3.6)
  (`momentum`). The energy (2.8) gives `E = -∂ₜS` as (3.8) prints (`energy`).
* The current (3.12), `mJᵢ = (∂ᵢΦ_L)Φ̃_L + Φ_L(∂ᵢΦ̃_L)`, is `∂ᵢ(Φ_LΦ̃_L) = ∂ᵢρ`, not the phase
  current `ρ∂ᵢS` that (3.13) to (3.15) go on to use (`current_printed`): with `R = 1` and
  `S = x` it vanishes, while `ρ∂ₓS = 1`.
* (4.17) gives `ρ P_B = -(ρ₁ ∇S₁ + ρ₂ ∇S₂)`, not the `+` of (4.18) (`phase_current`).
* In B, (4.9), `2iT^{00} = ψ†∂₀ψ - (∂₀ψ†)ψ`, gives `T^{00} = +∑ R_j² ∂ₜS_j`, while the paper
  prints `T^{00} = i∑(ψ*∂₀ψ - ψ∂₀ψ*) = -∑ R_j² ∂ₜS_j`, whose middle term is in fact
  `-2∑ R_j² ∂ₜS_j`; likewise `T^{k0} = -i∑(ψ*∂_kψ - ψ∂_kψ*)` is `2∑ R_j² ∂_kS_j`, not
  `∑ R_j² ∇S_j`. That display also sums over `j = 1, 2, 3` rather than the four components, and
  writes `T^{k0}` where (4.9) gives `T^{0k}`, as (4.12) does.
* In B (4.11), the printed `A₀` has the `f ↔ g` term with the opposite sign to the other three
  components and to the paper's own `T^{00}` in terms of `ψ` (`tensor`, `tensor_printed`).
* The operators (2.9) and of B section 5.1 square to `∇²` for `C(3,0)` and to `□ = ∂₀² - ∇²` for
  `C(1,3)` (`dirac_sq`), so the defect of section 6.1 of the 2011 paper is not in A or B, which use
  `H = p²/2m + V` for the Schrödinger particle rather than a Dirac operator of `C(0,1)`.
-/

open CliffordAlgebra

noncomputable section

namespace DisCoLean.HileyCallaghan.Dynamics

/-! ## (2.10) and (2.11) are the wave equation -/

/-- A (2.10)–(2.11): with `Φ_L = w ε` and `Φ_R = ε u` for units `w, u` (where `ρ ≠ 0`), the two
defining equations hold exactly when `i ∂ₜΦ_L = H→ Φ_L` and `i ∂ₜΦ_R = -Φ_R H←`. Here `a = ∂ₜΦ_L`,
`h = H→ Φ_L` lie in the left ideal and `b = ∂ₜΦ_R`, `k = Φ_R H←` in the right ideal; nothing is
assumed of the Hamiltonian. -/
theorem defining_iff {A : Type*} [Ring A] [Algebra ℝ A] (i ε : A) (w u : Aˣ)
    (hi : ∀ x, i * x = x * i) (a b h k : A) (ha : a * ε = a) (hh : h * ε = h) (hb : ε * b = b)
    (hk : ε * k = k) :
    (i * (a * (ε * u) + (w * ε) * b) = h * (ε * u) - (w * ε) * k ∧
      i * (a * (ε * u) - (w * ε) * b) = h * (ε * u) + (w * ε) * k) ↔
    (i * a = h ∧ i * b = -k) := by
  have hc : i * ((w * ε) * b) = (w * ε) * (i * b) := by
    rw [← mul_assoc, hi (w * ε), mul_assoc]
  have e1 : i * (a * (ε * u) + (w * ε) * b) - (h * (ε * u) - (w * ε) * k) =
      (i * a - h) * (ε * u) + (w * ε) * (i * b + k) := by
    rw [mul_add, ← mul_assoc i a, hc]; noncomm_ring
  have e2 : i * (a * (ε * u) - (w * ε) * b) - (h * (ε * u) + (w * ε) * k) =
      (i * a - h) * (ε * u) - (w * ε) * (i * b + k) := by
    rw [mul_sub, ← mul_assoc i a, hc]; noncomm_ring
  have half : ∀ p q : A, p + q = 0 → p - q = 0 → p = 0 ∧ q = 0 := fun p q h1 h2 =>
    ⟨by rw [show p = (1 / 2 : ℝ) • ((p + q) + (p - q)) by module, h1, h2]; simp,
     by rw [show q = (1 / 2 : ℝ) • ((p + q) - (p - q)) by module, h1, h2]; simp⟩
  rw [← sub_eq_zero, e1, ← sub_eq_zero (a := i * (a * (ε * u) - (w * ε) * b)), e2]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hX, hY⟩ := half _ _ h1 h2
    have hX' : (i * a - h) * ε = 0 := by
      have := congrArg (· * (↑u⁻¹ : A)) hX
      simpa [mul_assoc] using this
    have hY' : ε * (i * b + k) = 0 := by
      have := congrArg ((↑w⁻¹ : A) * ·) hY
      simpa [← mul_assoc] using this
    constructor
    · rw [← sub_eq_zero, ← hX', sub_mul, mul_assoc, ha, hh]
    · rw [eq_neg_iff_add_eq_zero, ← hY', mul_add, ← mul_assoc, ← hi ε, mul_assoc, hb, hk]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

/-! ## The Schrödinger particle (A, section 3) -/

section Schrodinger

variable {K : Type*} [CommRing K] [Algebra ℝ K]

/-- `C(0,1)` over the ring of real fields. -/
abbrev C01 (K : Type*) [CommRing K] := Cl (fun _ : Fin 1 => (-1 : K))

/-- The generator `e`, with `e² = -1`, which the paper writes for `i`. -/
def ê : C01 K := e _ 0

/-- The field `a + b e`. -/
def Φ (a b : K) : C01 K := a • 1 + b • ê

/-- The matrix `J = [[0, -1], [1, 0]]`, a square root of `-1`. -/
def J : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]

/-- `C(0,1) → M₂(K)`, sending `e` to `J`: it recovers the coefficients of `a + b e`. -/
def toMat : C01 K →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  CliffordAlgebra.lift _ ⟨(LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K).smulRight J, fun v => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, QuadraticMap.weightedSumSquares_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.algebraMap_matrix_apply]⟩

omit [Algebra ℝ K] in
theorem toMat_Φ (a b : K) : toMat (Φ a b) = !![a, -b; b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, Φ, ê, e, J]

omit [Algebra ℝ K] in
theorem Φ_inj {a b c d : K} : Φ a b = Φ c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h' := congrArg toMat h
  rw [toMat_Φ, toMat_Φ] at h'
  exact ⟨by simpa using congrFun (congrFun h' 0) 0, by simpa using congrFun (congrFun h' 1) 0⟩

omit [Algebra ℝ K] in
theorem Φ_mul (x y a b : K) : Φ x y * Φ a b = Φ (x * a - y * b) (x * b + y * a) := by
  simp only [Φ, ê, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, e_mul_self]
  simp only [sub_smul, add_smul, neg_smul, one_smul]
  module

omit [Algebra ℝ K] in
theorem conj_Φ (a b : K) : conj _ (Φ a b) = Φ a (-b) := by
  simp only [Φ, ê, conj_apply, map_add, map_smul, map_one, involute_e, reverse.map_one,
    map_neg, reverse_e, smul_neg, neg_smul]

omit [Algebra ℝ K] in
theorem Φ_add (a b c d : K) : Φ a b + Φ c d = Φ (a + c) (b + d) := by
  simp only [Φ, add_smul]; abel

omit [Algebra ℝ K] in
theorem Φ_sub (a b c d : K) : Φ a b - Φ c d = Φ (a - c) (b - d) := by
  simp only [Φ, sub_smul]; abel

theorem Φ_smul (r : ℝ) (a b : K) : r • Φ a b = Φ (r • a) (r • b) := by
  simp only [Φ, smul_add, smul_assoc]

omit [Algebra ℝ K] in
theorem ê_eq : (ê : C01 K) = Φ 0 1 := by simp [Φ]

omit [Algebra ℝ K] in
theorem smul_one_eq (x : K) : (x • 1 : C01 K) = Φ x 0 := by simp [Φ]

omit [Algebra ℝ K] in
theorem Φ_neg (a b : K) : -Φ a b = Φ (-a) (-b) := by simp only [Φ, neg_smul]; abel

theorem half_mul_two : algebraMap ℝ K (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℝ K) 2, ← map_mul]; norm_num

/-- The polar form `a + b e = R (c + s e)`, with `c = cos S` and `s = sin S` as far as the
derivation `D` sees them. -/
structure Polar (D : Derivation ℝ K K) (a b R S c s : K) : Prop where
  ha : a = R * c
  hb : b = R * s
  hcs : c ^ 2 + s ^ 2 = 1
  dc : D c = -(s * D S)
  ds : D s = c * D S

theorem Polar.da {D : Derivation ℝ K K} {a b R S c s : K} (hp : Polar D a b R S c s) :
    D a = c * D R - R * s * D S := by
  rw [hp.ha, Derivation.leibniz, hp.dc, smul_eq_mul, smul_eq_mul]; ring

theorem Polar.db {D : Derivation ℝ K K} {a b R S c s : K} (hp : Polar D a b R S c s) :
    D b = s * D R + R * c * D S := by
  rw [hp.hb, Derivation.leibniz, hp.ds, smul_eq_mul, smul_eq_mul]; ring

/-- The phase current `a ∂b - b ∂a = R² ∂S`. -/
theorem Polar.phase {D : Derivation ℝ K K} {a b R S c s : K} (hp : Polar D a b R S c s) :
    a * D b - b * D a = R ^ 2 * D S := by
  rw [hp.da, hp.db, hp.ha, hp.hb]; linear_combination R ^ 2 * D S * hp.hcs

theorem Polar.sq {D : Derivation ℝ K K} {a b R S c s : K} (hp : Polar D a b R S c s) :
    a ^ 2 + b ^ 2 = R ^ 2 := by
  rw [hp.ha, hp.hb]; linear_combination R ^ 2 * hp.hcs

theorem Polar.dsq {D : Derivation ℝ K K} {a b R S c s : K} (hp : Polar D a b R S c s) :
    a * D a + b * D b = R * D R := by
  rw [hp.da, hp.db, hp.ha, hp.hb]; linear_combination R * D R * hp.hcs

/-- `c ∂²a + s ∂²b = ∂²R - R (∂S)²`. -/
theorem Polar.dd {D : Derivation ℝ K K} {a b R S c s : K} (hp : Polar D a b R S c s) :
    c * D (D a) + s * D (D b) = D (D R) - R * D S ^ 2 := by
  rw [hp.da, hp.db]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, hp.dc, hp.ds]
  linear_combination (D (D R) - R * D S ^ 2) * hp.hcs

/-- The Laplacian `∇² = ∑ ∂ⱼ²`. -/
def lap {n : ℕ} (d : Fin n → Derivation ℝ K K) (f : K) : K := ∑ j, d j (d j f)

/-- The Hamiltonian `H f = -∇²f/2m + V f`, acting on each real coefficient. -/
def ham {n : ℕ} (d : Fin n → Derivation ℝ K K) (m : ℝ) (V f : K) : K :=
  -((1 / (2 * m) : ℝ) • lap d f) + V * f

/-- Section 3.1: the Schrödinger equation `e ∂ₜΦ = H Φ` in `C(0,1)` is the pair of real equations
`-∂ₜb = H a` and `∂ₜa = H b`. -/
theorem schrodinger_iff {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V a b : K) :
    ê * Φ (dt a) (dt b) = Φ (ham d m V a) (ham d m V b) ↔
      -dt b = ham d m V a ∧ dt a = ham d m V b := by
  rw [ê_eq, Φ_mul, Φ_inj]; simp only [zero_mul, one_mul, zero_sub, zero_add]

/-- The continuity equation that A reads off the Liouville equation (3.11): the Schrödinger
equation gives `∂ₜρ + ∑ ∂ⱼ(ρ ∂ⱼS)/m = 0`, with `ρ = R²`. This is local conservation of
probability for a wave with a smooth spatial phase, without dividing by `R`; it is weaker than
(3.11) itself, the commutator identity, and says nothing of the integral of `ρ`. -/
theorem liouville {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V a b R S c s : K) (hp : ∀ j, Polar (d j) a b R S c s)
    (hsq : a ^ 2 + b ^ 2 = R ^ 2) (h1 : -dt b = ham d m V a) (h2 : dt a = ham d m V b) :
    dt (R ^ 2) + (1 / m : ℝ) • ∑ j, d j (R ^ 2 * d j S) = 0 := by
  have hsum : ∑ j, d j (R ^ 2 * d j S) = a * lap d b - b * lap d a := by
    simp only [lap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (hp j).phase, map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hk : algebraMap ℝ K (1 / (2 * m)) * 2 = algebraMap ℝ K (1 / m) := by
    rw [← map_ofNat (algebraMap ℝ K) 2, ← map_mul]; congr 1; field_simp
  rw [hsum, ← hsq, sq, sq, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul, h2, show dt b = -ham d m V a by rw [← h1, neg_neg]]
  simp only [ham, Algebra.smul_def]
  linear_combination (-(a * lap d b - b * lap d a)) * hk

/-- (3.10), the quantum Hamilton–Jacobi equation: the Schrödinger equation gives
`R (∂ₜS + ∑ (∂ⱼS)²/2m + V) - ∇²R/2m = 0`, i.e. `∂ₜS + (∇S)²/2m + Q + V = 0` with the quantum
potential `Q = -∇²R/2mR` wherever `R` is invertible. -/
theorem hamilton_jacobi {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V a b R S c s : K) (hp : ∀ j, Polar (d j) a b R S c s) (hpt : Polar dt a b R S c s)
    (h1 : -dt b = ham d m V a) (h2 : dt a = ham d m V b) :
    R * (dt S + (1 / (2 * m) : ℝ) • ∑ j, d j S ^ 2 + V) - (1 / (2 * m) : ℝ) • lap d R = 0 := by
  have hc : c * lap d a + s * lap d b = lap d R - R * ∑ j, d j S ^ 2 := by
    simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      (hp _).dd]
  have e : -(c * dt b) + s * dt a = c * ham d m V a + s * ham d m V b := by
    linear_combination c * h1 + s * h2
  rw [hpt.da, hpt.db] at e
  simp only [ham, Algebra.smul_def] at e ⊢
  linear_combination (-1) * e + algebraMap ℝ K (1 / (2 * m)) * hc -
    (R * dt S + V * R) * hpt.hcs - c * V * hpt.ha - s * V * hpt.hb

theorem hamilton_jacobi_Q {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (V a b R S c s Rinv : K) (hR : R * Rinv = 1) (hp : ∀ j, Polar (d j) a b R S c s)
    (hpt : Polar dt a b R S c s) (h1 : -dt b = ham d m V a) (h2 : dt a = ham d m V b) :
    dt S + (1 / (2 * m) : ℝ) • ∑ j, d j S ^ 2 + (-(1 / (2 * m) : ℝ) • lap d R * Rinv) + V = 0 := by
  have hj := hamilton_jacobi dt d m V a b R S c s hp hpt h1 h2
  simp only [Algebra.smul_def, map_neg] at hj ⊢
  linear_combination Rinv * hj -
    (dt S + algebraMap ℝ K (1 / (2 * m)) * ∑ j, d j S ^ 2 + V) * hR

/-- (2.7) with `α = 1/2` and the `∂^j = -∂ⱼ` of section 2.4: `ρ P^j = -e/2 [(∂^jΦ)Φ̃ - Φ(∂^jΦ̃)]`
is `-R² ∂ⱼS`. So `P^j = ∂^jS` as A (3.6) says, but `P = -∇S`, against the `P = ∇S` it gives
beside it. -/
theorem momentum (D : Derivation ℝ K K) (a b R S c s : K) (hp : Polar D a b R S c s) :
    -ê * ((1 / 2 : ℝ) • (Φ (-D a) (-D b) * conj _ (Φ a b) - Φ a b * conj _ (Φ (-D a) (-D b)))) =
      (-(R ^ 2 * D S)) • 1 := by
  rw [conj_Φ, conj_Φ, Φ_mul, Φ_mul, Φ_sub, Φ_smul, ê_eq, Φ_neg, Φ_mul, smul_one_eq, Φ_inj]
  simp only [Algebra.smul_def]
  constructor
  · linear_combination (-2 * algebraMap ℝ K (1 / 2)) * hp.phase - R ^ 2 * D S * half_mul_two (K := K)
  · ring

/-- (2.8) with `α = 1/2` and `∂^0 = ∂ₜ`: `ρ E = e/2 [(∂ₜΦ)Φ̃ - Φ(∂ₜΦ̃)] = -R² ∂ₜS`, so
`E = -∂ₜS` as (3.8) says. -/
theorem energy (D : Derivation ℝ K K) (a b R S c s : K) (hp : Polar D a b R S c s) :
    ê * ((1 / 2 : ℝ) • (Φ (D a) (D b) * conj _ (Φ a b) - Φ a b * conj _ (Φ (D a) (D b)))) =
      (-(R ^ 2 * D S)) • 1 := by
  rw [conj_Φ, conj_Φ, Φ_mul, Φ_mul, Φ_sub, Φ_smul, ê_eq, Φ_mul, smul_one_eq, Φ_inj]
  simp only [Algebra.smul_def]
  constructor
  · linear_combination (-2 * algebraMap ℝ K (1 / 2)) * hp.phase - R ^ 2 * D S * half_mul_two (K := K)
  · ring

/-- A (3.12) as printed: `(∂Φ)Φ̃ + Φ(∂Φ̃)` is `∂(R²)`, the gradient of the density, not
`ρ ∂S`. -/
theorem current_printed (D : Derivation ℝ K K) (a b R S c s : K) (hp : Polar D a b R S c s) :
    Φ (D a) (D b) * conj _ (Φ a b) + Φ a b * conj _ (Φ (D a) (D b)) = (D (R ^ 2)) • 1 := by
  rw [conj_Φ, conj_Φ, Φ_mul, Φ_mul, Φ_add, smul_one_eq, Φ_inj, sq, Derivation.leibniz,
    smul_eq_mul]
  constructor
  · linear_combination 2 * hp.dsq
  · ring

/-- The phase current of one complex component `ψ = a + i b`: `i[(∂ψ)ψ* - (∂ψ*)ψ] = -2 R² ∂S`.
Summed over the components, this is A (4.17) and gives `ρ P_B = -(ρ₁∇S₁ + ρ₂∇S₂)`, against
(4.18); and it gives B's `i∑(ψ*∂₀ψ - ψ∂₀ψ*) = -2∑R²∂ₜS` and `-i∑(ψ*∂ₖψ - ψ∂ₖψ*) = 2∑R²∂ₖS`. -/
theorem phase_current (D : Derivation ℝ K K) (a b R S c s : K) (hp : Polar D a b R S c s) :
    ê * (Φ (D a) (D b) * conj _ (Φ a b) - conj _ (Φ (D a) (D b)) * Φ a b) =
      (-(2 * (R ^ 2 * D S))) • 1 := by
  rw [conj_Φ, conj_Φ, Φ_mul, Φ_mul, Φ_sub, ê_eq, Φ_mul, smul_one_eq, Φ_inj]
  constructor
  · linear_combination (-2) * hp.phase
  · ring

/-- A (5.22), the Liouville equation of the free Pauli particle: with `H = -∇²/2m` as in
section 5.1 (here `H = -∇²/2m + V` with a common scalar `V`, the paper's case being `V = 0`), each
component `ψᵢ = Rᵢ e^{iSᵢ}` of the spinor obeys the Schrödinger equation, and
`ρ = R₁² + R₂²` with `ρ P = R₁² ∇S₁ + R₂² ∇S₂` obeys `∂ₜρ + ∇·(ρ P/m) = 0`. -/
theorem pauli_liouville {n : ℕ} (dt : Derivation ℝ K K) (d : Fin n → Derivation ℝ K K) (m : ℝ)
    (hm : m ≠ 0) (V a₁ b₁ R₁ S₁ c₁ s₁ a₂ b₂ R₂ S₂ c₂ s₂ : K)
    (hp₁ : ∀ j, Polar (d j) a₁ b₁ R₁ S₁ c₁ s₁) (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = R₁ ^ 2)
    (hp₂ : ∀ j, Polar (d j) a₂ b₂ R₂ S₂ c₂ s₂) (hsq₂ : a₂ ^ 2 + b₂ ^ 2 = R₂ ^ 2)
    (h₁ : -dt b₁ = ham d m V a₁) (h₂ : dt a₁ = ham d m V b₁)
    (h₃ : -dt b₂ = ham d m V a₂) (h₄ : dt a₂ = ham d m V b₂) :
    dt (R₁ ^ 2 + R₂ ^ 2) + (1 / m : ℝ) • ∑ j, d j (R₁ ^ 2 * d j S₁ + R₂ ^ 2 * d j S₂) = 0 := by
  simp only [map_add, Finset.sum_add_distrib, smul_add]
  linear_combination liouville dt d m hm V a₁ b₁ R₁ S₁ c₁ s₁ hp₁ hsq₁ h₁ h₂ +
    liouville dt d m hm V a₂ b₂ R₂ S₂ c₂ s₂ hp₂ hsq₂ h₃ h₄

end Schrodinger

/-! ## Dirac operators and the energy constraint -/

/-- A (2.9) and B section 5.1: `D = ∑ γ_μ ∂_μ` squares to `∑ γ_μ² ∂_μ²`, i.e. `∇²` in `C(3,0)` and
`□ = ∂₀² - ∇²` in `C(1,3)`, for `∂_μ` that commute with each other and with the generators. -/
theorem dirac_sq {A : Type*} [Ring A] [Algebra ℝ A] {n : ℕ} (γ d : Fin n → A) (q : Fin n → ℝ)
    (hγ : ∀ i, γ i * γ i = algebraMap ℝ A (q i)) (hanti : ∀ i j, i ≠ j → γ j * γ i = -(γ i * γ j))
    (hd : ∀ i j, d i * d j = d j * d i) (hγd : ∀ i j, d j * γ i = γ i * d j) :
    (∑ i, γ i * d i) * (∑ i, γ i * d i) = ∑ i, q i • (d i * d i) := by
  have reorder (i j) : γ i * d i * (γ j * d j) = γ i * γ j * (d i * d j) := by
    rw [mul_assoc, ← mul_assoc (d i), hγd j i]; simp only [mul_assoc]
  simp only [Finset.sum_mul_sum, ← Finset.sum_product', reorder]
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag, Finset.sum_involution (s := Finset.offDiag _) fun p _ => p.swap]
  · simp [hγ, Algebra.smul_def]
  · rintro ⟨i, j⟩ hij
    have hne := (Finset.mem_offDiag.1 hij).2.2
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hanti i j hne, hd j i]; simp
  · rintro ⟨i, j⟩ h _ hij
    exact (Finset.mem_offDiag.1 h).2.2 (congrArg Prod.snd hij)
  · simp +contextual [eq_comm]
  · simp

/-- B (5.1) to (5.4): if `i D Φ_L = m Φ_L` and `i Φ_R D = -m Φ_R`, for `D² = □` and `i` central with
`i² = -1`, then `□Φ_L = -m²Φ_L` and `Φ_R □ = -m² Φ_R`, so that the sum (5.3) and the difference
(5.4) hold. This is a formal version: operators and fields are elements of one ring, `D` acting
by multiplication on either side, rather than a derivative acting on fields. It assumes `D² = □`
rather than deriving it: that is `dirac_sq`, a separate theorem. -/
theorem klein_gordon {A : Type*} [Ring A] [Algebra ℝ A] (i D box ΦL ΦR : A) (m : ℝ)
    (hi : ∀ x, i * x = x * i) (hii : i * i = -1) (hD : D * D = box)
    (hL : i * (D * ΦL) = m • ΦL) (hR : i * (ΦR * D) = -(m • ΦR)) :
    (box * ΦL) * ΦR + ΦL * (ΦR * box) + (2 * m ^ 2) • (ΦL * ΦR) = 0 ∧
      ΦL * (ΦR * box) - (box * ΦL) * ΦR = 0 := by
  set M := algebraMap ℝ A m with hM
  have hMx (x : A) : M * x = x * M := Algebra.commutes m x
  simp only [Algebra.smul_def] at hL hR ⊢
  rw [← hM] at hL hR
  have dL : D * ΦL = -(i * (M * ΦL)) := by
    rw [← hL, ← mul_assoc, hii]; simp
  have dR : ΦR * D = i * (M * ΦR) := by
    have : i * (i * (ΦR * D)) = -(ΦR * D) := by rw [← mul_assoc, hii]; simp
    rw [hR, mul_neg] at this
    exact (neg_inj.1 this).symm
  have hMi (x : A) : M * (i * x) = i * (M * x) := by
    rw [← mul_assoc, hMx i, mul_assoc]
  have bL : box * ΦL = -(M * M * ΦL) := by
    rw [← hD, mul_assoc, dL, mul_neg, ← mul_assoc, ← hi D, mul_assoc, ← mul_assoc D, ← hMx D,
      mul_assoc, dL, mul_neg, mul_neg, hMi, ← mul_assoc i i, hii]
    noncomm_ring
  have bR : ΦR * box = -(M * M * ΦR) := by
    rw [← hD, ← mul_assoc, dR, mul_assoc, mul_assoc, dR, hMi, ← mul_assoc i i, hii]
    noncomm_ring
  rw [bL, bR, map_mul, map_ofNat, map_pow, ← hM, sq]
  have h3 : ΦL * (M * M * ΦR) = M * M * (ΦL * ΦR) := by
    calc ΦL * (M * M * ΦR) = (ΦL * (M * M)) * ΦR := by noncomm_ring
      _ = (M * M * ΦL) * ΦR := by
        rw [← mul_assoc, ← hMx ΦL, mul_assoc M ΦL M, ← hMx ΦL, ← mul_assoc]
      _ = _ := by noncomm_ring
  constructor
  · rw [mul_neg, h3]; noncomm_ring
  · rw [mul_neg, h3]; noncomm_ring

/-! ## The energy-momentum tensor of the Dirac particle (B, section 4.3) -/

section Tensor

variable {K : Type*} [CommRing K] [Algebra ℝ K]

/-- The metric `(1, -1, -1, -1)` in the ring of fields. -/
def qK : Fin 4 → K := ![1, -1, -1, -1]

omit [Algebra ℝ K] in
@[simp] theorem qK_0 : qK (K := K) 0 = 1 := rfl
omit [Algebra ℝ K] in
@[simp] theorem qK_1 : qK (K := K) 1 = -1 := rfl
omit [Algebra ℝ K] in
@[simp] theorem qK_2 : qK (K := K) 2 = -1 := rfl
omit [Algebra ℝ K] in
@[simp] theorem qK_3 : qK (K := K) 3 = -1 := rfl

/-- The even element `φ_L` of B (3.3), with coefficients fields. -/
def φK (a b c d f g h n : K) : Cl (qK (K := K)) :=
  a • 1 + b • (e qK 1 * e qK 2) + c • (e qK 2 * e qK 3) + d • (e qK 1 * e qK 3) +
    f • (e qK 0 * e qK 1) + g • (e qK 0 * e qK 2) + h • (e qK 0 * e qK 3) +
    n • (e qK 0 * (e qK 1 * (e qK 2 * e qK 3)))

/-- `x ∂y - y ∂x`. -/
def w (D : Derivation ℝ K K) (x y : K) : K := x * D y - y * D x

/-- The components of `(∂φ_L) γ₀₁₂ φ_R - φ_L γ₀₁₂ (∂φ_R) = ∑ A_i γ_i`, as computed. -/
def A (D : Derivation ℝ K K) (a b c d f g h n : K) : Fin 4 → K :=
  ![-2 * (w D a b + w D c d - w D f g + w D h n), -2 * (w D a g + w D b f + w D c h + w D d n),
    2 * (w D a f - w D b g - w D c n + w D d h), 2 * (w D a n - w D b h + w D c f - w D d g)]

/-- B (4.11): `φ_L ↔∂ γ₀₁₂ φ_R` is a vector with components `A`. The printed `A₁, A₂, A₃` are
`-A/2` (`tensor_printed_spatial`); the printed `A₀` is not (`tensor_printed`). -/
theorem tensor (D : Derivation ℝ K K) (a b c d f g h n : K) :
    φK (D a) (D b) (D c) (D d) (D f) (D g) (D h) (D n) *
        (e qK 0 * (e qK 1 * e qK 2)) * conj qK (φK a b c d f g h n) -
      φK a b c d f g h n * (e qK 0 * (e qK 1 * e qK 2)) *
        conj qK (φK (D a) (D b) (D c) (D d) (D f) (D g) (D h) (D n)) =
      ∑ i, A D a b c d f g h n i • e qK i := by
  simp only [φK, A, w, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  cl_auto [qK_0, qK_1, qK_2, qK_3]

/-- The printed `A₀ = -(a↔b + c↔d + f↔g + h↔n)` is no constant multiple of the computed one:
the `f↔g` term has the wrong sign. -/
theorem tensor_printed : ¬ ∃ k : ℝ, ∀ a b c d f g h n da db dc dd df dg dh dn : ℝ,
    -2 * ((a * db - b * da) + (c * dd - d * dc) - (f * dg - g * df) + (h * dn - n * dh)) =
      k * ((a * db - b * da) + (c * dd - d * dc) + (f * dg - g * df) + (h * dn - n * dh)) := by
  rintro ⟨k, hk⟩
  have h1 := hk 1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0
  have h2 := hk 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0 0
  norm_num at h1 h2
  linarith

/-- `x ↔∂ y = (∂x)y - x∂y`, as A (2.6) writes it. -/
def lr (D : Derivation ℝ K K) (x y : K) : K := D x * y - x * D y

/-- B (4.11) as printed: `A₁ = -(a↔g + b↔f + c↔h + d↔n)`, `A₂ = a↔f - b↔g - c↔n + d↔h` and
`A₃ = a↔n - b↔h + c↔f - d↔g`, each `-1/2` times the computed component. -/
theorem tensor_printed_spatial (D : Derivation ℝ K K) (a b c d f g h n : K) :
    A D a b c d f g h n 1 = -2 * -(lr D a g + lr D b f + lr D c h + lr D d n) ∧
      A D a b c d f g h n 2 = -2 * (lr D a f - lr D b g - lr D c n + lr D d h) ∧
      A D a b c d f g h n 3 = -2 * (lr D a n - lr D b h + lr D c f - lr D d g) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [A, w, lr] <;> ring

end Tensor

end DisCoLean.HileyCallaghan.Dynamics

end
