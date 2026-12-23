import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # Hamilton's equations and Schrödinger's equation

M. A. de Gosson and B. J. Hiley, *Imprints of the quantum world in classical mechanics* (2011,
[arXiv:1001.4632v2](https://arxiv.org/abs/1001.4632v2)); numbers and pages are those of v2, whose
propositions, theorems and lemma share one counter. The paper claims a bijection between
Hamiltonian flows and unitary groups that solve Schrödinger's equation (Theorem 7, pp. 20–21), by
lifting symplectic flows to the metaplectic group for quadratic Hamiltonians (section 2.1) and by
Weyl quantisation and Stone's theorem in general (section 5).

* **Quadratic Hamiltonians.** The lift holds exactly at the level of Lie algebras: the Weyl
  quantisation of quadratic forms in operators with canonical commutation relations
  `[ẑᵢ, ẑⱼ] = c ωᵢⱼ` (`c = iħ`) turns Poisson brackets into commutators,
  `quad_comm_quad` with `poisson_quadratic`, and its Heisenberg equations are Hamilton's
  equations, `quad_comm`. The group level, the metaplectic group as a double cover of
  `Sp(2n, ℝ)`, is not formalised here.
* **Beyond quadratics** the Weyl map stops being a Lie algebra map: `weyl_cubic`.
* **The general case.** The correspondence of Theorem 7 sends `f^H` to `e^{-itĤ/ħ}`, but `f^H`
  fixes `H` only up to a function of time: `H = 0` and `H = 1` have the same flow and the
  different unitary groups `1` and `e^{-it/ħ}`, so the map from flows to unitary groups is not
  well defined, `flow_not_determines_group`. The paper supplies no normalisation of `H`, and the
  surjectivity proof takes `H` to be the Weyl symbol of a generator, which need not be
  differentiable: `sign_not_differentiable`.
* Section 3: Proposition 1 (p. 9), `symplectic_covariance`, and the variational equation, which
  makes the Jacobian of a Hamiltonian flow symplectic, `variational_symplectic`.
* Section 4: an analogue of Theorem 5 (p. 18) for polynomial symbols in one pair of variables,
  `weyl_unique`, and of the covariance the paper takes from de Gosson's book, `weyl_covariant`.
* Section 5.3: Lemma 8 (p. 22), separation of variables, `extended_schrodinger`.
* The operators `ẑ` cannot be bounded: `no_bounded_ccr` (Wintner, Wielandt).
-/

open Matrix Complex

namespace DisCoLean.GossonHiley

/-! ## Quadratic Hamiltonians -/

section Quadratic

variable {ι K A : Type*} [Fintype ι] [CommRing K] [Ring A] [Algebra K A]

/-- Canonical commutation relations `ẑᵢ ẑⱼ - ẑⱼ ẑᵢ = c ωᵢⱼ`, with `c = iħ` and `ω` the paper's
`J`. -/
def CCR (z : ι → A) (c : K) (ω : Matrix ι ι K) : Prop :=
  ∀ i j, z i * z j - z j * z i = (c * ω i j) • (1 : A)

/-- The Weyl quantisation `∑ᵢⱼ Mᵢⱼ ẑᵢ ẑⱼ` of the quadratic form `zᵀ M z`, twice the Weyl
Hamiltonian `Ĥ` of `H = ½ zᵀ M z`; for symmetric `M` the sum is already symmetrised. -/
def quad (z : ι → A) (M : Matrix ι ι K) : A := ∑ i, ∑ j, M i j • (z i * z j)

variable {z : ι → A} {c : K} {ω : Matrix ι ι K}

/-- Reordering a triple sum. -/
theorem sum_swap3 (f : ι → ι → ι → A) :
    ∑ i, ∑ j, ∑ l, f i j l = ∑ l, ∑ j, ∑ i, f i j l :=
  calc ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ i, ∑ l, f i j l := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, f i j l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ i, f i j l := Finset.sum_comm

/-- Section 2.1: Heisenberg's equation for a quadratic Hamiltonian is Hamilton's equation
`ż = ω M z`: `[ẑₖ, Ĥ] = c (ω M ẑ)ₖ` with `Ĥ = ½ quad M`. -/
theorem quad_comm (hz : CCR z c ω) {M : Matrix ι ι K} (hM : Mᵀ = M) (k : ι) :
    z k * quad z M - quad z M * z k = (2 * c) • ∑ l, (ω * M) k l • z l := by
  have hM' (a b : ι) : M a b = M b a := by rw [← transpose_apply M b a, hM]
  have key (i j : ι) :
      z k * (z i * z j) - z i * z j * z k = (c * ω k i) • z j + (c * ω k j) • z i := by
    calc z k * (z i * z j) - z i * z j * z k
        = (z k * z i - z i * z k) * z j + z i * (z k * z j - z j * z k) := by noncomm_ring
      _ = _ := by rw [hz k i, hz k j]; simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have e : z k * quad z M - quad z M * z k =
      ∑ i, ∑ j, M i j • ((c * ω k i) • z j + (c * ω k j) • z i) := by
    simp only [quad, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, key]
  have s1 : ∑ i, ∑ j, M i j • (c * ω k i) • z j = c • ∑ l, (ω * M) k l • z l := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  have s2 : ∑ i, ∑ j, M i j • (c * ω k j) • z i = c • ∑ l, (ω * M) k l • z l := by
    simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hM' l m]; congr 1; ring
  rw [e]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [s1, s2, two_mul, add_smul]

/-- Section 2.1: on quadratic forms the Weyl quantisation is a Lie algebra map,
`[Ĥ_M, Ĥ_N] = c Ĥ_{MωN - NωM}`, the infinitesimal metaplectic representation. -/
theorem quad_comm_quad (hz : CCR z c ω) (hω : ωᵀ = -ω) {M : Matrix ι ι K} (hM : Mᵀ = M)
    (N : Matrix ι ι K) :
    quad z M * quad z N - quad z N * quad z M = (2 * c) • quad z (M * ω * N - N * ω * M) := by
  have hMω (a i : ι) : (M * ω) a i = -((ω * M) i a) := by
    rw [← transpose_apply (M * ω) i a, transpose_mul, hω, hM, neg_mul, neg_apply]
  have hc (i : ι) : quad z M * z i - z i * quad z M = -((2 * c) • ∑ l, (ω * M) i l • z l) := by
    rw [← quad_comm hz hM i]; abel
  have e : quad z M * quad z N - quad z N * quad z M =
      ∑ i, ∑ j, N i j • ((quad z M * z i - z i * quad z M) * z j +
        z i * (quad z M * z j - z j * quad z M)) := by
    rw [show quad z N = ∑ i, ∑ j, N i j • (z i * z j) from rfl]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← smul_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; noncomm_ring
  have t1 : ∑ i, ∑ j, N i j • (-((2 * c) • ∑ l, (ω * M) i l • z l) * z j) =
      (2 * c) • ∑ a, ∑ b, (M * ω * N) a b • (z a * z b) := by
    simp only [neg_mul, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_neg,
      Finset.sum_neg_distrib, Matrix.mul_apply, Finset.sum_smul, smul_smul, hMω,
      Finset.sum_mul, neg_smul]
    rw [sum_swap3]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  have t2 : ∑ i, ∑ j, N i j • (z i * -((2 * c) • ∑ l, (ω * M) j l • z l)) =
      -((2 * c) • ∑ a, ∑ b, (N * ω * M) a b • (z a * z b)) := by
    rw [Matrix.mul_assoc N ω M]
    simp only [mul_neg, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_neg,
      Finset.sum_neg_distrib, Matrix.mul_apply, Finset.sum_smul, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  rw [e]
  simp only [hc, smul_add, Finset.sum_add_distrib]
  rw [t1, t2, ← sub_eq_add_neg, ← smul_sub]
  congr 1
  simp only [quad, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The Poisson bracket `{f, g} = ∑ᵢⱼ ωᵢⱼ ∂ᵢf ∂ⱼg`; for the paper's `ω = J` it is
`∇ₓf·∇ₚg - ∇ₚf·∇ₓg`. -/
noncomputable def poisson (ω : Matrix ι ι K) (f g : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ i, ∑ j, ω i j • (MvPolynomial.pderiv i f * MvPolynomial.pderiv j g)

/-- The quadratic polynomial `∑ᵢⱼ Mᵢⱼ zᵢ zⱼ`. -/
noncomputable def quadPoly (M : Matrix ι ι K) : MvPolynomial ι K :=
  ∑ i, ∑ j, M i j • (MvPolynomial.X i * MvPolynomial.X j)

/-- Reordering a fourfold sum. -/
theorem sum_swap4 {R : Type*} [AddCommMonoid R] (f : ι → ι → ι → ι → R) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ j, ∑ i, f i j a b :=
  calc ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, ∑ i, f i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The gradient of `zᵀMz` is `2Mz` for symmetric `M`. -/
theorem pderiv_quadPoly [DecidableEq ι] {M : Matrix ι ι K} (hM : Mᵀ = M) (k : ι) :
    MvPolynomial.pderiv k (quadPoly M) = ∑ j, (2 * M k j) • MvPolynomial.X j := by
  have hM' (a b : ι) : M a b = M b a := by rw [← transpose_apply M b a, hM]
  simp only [quadPoly, map_sum, Derivation.map_smul, Derivation.leibniz, MvPolynomial.pderiv_X,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, smul_add,
    Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM' j k, two_mul, add_smul]

/-- The Poisson bracket of quadratic forms is the quadratic form `{zᵀMz, zᵀNz} = 2 zᵀ(MωN - NωM)z`,
which `quad_comm_quad` quantises. -/
theorem poisson_quadratic [DecidableEq ι] (hω : ωᵀ = -ω) {M N : Matrix ι ι K} (hM : Mᵀ = M)
    (hN : Nᵀ = N) :
    poisson ω (quadPoly M) (quadPoly N) = 2 • quadPoly (M * ω * N - N * ω * M) := by
  have hM' (a b : ι) : M a b = M b a := by rw [← transpose_apply M b a, hM]
  have hNωM (a b : ι) : (N * ω * M) a b = -((M * ω * N) b a) := by
    rw [← transpose_apply (M * ω * N) a b, transpose_mul, transpose_mul, hM, hN, hω,
      Matrix.neg_mul, Matrix.mul_neg, neg_apply, neg_neg, Matrix.mul_assoc]
  have hswap : ∑ a, ∑ b, (N * ω * M) a b • (MvPolynomial.X a * MvPolynomial.X b :
      MvPolynomial ι K) = -∑ a, ∑ b, (M * ω * N) a b • (MvPolynomial.X a * MvPolynomial.X b) := by
    simp only [hNωM, neg_smul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  rw [poisson]
  simp only [pderiv_quadPoly hM, pderiv_quadPoly hN]
  rw [quadPoly]
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [hswap, sub_neg_eq_add, ← two_smul ℕ]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  rw [sum_swap4, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hM' a i, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  congr 1
  push_cast
  ring

end Quadratic

/-! ## Beyond quadratics: the Schrödinger representation on polynomials -/

section Schrodinger

open Polynomial

/-- Position, multiplication by `x` on `ℂ[x]`. -/
noncomputable def xop : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ X

/-- Momentum `-iħ d/dx` on `ℂ[x]`. -/
noncomputable def pop (ħ : ℝ) : Module.End ℂ ℂ[X] := (-(I * ħ)) • derivative

theorem ccr (ħ : ℝ) : xop * pop ħ - pop ħ * xop = (I * ħ) • 1 := by
  refine LinearMap.ext fun f => ?_
  simp only [xop, pop, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, derivative_mul, derivative_X, one_mul, Module.End.one_apply,
    mul_smul_comm, smul_add]
  module

/-- The Weyl quantisation of `x²p²`, the average of the six orderings of `x x p p`. -/
noncomputable def weylX2P2 (ħ : ℝ) : Module.End ℂ ℂ[X] :=
  (6 : ℂ)⁻¹ • (xop * xop * pop ħ * pop ħ + xop * pop ħ * xop * pop ħ + xop * pop ħ * pop ħ * xop
    + pop ħ * xop * xop * pop ħ + pop ħ * xop * pop ħ * xop + pop ħ * pop ħ * xop * xop)

/-- In any ring with `D x = x D + 1`, `2 [x³, D³] + 3 (S + 1) = 0`, where `S` is the sum of the six
orderings of `x x D D`. -/
theorem cubic_commutator {R : Type*} [Ring R] (x D : R) (h : D * x = x * D + 1) :
    2 * (x ^ 3 * D ^ 3 - D ^ 3 * x ^ 3) + 3 * ((x * x * D * D + x * D * x * D + x * D * D * x
      + D * x * x * D + D * x * D * x + D * D * x * x) + 1) = 0 := by
  have hY (Y : R) : D * (x * Y) = x * (D * Y) + Y := by
    rw [← mul_assoc, h, add_mul, one_mul, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, hY, h, mul_add, add_mul, mul_one]
  noncomm_ring
  norm_num [nsmul_eq_mul, zsmul_eq_mul]

/-- In any complex algebra with `D x = x D + 1` and `p = -a D`,
`[x³, p³] = a · 9 W(x²p²) + (3/2) a³`. -/
theorem weyl_cubic_of {R : Type*} [Ring R] [Algebra ℂ R] (x D p : R) (a : ℂ)
    (h : D * x = x * D + 1) (hp : p = (-a) • D) :
    x ^ 3 * p ^ 3 - p ^ 3 * x ^ 3 =
      a • ((9 : ℂ) • ((6 : ℂ)⁻¹ • (x * x * p * p + x * p * x * p + x * p * p * x
        + p * x * x * p + p * x * p * x + p * p * x * x))) - (-(3 / 2) * a ^ 3) • 1 := by
  have key := cubic_commutator x D h
  have e : (2 : ℂ) • (x ^ 3 * D ^ 3 - D ^ 3 * x ^ 3) + (3 : ℂ) • ((x * x * D * D + x * D * x * D
      + x * D * D * x + D * x * x * D + D * x * D * x + D * D * x * x) + 1) = 0 := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat]; exact key
  have hk : x ^ 3 * D ^ 3 - D ^ 3 * x ^ 3 = (-(3 / 2) : ℂ) • ((x * x * D * D + x * D * x * D
      + x * D * D * x + D * x * x * D + D * x * D * x + D * D * x * x) + 1) := by
    linear_combination (norm := module) (1 / 2 : ℂ) • e
  subst hp
  rw [_root_.smul_pow, smul_mul_assoc, mul_smul_comm, ← smul_sub, hk]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  module

/-- The Weyl quantisation is not a Lie algebra map beyond quadratics: for `H = x³` and `g = p³`,
`[x̂³, p̂³] = iħ W({x³, p³}) - (3/2) iħ³` with `{x³, p³} = 9x²p²`. The Heisenberg evolution of a
cubic Hamiltonian is not the Weyl quantisation of its Hamiltonian evolution, so the quadratic
argument of section 2.1 does not extend. -/
theorem weyl_cubic (ħ : ℝ) :
    xop ^ 3 * pop ħ ^ 3 - pop ħ ^ 3 * xop ^ 3 =
      (I * ħ) • ((9 : ℂ) • weylX2P2 ħ) - (3 / 2 * I * ħ ^ 3 : ℂ) • 1 := by
  have hDx : (derivative : Module.End ℂ ℂ[X]) * xop = xop * derivative + 1 :=
    LinearMap.ext fun f => by simp [xop, derivative_mul, add_comm]
  have hs : (3 / 2 * I * ħ ^ 3 : ℂ) = -(3 / 2) * (I * ħ) ^ 3 := by
    rw [mul_pow, pow_succ I 2, I_sq]; ring
  rw [hs]
  exact weyl_cubic_of xop derivative (pop ħ) (I * ħ) hDx rfl

theorem weyl_cubic_ne (ħ : ℝ) (hħ : ħ ≠ 0) :
    xop ^ 3 * pop ħ ^ 3 - pop ħ ^ 3 * xop ^ 3 ≠ (I * ħ) • ((9 : ℂ) • weylX2P2 ħ) := by
  intro h
  have h1 := weyl_cubic ħ
  rw [h] at h1
  have h2 : (3 / 2 * I * ħ ^ 3 : ℂ) • (1 : Module.End ℂ ℂ[X]) = 0 := sub_eq_self.mp h1.symm
  have h3 := congrArg (fun F : Module.End ℂ ℂ[X] => (F 1).coeff 0) h2
  simp [hħ] at h3

end Schrodinger

/-! ## Hamiltonian flows -/

section Hamilton

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The gradient of `H` at `z` in the coordinates `z = (x, p)`. -/
noncomputable def grad (H : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : l ⊕ l → ℝ :=
  fun i => fderiv ℝ H z (Pi.single i 1)

/-- A solution `t ↦ z t` of Hamilton's equations `ż = J ∇H(z, t)`, (1) and (9), with `H t`
differentiable along the curve (so that `fderiv` is not its default `0`). The paper's `J` is
`-J` of Mathlib's `Matrix.J`. -/
def IsHamiltonCurve (H : ℝ → (l ⊕ l → ℝ) → ℝ) (z : ℝ → l ⊕ l → ℝ) : Prop :=
  ∀ t, DifferentiableAt ℝ (H t) (z t) ∧ HasDerivAt z (-(J l ℝ) *ᵥ grad (H t) (z t)) t

/-- A continuous linear functional on `l ⊕ l → ℝ` is the sum of its values on the basis. -/
theorem clm_apply_eq_sum (L : (l ⊕ l → ℝ) →L[ℝ] ℝ) (v : l ⊕ l → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : l ⊕ l → ℝ) = v j • Pi.single j 1 := by
    ext k; by_cases h : k = j <;> simp [h]
  rw [this, map_smul, smul_eq_mul]

/-- The gradient of `H ∘ A` at `w` is `Aᵀ` times the gradient of `H` at `A w`. -/
theorem grad_comp (H : (l ⊕ l → ℝ) → ℝ) (hH : Differentiable ℝ H)
    (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) (w : l ⊕ l → ℝ) :
    grad (fun w => H (A *ᵥ w)) w = Aᵀ *ᵥ grad H (A *ᵥ w) := by
  funext i
  have hc := (hH (A *ᵥ w)).hasFDerivAt.comp w
    (Matrix.mulVecLin A).toContinuousLinearMap.hasFDerivAt
  unfold grad
  rw [show (fun w => H (A *ᵥ w)) = H ∘ A.mulVec from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, mulVec_single_one]
  rw [clm_apply_eq_sum]
  simp [mulVec, dotProduct, Matrix.col_apply, transpose_apply]

omit [DecidableEq l] in
/-- A matrix carries the derivative of a curve. -/
theorem hasDerivAt_mulVec (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) {f : ℝ → l ⊕ l → ℝ} {f' : l ⊕ l → ℝ}
    {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => A *ᵥ f t) (A *ᵥ f') t :=
  (Matrix.mulVecLin A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- Proposition 1 (p. 9), the symplectic covariance of Hamiltonian mechanics: for a symplectic
matrix `s`, `t ↦ z t` solves Hamilton's equations for `H` if and only if `t ↦ s z t` solves them for
`K = H ∘ s⁻¹`. Stated for solution curves rather than flows. -/
theorem symplectic_covariance {s : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hs : s ∈ symplecticGroup l ℝ)
    {H : ℝ → (l ⊕ l → ℝ) → ℝ} (hH : ∀ t, Differentiable ℝ (H t)) (z : ℝ → l ⊕ l → ℝ) :
    IsHamiltonCurve H z ↔
      IsHamiltonCurve (fun t w => H t (s⁻¹ *ᵥ w)) (fun t => s *ᵥ z t) := by
  have hdet := SymplecticGroup.symplectic_det hs
  have hdt : IsUnit sᵀ.det := by rwa [det_transpose]
  have hss (v : l ⊕ l → ℝ) : s⁻¹ *ᵥ (s *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hJ : s * J l ℝ * sᵀ = J l ℝ := SymplecticGroup.mem_iff.mp hs
  have hsJ : s * J l ℝ = J l ℝ * (s⁻¹)ᵀ :=
    calc s * J l ℝ = s * J l ℝ * sᵀ * (sᵀ)⁻¹ := (mul_nonsing_inv_cancel_right _ _ hdt).symm
      _ = J l ℝ * (s⁻¹)ᵀ := by rw [hJ, transpose_nonsing_inv]
  have hJinv : s⁻¹ * J l ℝ * (s⁻¹)ᵀ = J l ℝ :=
    calc s⁻¹ * J l ℝ * (s⁻¹)ᵀ = s⁻¹ * (s * J l ℝ * sᵀ) * (sᵀ)⁻¹ := by
          rw [hJ, transpose_nonsing_inv]
      _ = J l ℝ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul,
            mul_nonsing_inv_cancel_right _ _ hdt]
  have hgrad (t : ℝ) (v : l ⊕ l → ℝ) :
      grad (fun w => H t (s⁻¹ *ᵥ w)) (s *ᵥ v) = (s⁻¹)ᵀ *ᵥ grad (H t) v := by
    rw [grad_comp _ (hH t), hss]
  have hdiff (t : ℝ) (v : l ⊕ l → ℝ) : DifferentiableAt ℝ (fun w => H t (s⁻¹ *ᵥ w)) v :=
    ((hH t) _).comp v (Matrix.mulVecLin s⁻¹).toContinuousLinearMap.differentiableAt
  constructor
  · intro h t
    obtain ⟨-, hz⟩ := h t
    refine ⟨hdiff t _, ?_⟩
    rw [hgrad]
    convert hasDerivAt_mulVec s hz using 1
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg, hsJ]
  · intro h t
    obtain ⟨-, hw⟩ := h t
    refine ⟨hH t _, ?_⟩
    rw [hgrad] at hw
    have := hasDerivAt_mulVec s⁻¹ hw
    simp only [hss] at this
    convert this using 1
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mul, hJinv]

/-- Equation (10), the variational equation `dSₜ/dt = J H''(zₜ, t) Sₜ` with a symmetric Hessian
and `S₀ = 1`, makes every `Sₜ` symplectic: the paper's proof that Hamiltonian flows are canonical.
The derivative is taken entry by entry. -/
theorem variational_symplectic (S Hs : ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ) (hHs : ∀ t, (Hs t)ᵀ = Hs t)
    (hS : ∀ t i j, HasDerivAt (fun s => S s i j) ((-(J l ℝ) * Hs t * S t) i j) t) (h0 : S 0 = 1) :
    ∀ t, S t ∈ symplecticGroup l ℝ := by
  set M : ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ := fun t => -(J l ℝ) * Hs t
  have hM (t : ℝ) : (M t)ᵀ * J l ℝ + J l ℝ * M t = 0 := by
    simp only [M, transpose_mul, transpose_neg, J_transpose, hHs, neg_neg, neg_mul, mul_neg,
      Matrix.mul_assoc, J_squared]
    simp [← Matrix.mul_assoc, J_squared]
  have hF (i j : l ⊕ l) (t : ℝ) :
      HasDerivAt (fun s => ((S s)ᵀ * J l ℝ * S s) i j) 0 t := by
    have hfun : (fun s => ((S s)ᵀ * J l ℝ * S s) i j) =
        fun s => ∑ b, (∑ a, S s a i * J l ℝ a b) * S s b j := by
      funext s; simp [Matrix.mul_apply]
    have key := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hS t a i).mul_const (J l ℝ a b)).mul
        (hS t b j)
    rw [hfun]
    convert key using 1
    have hz : ∑ b, ((∑ a, (M t * S t) a i * J l ℝ a b) * S t b j +
        (∑ a, S t a i * J l ℝ a b) * (M t * S t) b j) =
        ((M t * S t)ᵀ * J l ℝ * S t + (S t)ᵀ * J l ℝ * (M t * S t)) i j := by
      generalize M t * S t = P
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
    have hm : (M t * S t)ᵀ * J l ℝ * S t + (S t)ᵀ * J l ℝ * (M t * S t) = 0 := by
      rw [show (M t * S t)ᵀ * J l ℝ * S t + (S t)ᵀ * J l ℝ * (M t * S t) =
        (S t)ᵀ * ((M t)ᵀ * J l ℝ + J l ℝ * M t) * S t by rw [transpose_mul]; noncomm_ring, hM]
      simp
    change (0 : ℝ) = ∑ b, ((∑ a, (M t * S t) a i * J l ℝ a b) * S t b j +
        (∑ a, S t a i * J l ℝ a b) * (M t * S t) b j)
    rw [hz, hm, Matrix.zero_apply]
  intro t
  have hconst : (S t)ᵀ * J l ℝ * S t = J l ℝ := by
    ext i j
    have hd : Differentiable ℝ (fun s => ((S s)ᵀ * J l ℝ * S s) i j) :=
      fun s => (hF i j s).differentiableAt
    have := is_const_of_deriv_eq_zero hd (fun s => (hF i j s).deriv) t 0
    rw [this, h0]
    simp
  have hT : (S t)ᵀ ∈ symplecticGroup l ℝ := by
    rw [SymplecticGroup.mem_iff, transpose_transpose]; exact hconst
  simpa using SymplecticGroup.transpose_mem hT

/-- The flow of `H` fixes `H` only up to a function of time: adding `c t` changes no solution of
Hamilton's equations. -/
theorem hamilton_add_const (H : ℝ → (l ⊕ l → ℝ) → ℝ) (c : ℝ → ℝ) (z : ℝ → l ⊕ l → ℝ) :
    IsHamiltonCurve H z ↔ IsHamiltonCurve (fun t w => H t w + c t) z := by
  unfold IsHamiltonCurve grad
  simp only [fderiv_add_const, differentiableAt_add_const_iff]

end Hamilton

/-! ## The correspondence of Theorem 7 -/

/-- Theorem 7 is not well defined on flows: `H = 0` and `H = 1` have the same Hamiltonian curves
(by `hamilton_add_const`), while their unitary groups `U₀ t = 1` and `U₁ t = e^{-it/ħ}` (the Weyl
quantisation of the constant `1` is the identity) are one-parameter unitary groups that solve
`iħ U' = Ĥ U` for `Ĥ = 0` and `Ĥ = 1`, and differ at `t = πħ`. The set `PU` of the paper does not
quotient phases. -/
theorem flow_not_determines_group {l : Type*} [Fintype l] [DecidableEq l] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] (ħ : ℝ) (hħ : ħ ≠ 0) :
    let U : ℝ → E →L[ℂ] E := fun t => exp (-(I * t / ħ)) • ContinuousLinearMap.id ℂ E
    (∀ z : ℝ → l ⊕ l → ℝ,
      IsHamiltonCurve (fun _ _ => (0 : ℝ)) z ↔ IsHamiltonCurve (fun _ _ => (1 : ℝ)) z) ∧
    (∀ s t, U (s + t) = U s * U t) ∧ U 0 = 1 ∧ (∀ t v, ‖U t v‖ = ‖v‖) ∧
    (∀ t, HasDerivAt U ((I * ħ)⁻¹ • ((1 : E →L[ℂ] E) * U t)) t) ∧
    (∀ t, HasDerivAt (fun _ : ℝ => (1 : E →L[ℂ] E)) ((I * ħ)⁻¹ • ((0 : E →L[ℂ] E) * 1)) t) ∧
    U (Real.pi * ħ) ≠ 1 := by
  intro U
  have hf (t : ℝ) : HasDerivAt (fun s : ℝ => exp (-(I * s / ħ)))
      (exp (-(I * t / ħ)) * -(I * 1 / ħ)) t :=
    (((hasDerivAt_id t).ofReal_comp.const_mul I).div_const (ħ : ℂ)).neg.cexp
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have he : exp (-(I * ((Real.pi * ħ : ℝ) : ℂ) / ħ)) = -1 := by
    rw [show I * ((Real.pi * ħ : ℝ) : ℂ) / ħ = Real.pi * I by push_cast; field_simp,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨fun z => by simpa using hamilton_add_const (fun _ _ => (0 : ℝ)) (fun _ => 1) z,
    fun s t => ?_, ?_, fun t => ?_, fun t => ?_, fun t => by simpa using hasDerivAt_const t (1 : E →L[ℂ] E),
    ?_⟩
  · simp only [U, ← ContinuousLinearMap.one_def, smul_mul_smul_comm, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · ext v
    simp [U]
  · simp only [U, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Complex.norm_exp]
    simp
  · convert (hf t).smul_const (ContinuousLinearMap.id ℂ E) using 1
    simp only [U, one_mul, smul_smul]
    congr 1
    simp [Complex.inv_I]
    ring
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have := congrArg (fun F : E →L[ℂ] E => F v) h
    simp only [U, he, neg_one_smul] at this
    change -v = v at this
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel v
    exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Section 5.2, the surjectivity of Theorem 7 takes `H` to be the Weyl symbol of the generator
of a unitary group. Multiplication by `sign x` is a bounded self-adjoint operator, the generator
of `e^{-it sign(x)}`, and its Weyl symbol is `sign x`, which has no derivative at `0`: Hamilton's
equations for it are not defined. Only the symbol: no claim about the operator or the
surjectivity proof itself. -/
theorem sign_not_differentiable : ¬ DifferentiableAt ℝ (fun x : ℝ => (SignType.sign x : ℝ)) 0 := by
  intro h
  have hc := h.continuousAt.tendsto
  have h1 : Filter.Tendsto (fun x : ℝ => (SignType.sign x : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => by
      simp [sign_pos hx])
  have := tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) h1
  simp at this

/-- Section 5.3, Lemma 8 (p. 22), pointwise: `Ψ(x, t; t') = ψ(x, t) e^{iE(t - t')/ħ}` solves the
extended Schrödinger equation `iħ ∂Ψ/∂t' = (Ĥ(t) - iħ ∂/∂t) Ψ` if and only if `ψ` solves
`iħ ∂ψ/∂t = Ĥ(t) ψ`, at each `t` and `t'`. `Ĥ(t)` is any linear operator. -/
theorem extended_schrodinger {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Hop : E →ₗ[ℂ] E) (ψ : ℝ → E) (ψ' : E) (t t' ε ħ : ℝ) (hħ : ħ ≠ 0)
    (hψ : HasDerivAt ψ ψ' t) :
    (I * ħ) • deriv (fun s' : ℝ => exp (I * ε * (t - s') / ħ) • ψ t) t' =
        Hop (exp (I * ε * (t - t') / ħ) • ψ t) -
          (I * ħ) • deriv (fun s : ℝ => exp (I * ε * (s - t') / ħ) • ψ s) t ↔
      (I * ħ) • ψ' = Hop (ψ t) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 : HasDerivAt (fun s' : ℝ => exp (I * ε * (t - s') / ħ) • ψ t)
      ((exp (I * ε * (t - t') / ħ) * (I * ε * -1 / ħ)) • ψ t) t' :=
    (((((hasDerivAt_id' t').ofReal_comp).const_sub (t : ℂ)).const_mul (I * ε)).div_const
      (ħ : ℂ)).cexp.smul_const (ψ t)
  have h2 : HasDerivAt (fun s : ℝ => exp (I * ε * (s - t') / ħ) • ψ s)
      (exp (I * ε * (t - t') / ħ) • ψ' + (exp (I * ε * (t - t') / ħ) * (I * ε * 1 / ħ)) • ψ t) t :=
    ((((((hasDerivAt_id' t).ofReal_comp).sub_const (t' : ℂ)).const_mul (I * ε)).div_const
      (ħ : ℂ)).cexp).smul hψ
  rw [h1.deriv, h2.deriv, map_smul]
  set e := exp (I * ε * (t - t') / ħ)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have s1 : I * ħ * (e * (I * ε * -1 / ħ)) = e * ε := by
    field_simp; ring_nf; rw [I_sq]; ring
  have s2 : I * ħ * (e * (I * ε * 1 / ħ)) = -(e * ε) := by
    field_simp; ring_nf; rw [I_sq]; ring
  rw [smul_smul, smul_add, smul_smul, smul_smul, s1, s2]
  constructor
  · intro h
    have : e • ((I * ħ) • ψ' - Hop (ψ t)) = 0 := by
      rw [smul_sub, smul_smul, mul_comm e]
      linear_combination (norm := module) h
    rw [smul_eq_zero, sub_eq_zero] at this
    exact this.resolve_left he
  · intro h
    rw [← h, smul_smul, mul_comm e]
    module

/-- The position and momentum of `[x, p] = iħ` cannot both be bounded operators, or elements of
any normed algebra (Wintner 1947, Wielandt 1949), an auxiliary result: Theorem 7 needs unbounded
generators, and the "bounded elements" that Fernandes and Hiley assume do not exist. -/
theorem no_bounded_ccr {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]
    (x p : A) (c : ℂ) (hc : c ≠ 0) : x * p - p * x ≠ c • 1 := by
  intro h
  have hcomm (n : ℕ) : x * p ^ (n + 1) - p ^ (n + 1) * x = (((n : ℂ) + 1) * c) • p ^ n := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have e : x * p ^ (n + 1 + 1) - p ^ (n + 1 + 1) * x =
          (x * p ^ (n + 1) - p ^ (n + 1) * x) * p + p ^ (n + 1) * (x * p - p * x) := by
        rw [pow_succ p (n + 1)]
        generalize p ^ (n + 1) = q
        noncomm_ring
      rw [e, ih, h, smul_mul_assoc, ← pow_succ, mul_smul_comm, mul_one, ← add_smul]
      congr 1
      push_cast
      ring
  have hne (n : ℕ) : p ^ n ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have e := hcomm n
      rw [h0, mul_zero, zero_mul, sub_zero] at e
      have hn : ((n : ℂ) + 1) * c ≠ 0 := mul_ne_zero (by exact_mod_cast n.succ_ne_zero) hc
      exact ih ((smul_eq_zero.mp e.symm).resolve_left hn)
  have hb (n : ℕ) : ((n : ℝ) + 1) * ‖c‖ ≤ 2 * ‖x‖ * ‖p‖ := by
    have hpos : 0 < ‖p ^ n‖ := norm_pos_iff.mpr (hne n)
    have up : ‖x * p ^ (n + 1) - p ^ (n + 1) * x‖ ≤ 2 * ‖x‖ * ‖p‖ * ‖p ^ n‖ := by
      calc _ ≤ ‖x * p ^ (n + 1)‖ + ‖p ^ (n + 1) * x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ * (‖p ^ n‖ * ‖p‖) + ‖p‖ * ‖p ^ n‖ * ‖x‖ := by
          gcongr
          · calc ‖x * p ^ (n + 1)‖ ≤ ‖x‖ * ‖p ^ (n + 1)‖ := norm_mul_le _ _
              _ ≤ ‖x‖ * (‖p ^ n‖ * ‖p‖) := by gcongr; rw [pow_succ]; exact norm_mul_le _ _
          · calc ‖p ^ (n + 1) * x‖ ≤ ‖p ^ (n + 1)‖ * ‖x‖ := norm_mul_le _ _
              _ ≤ ‖p‖ * ‖p ^ n‖ * ‖x‖ := by gcongr; rw [pow_succ']; exact norm_mul_le _ _
        _ = _ := by ring
    have hn : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast]; push_cast; ring
    rw [hcomm n, norm_smul, norm_mul, hn] at up
    exact le_of_mul_le_mul_right up hpos
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖x‖ * ‖p‖ / ‖c‖)
  rw [div_lt_iff₀ hc'] at hn
  nlinarith [hb n]

/-! ## An analogue of Theorem 5: Weyl calculus is the symplectically covariant quantisation

Theorem 5 (p. 18) concerns continuous maps on tempered distributions, covariant under every
metaplectic lift. What follows is a separate algebraic analogue, not a weakening of it: one pair
of variables, linear maps on polynomials, one fixed `q̂` shared by both maps, and infinitesimal
covariance under the free flow alone.

Symbols are polynomials in `x = X 0` and `p = X 1`, and covariance is infinitesimal:
`M(a ∘ s⁻¹) = S M(a) S⁻¹` for the flow `s` of a quadratic Hamiltonian `q` with metaplectic lift
`S = e^{-itq̂/ħ}` gives `iħ M({q, a}) = [q̂, M(a)]`. -/

section Uniqueness

open MvPolynomial

/-- The Poisson bracket `{f, g} = ∂ₓf ∂ₚg - ∂ₚf ∂ₓg` with `x = X 0` and `p = X 1`. -/
noncomputable def poisson₂ (f g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The Poisson bracket with the free Hamiltonian `p²/2` is `-p ∂ₓ`. -/
theorem poisson₂_free (a : MvPolynomial (Fin 2) ℂ) :
    poisson₂ (C (1 / 2) * X 1 ^ 2) a = -(X 1 * pderiv 0 a) := by
  have h0 : pderiv 0 (C (1 / 2) * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have h2 : pderiv 1 (C (1 / 2) * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = X 1 := by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    rw [← mul_assoc, ← map_ofNat C 2, ← C_mul]
    norm_num
  rw [poisson₂, h0, h2, zero_mul, zero_sub]

/-- The analogue of Theorem 5, uniqueness: two quantisations that send each `xᵏ` to the
multiplication `x̂ᵏ` (condition (i)) and are covariant under the free flow of `q = p²/2` alone
(condition (ii) for one one-parameter subgroup, with a common `q̂`) are equal. -/
theorem weyl_unique {A : Type*} [Ring A] [Algebra ℂ A] (x q : A) (c : ℂ) (hc : c ≠ 0)
    (M M' : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] A)
    (hM : ∀ k, M (X 0 ^ k) = x ^ k) (hM' : ∀ k, M' (X 0 ^ k) = x ^ k)
    (cov : ∀ a, c • M (poisson₂ (C (1 / 2) * X 1 ^ 2) a) = q * M a - M a * q)
    (cov' : ∀ a, c • M' (poisson₂ (C (1 / 2) * X 1 ^ 2) a) = q * M' a - M' a * q) :
    M = M' := by
  have hd (a b : ℕ) : poisson₂ (C (1 / 2) * X 1 ^ 2) (X 0 ^ (a + 1) * X 1 ^ b) =
      (-((a : ℂ) + 1)) • (X 0 ^ a * X 1 ^ (b + 1)) := by
    rw [poisson₂_free]
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    rw [smul_eq_C_mul, pow_succ (X 1 : MvPolynomial (Fin 2) ℂ) b]
    simp only [map_neg, map_one, map_natCast, map_add]
    ring
  have key (b : ℕ) : ∀ a, M (X 0 ^ a * X 1 ^ b) = M' (X 0 ^ a * X 1 ^ b) := by
    induction b with
    | zero => intro a; simp [hM, hM']
    | succ b ih =>
      intro a
      have e := cov (X 0 ^ (a + 1) * X 1 ^ b)
      have e' := cov' (X 0 ^ (a + 1) * X 1 ^ b)
      rw [hd, map_smul, smul_smul] at e e'
      rw [ih (a + 1), ← e'] at e
      have hn : c * -((a : ℂ) + 1) ≠ 0 :=
        mul_ne_zero hc (neg_ne_zero.mpr (by exact_mod_cast (a.succ_ne_zero)))
      exact smul_right_injective A hn e
  refine (basisMonomials (Fin 2) ℂ).ext fun s => ?_
  have hs : (basisMonomials (Fin 2) ℂ) s = X 0 ^ (s 0) * X 1 ^ (s 1) := by
    rw [coe_basisMonomials]
    dsimp only
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two]
  rw [hs, key]

/-- McCoy's form of the Weyl quantisation of `xᵃpᵇ`, `2⁻ᵃ ∑ₖ (a choose k) x̂ᵏ p̂ᵇ x̂ᵃ⁻ᵏ`. -/
noncomputable def weylMonomial {A : Type*} [Ring A] [Algebra ℂ A] (x p : A) (a b : ℕ) : A :=
  ((2 : ℂ) ^ a)⁻¹ • ∑ k ∈ Finset.range (a + 1), (a.choose k : ℂ) • (x ^ k * p ^ b * x ^ (a - k))

/-- The Weyl quantisation of polynomial symbols. -/
noncomputable def weyl {A : Type*} [Ring A] [Algebra ℂ A] (x p : A) :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] A :=
  (basisMonomials (Fin 2) ℂ).constr ℂ fun s => weylMonomial x p (s 0) (s 1)

section Covariance

variable {A : Type*} [Ring A] [Algebra ℂ A] (x p : A)

theorem weylMonomial_zero (n : ℕ) : weylMonomial x p 0 n = p ^ n := by
  simp [weylMonomial]

/-- McCoy's form satisfies `W(m + 1, n) = (x W(m, n) + W(m, n) x)/2`, by Pascal's rule. -/
theorem weylMonomial_succ (m n : ℕ) :
    weylMonomial x p (m + 1) n =
      (1 / 2 : ℂ) • (x * weylMonomial x p m n + weylMonomial x p m n * x) := by
  have hs :
      ∑ k ∈ Finset.range (m + 1 + 1), ((m + 1).choose k : ℂ) • (x ^ k * p ^ n * x ^ (m + 1 - k))
      = x * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (x ^ k * p ^ n * x ^ (m - k)) +
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (x ^ k * p ^ n * x ^ (m - k))) * x := by
    simp only [Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_choose_succ_nsmul (fun i j => x ^ i * p ^ n * x ^ j) m, add_comm,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, pow_succ', mul_assoc, mul_assoc, mul_assoc]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      rw [smul_mul_assoc, show m + 1 - k = m - k + 1 by omega, pow_succ]
      simp only [mul_assoc]
  rw [weylMonomial, hs, weylMonomial, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul,
    pow_succ, mul_inv, mul_comm ((2 : ℂ) ^ m)⁻¹]
  norm_num

variable {x p} {c : ℂ} (h : x * p - p * x = c • 1)
include h

/-- `W(m, n + 1) = (p W(m, n) + W(m, n) p)/2`, since `[x, p]` is central. -/
theorem weylMonomial_succ_right (m n : ℕ) :
    weylMonomial x p m (n + 1) =
      (1 / 2 : ℂ) • (p * weylMonomial x p m n + weylMonomial x p m n * p) := by
  have hxp : x * p = p * x + c • 1 := by rw [← h]; abel
  induction m with
  | zero =>
    rw [weylMonomial_zero, weylMonomial_zero, ← pow_succ', ← pow_succ, ← two_smul ℂ, smul_smul]
    norm_num
  | succ m ih =>
    rw [weylMonomial_succ, ih, weylMonomial_succ]
    set W := weylMonomial x p m n
    have key : x * (p * W) + W * (p * x) = p * (x * W) + W * (x * p) := by
      rw [← mul_assoc, hxp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, mul_assoc]
      abel
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_assoc]
    linear_combination (norm := module) (1 / 4 : ℂ) • key

/-- The derivation `½ [p², ·]` on `(xY + Yx)/2`. -/
theorem free_comm_sym (Y : A) :
    (1 / 2 : ℂ) • (p * p) * ((1 / 2 : ℂ) • (x * Y + Y * x)) -
        (1 / 2 : ℂ) • (x * Y + Y * x) * ((1 / 2 : ℂ) • (p * p)) =
      (1 / 2 : ℂ) • (x * ((1 / 2 : ℂ) • (p * p) * Y - Y * ((1 / 2 : ℂ) • (p * p))) +
        ((1 / 2 : ℂ) • (p * p) * Y - Y * ((1 / 2 : ℂ) • (p * p))) * x) -
        c • ((1 / 2 : ℂ) • (p * Y + Y * p)) := by
  have hpx : p * x = x * p - c • 1 := by rw [← h]; abel
  have hppx : p * (p * x) = x * (p * p) - (2 * c) • p := by
    calc p * (p * x) = p * (x * p - c • 1) := by rw [hpx]
      _ = p * x * p - c • p := by rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
      _ = (x * p - c • 1) * p - c • p := by rw [hpx]
      _ = x * (p * p) - (2 * c) • p := by
          rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc, two_mul, add_smul]; abel
  have e1 : p * (p * (x * Y)) = x * (p * (p * Y)) - (2 * c) • (p * Y) := by
    rw [show p * (p * (x * Y)) = p * (p * x) * Y by simp only [mul_assoc], hppx, sub_mul,
      smul_mul_assoc]
    simp only [mul_assoc]
  have e2 : Y * (p * (p * x)) = Y * (x * (p * p)) - (2 * c) • (Y * p) := by
    rw [hppx, mul_sub, mul_smul_comm]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_sub, smul_smul, mul_assoc]
  linear_combination (norm := module) (1 / 4 : ℂ) • e1 + (1 / 4 : ℂ) • e2

omit h in
theorem free_comm_pow (n : ℕ) :
    (1 / 2 : ℂ) • (p * p) * p ^ n - p ^ n * ((1 / 2 : ℂ) • (p * p)) = 0 := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← sq, ← pow_add, ← pow_add, add_comm, sub_self,
    smul_zero]

/-- The free flow on McCoy's form: `½ [p², W(m + 1, n)] = c (-(m + 1)) W(m, n + 1)`. -/
theorem free_comm_weyl (m n : ℕ) :
    (1 / 2 : ℂ) • (p * p) * weylMonomial x p (m + 1) n -
        weylMonomial x p (m + 1) n * ((1 / 2 : ℂ) • (p * p)) =
      c • (-((m : ℂ) + 1)) • weylMonomial x p m (n + 1) := by
  induction m generalizing n with
  | zero =>
    rw [weylMonomial_succ, free_comm_sym h, weylMonomial_zero, free_comm_pow,
      ← weylMonomial_zero x p n, ← weylMonomial_succ_right h]
    simp
  | succ m ih =>
    rw [weylMonomial_succ x p (m + 1), free_comm_sym h, ih, ← weylMonomial_succ_right h,
      weylMonomial_succ x p m (n + 1)]
    simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    push_cast
    module

omit h in
theorem weyl_monomial (m n : ℕ) : weyl x p (X 0 ^ m * X 1 ^ n) = weylMonomial x p m n := by
  have hs : (X 0 ^ m * X 1 ^ n : MvPolynomial (Fin 2) ℂ) =
      basisMonomials (Fin 2) ℂ (Finsupp.single 0 m + Finsupp.single 1 n) := by
    rw [coe_basisMonomials]
    dsimp only
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp
  rw [hs, weyl, Module.Basis.constr_basis]
  simp

end Covariance

/-- The analogue of Theorem 5, existence, the "well-known property of symplectic covariance of Weyl
calculus" the paper takes from de Gosson's book (§7.1.3), for polynomial symbols and the free flow:
with `[x̂, p̂] = c`, the Weyl quantisation satisfies the hypotheses of `weyl_unique`. -/
theorem weyl_covariant {A : Type*} [Ring A] [Algebra ℂ A] (x p : A) (c : ℂ)
    (h : x * p - p * x = c • 1) :
    (∀ k, weyl x p (X 0 ^ k) = x ^ k) ∧
      ∀ a, c • weyl x p (poisson₂ (C (1 / 2) * X 1 ^ 2) a) =
        (1 / 2 : ℂ) • (p * p) * weyl x p a - weyl x p a * ((1 / 2 : ℂ) • (p * p)) := by
  refine ⟨fun k => ?_, fun a => ?_⟩
  · rw [show (X 0 ^ k : MvPolynomial (Fin 2) ℂ) = X 0 ^ k * X 1 ^ 0 by simp, weyl_monomial]
    induction k with
    | zero => simp [weylMonomial_zero]
    | succ k ih =>
      rw [weylMonomial_succ, ih, ← pow_succ', ← pow_succ, ← two_smul ℂ, smul_smul]
      norm_num
  induction a using MvPolynomial.induction_on' with
  | monomial u r =>
    have hm : (monomial u 1 : MvPolynomial (Fin 2) ℂ) = X 0 ^ (u 0) * X 1 ^ (u 1) := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have hsmul (g : MvPolynomial (Fin 2) ℂ) :
        poisson₂ (C (1 / 2) * X 1 ^ 2) (r • g) = r • poisson₂ (C (1 / 2) * X 1 ^ 2) g := by
      rw [poisson₂_free, poisson₂_free, Derivation.map_smul, mul_smul_comm, smul_neg]
    rw [show (monomial u r : MvPolynomial (Fin 2) ℂ) = r • monomial u 1 by
        rw [smul_monomial, smul_eq_mul, mul_one],
      hm, hsmul, map_smul, map_smul, smul_comm c r,
      show ∀ Y : A, (1 / 2 : ℂ) • (p * p) * (r • Y) - (r • Y) * ((1 / 2 : ℂ) • (p * p)) =
        r • ((1 / 2 : ℂ) • (p * p) * Y - Y * ((1 / 2 : ℂ) • (p * p))) from
        fun Y => by rw [mul_smul_comm, smul_mul_assoc, smul_sub, smul_mul_assoc],
      weyl_monomial]
    congr 1
    generalize u 0 = m
    generalize u 1 = n
    cases m with
    | zero =>
      have h0 : poisson₂ (C (1 / 2) * X 1 ^ 2) (X 0 ^ 0 * X 1 ^ n) = 0 := by
        rw [poisson₂_free]; simp [Derivation.leibniz_pow, pderiv_X]
      rw [h0, map_zero, smul_zero, weylMonomial_zero, free_comm_pow]
    | succ m =>
      have hd : poisson₂ (C (1 / 2) * X 1 ^ 2) (X 0 ^ (m + 1) * X 1 ^ n) =
          (-((m : ℂ) + 1)) • (X 0 ^ m * X 1 ^ (n + 1)) := by
        rw [poisson₂_free]
        simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
        rw [smul_eq_C_mul, pow_succ (X 1 : MvPolynomial (Fin 2) ℂ) n]
        simp only [map_neg, map_one, map_natCast, map_add]
        ring
      rw [hd, map_smul, weyl_monomial, free_comm_weyl h]
  | add f g hf hg =>
    have hadd : poisson₂ (C (1 / 2) * X 1 ^ 2) (f + g) =
        poisson₂ (C (1 / 2) * X 1 ^ 2) f + poisson₂ (C (1 / 2) * X 1 ^ 2) g := by
      simp only [poisson₂, map_add, mul_add]; abel
    rw [hadd, map_add, smul_add, hf, hg, map_add, mul_add, add_mul]
    abel

end Uniqueness

end DisCoLean.GossonHiley
