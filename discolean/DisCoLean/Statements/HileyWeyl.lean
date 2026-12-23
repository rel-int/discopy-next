import DisCoLean.Hiley.FiniteWeyl
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The finite Weyl algebra is a matrix algebra whose points are its primitive idempotents

Bohm, Davies and Hiley, *Algebraic quantum mechanics and pregeometry* (2006), sections 2 to 4, over
`ℂ` with `ω = exp(2πi/n)`. The proofs are in `DisCoLean.Hiley.FiniteWeyl`, for any field and any
primitive root of unity. -/

open DisCoLean.Hiley.FiniteWeyl Complex Matrix

namespace DisCoLean.Statements.HileyWeyl

variable {n : ℕ} [NeZero n]

/-- `ω = exp(2πi/n)`. -/
noncomputable abbrev ω (n : ℕ) : ℂ := exp (2 * Real.pi * I / n)

theorem hω : IsPrimitiveRoot (ω n) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- Equations (7) and (8): the `n²` elements `e^a_b` multiply by
`e^a_b e^c_d = ω^{-bc} e^{a+c}_{b+d}` and form a basis, and `C₂ⁿ` is the algebra of `n × n`
matrices. -/
theorem weyl_matrix :
    (∀ a b c d : ZMod n,
      e (ω n) a b * e (ω n) c d = w (ω n) (-(b * c)) • e (ω n) (a + c) (b + d)) ∧
    (∃ B : Module.Basis (ZMod n × ZMod n) ℂ (Weyl n (ω n)), ∀ p, B p = e (ω n) p.1 p.2) ∧
    Function.Bijective (toMatrix (ω n) hω.pow_eq_one) :=
  ⟨e_mul_e _ hω.pow_eq_one, exists_basis_e _ hω, toMatrix_bijective _ hω⟩

/-- Equations (2), (9a) and section 3: the `εᵢⱼ` multiply as matrix units, the `εᵢᵢ` decompose the
identity, and each is primitive. -/
theorem points (i k j m : ZMod n) :
    eps (ω n) i k * eps (ω n) j m = (if k = j then eps (ω n) i m else 0) ∧
    ∑ l : ZMod n, eps (ω n) l l = 1 ∧ eps (ω n) i i ≠ 0 ∧
    ∀ A, ∃ c : ℂ, eps (ω n) i i * A * eps (ω n) i i = c • eps (ω n) i i :=
  ⟨eps_mul_eps _ hω i k j m, sum_eps _ hω, (eps_primitive _ hω i).1, (eps_primitive _ hω i).2⟩

/-- Equations (17) and (20): `X` labels the points and `T` translates them. -/
theorem label_translate (j : ZMod n) :
    X n (ω n) * eps (ω n) j j = (j.val : ℂ) • eps (ω n) j j ∧
    T n (ω n) * eps (ω n) j j * e (ω n) 1 0 = eps (ω n) (j + 1) (j + 1) :=
  ⟨X_mul_eps_self _ hω j, (T_translate _ hω.pow_eq_one j).2.2⟩

/-- Equation (18) as printed fails for `n ≥ 2`; corrected it holds. -/
theorem eq18 (hn : 2 ≤ n) :
    ¬ (∀ j m : ZMod n, X n (ω n) * eps (ω n) j m = (j.val : ℂ) • eps (ω n) j j) ∧
    ∀ j m : ZMod n, X n (ω n) * eps (ω n) j m = (j.val : ℂ) • eps (ω n) j m :=
  ⟨X_mul_eps_as_printed _ hω hn, X_mul_eps _ hω⟩

end DisCoLean.Statements.HileyWeyl
