import DisCoLean.Hiley.Groupoid
import DisCoLean.Hiley.Bohm
import DisCoLean.Hiley.Weyl

/-! # Hiley's groupoid, the Bohm equations and the discrete Weyl algebra

Sections 1, 3 and 6 to 8 of *Process, distinction, groupoids and Clifford algebras* (2011): the main
statements of `DisCoLean.Hiley.Groupoid`, `Bohm` and `Weyl`, restated. None of them uses the
brackets `[Pᵢ Pⱼ]` of the Pauli algebra, so none depends on the sign that section 2.3 leaves to
choose. -/

open DisCoLean.Hiley CategoryTheory Complex ComplexConjugate

namespace DisCoLean.Statements.Hiley

/-- Section 3.1: for a metric with values `±1`, the signed processes form a connected groupoid. The
arrows from `p` to `q` are `[p q]` and `-[p q]`, composition is the product of the algebra of
process, and the inverse of `x` is `x * [q p] * [q p]`. -/
theorem brandt_groupoid {R I : Type*} [CommRing R] {g : Option I → R}
    (hg : ∀ p, g p = 1 ∨ g p = -1) :
    let _ : Groupoid (Point g) := groupoid hg
    ∀ p q r : Point g, Nonempty (p ⟶ q) ∧
      (∀ x : p ⟶ q, x.1 = process g p q ∨ x.1 = -process g p q) ∧
      (∀ (x : p ⟶ q) (y : q ⟶ r), (x ≫ y).1 = x.1 * y.1) ∧
      ∀ x : p ⟶ q, (Groupoid.inv x).1 = x.1 * process g q p * process g q p :=
  fun _ _ _ => ⟨groupoid_connected hg _ _, fun x => x.2, fun _ _ => rfl, fun _ => rfl⟩

/-- Section 6.2: the two equations of the Clifford density element in `C₀,₁` are the Bohm
equations. -/
theorem bohm (m : ℝ) {R S : ℝ → ℝ → ℝ} (V : ℝ → ℝ → ℝ) (hs : Smooth R S) (hm : m ≠ 0) {t x : ℝ}
    (hR : R t x ≠ 0) :
    (I * (dt (wave R S) t x * conj (wave R S t x) + wave R S t x * conj (dt (wave R S) t x)) =
      hamiltonian m V (wave R S) t x * conj (wave R S t x) -
        wave R S t x * conj (hamiltonian m V (wave R S) t x) ↔
    dt (fun t x => R t x ^ 2) t x + dx (fun t x => R t x ^ 2 * dx S t x / m) t x = 0) ∧
    (I * (dt (wave R S) t x * conj (wave R S t x) - wave R S t x * conj (dt (wave R S) t x)) =
      hamiltonian m V (wave R S) t x * conj (wave R S t x) +
        wave R S t x * conj (hamiltonian m V (wave R S) t x) ↔
    dt S t x + dx S t x ^ 2 / (2 * m) + quantumPotential m R t x + V t x = 0) :=
  ⟨conservation m V hs t x, hamilton_jacobi m V hs hm hR⟩

/-- Section 8: the position points of the discrete Weyl algebra are orthogonal idempotents summing
to `1`, and with `U^(n+1) = 1` conjugation by `U` shifts them down by one. -/
theorem weyl_points {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω (n + 1)) {U V : A} (hUV : U * V = ω • (V * U)) (hU : U ^ (n + 1) = 1)
    (hV : V ^ (n + 1) = 1) :
    (∀ j l, j < n + 1 → l < n + 1 →
      point (n + 1) ω V j * point (n + 1) ω V l = if j = l then point (n + 1) ω V j else 0) ∧
    ∑ j ∈ Finset.range (n + 1), point (n + 1) ω V j = 1 ∧
    ∀ j, U * point (n + 1) ω V (j + 1) * U ^ n = point (n + 1) ω V j :=
  ⟨fun _ _ hj hl => point_mul hω hV hj hl, point_sum hω hV,
    point_conj hUV (hω.ne_zero (Nat.succ_ne_zero n)) hU⟩

end DisCoLean.Statements.Hiley
