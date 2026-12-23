import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Semiring
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Defs

/-! # Core varieties of 2-rigs

The algebra of section 8 of F. William Lawvere, *Core varieties, extensivity, and rig geometry*
(2008, [TAC 20(14)](http://www.tac.mta.ca/tac/volumes/20/14/20-14.pdf)), pages 501 and 502. A rig
is a commutative semiring, and a 2-rig one where `1 + 1 = 1`, so that addition is idempotent and
`a ≤ b` means `a + b = b`. A core variety is given by equations whose solutions in every algebra
form a subalgebra.

The rest of the paper (Euler's principle, extensivity, the inexactness of affine schemes, the
Frobenius analysis of an object) is programmatic and has no statement to formalise here.
-/

namespace DisCoLean.RigGeometry

variable {R : Type*} [CommSemiring R]

/-- A 2-rig: a rig where `1 + 1 = 1`. -/
def IsTwoRig (R : Type*) [CommSemiring R] : Prop := (1 : R) + 1 = 1

/-- The order of the semilattice of a 2-rig. -/
def Le (a b : R) : Prop := a + b = b

variable (h : IsTwoRig R)
include h

theorem add_self (x : R) : x + x = x := by
  calc x + x = x * (1 + 1) := by ring
    _ = x := by rw [h, mul_one]

/-- An element below a sum with it is below it: `a + c = b` gives `a ≤ b`. -/
theorem le_of_add_eq {a b c : R} (hab : a + c = b) : Le a b := by
  rw [Le, ← hab, ← add_assoc, add_self h]

theorem le_mul_of_le {a b c d : R} (hab : Le a b) (hcd : Le c d) : Le (a * c) (b * d) :=
  le_of_add_eq h (c := a * d + b * c + b * d) (by
    rw [Le] at hab hcd
    calc a * c + (a * d + b * c + b * d) = (a + b) * (c + d) := by ring
      _ = b * d := by rw [hab, hcd])

/-- Page 501, as printed: "`x + 1` is not necessarily idempotent even if `x` is". It is: in a
2-rig `(x + 1)² = x² + 2x + 1 = x + 1`. The variety of idempotent 2-rigs is still not a core
variety, since a sum of idempotents need not be one (`idempotents_not_closed`). -/
theorem idempotent_add_one {x : R} (hx : x * x = x) : (x + 1) * (x + 1) = x + 1 := by
  calc (x + 1) * (x + 1) = x * x + (x + x) + 1 := by ring
    _ = x + 1 := by rw [hx, add_self h, add_self h]

omit h in
/-- `x + 1 = 1`, i.e. `x ≤ 1`, makes `y * x ≤ y`. -/
theorem mul_le_of_le_one {x : R} (hx : x + 1 = 1) (y : R) : Le (y * x) y := by
  rw [Le]; calc y * x + y = y * (x + 1) := by ring
    _ = y := by rw [hx, mul_one]

/-- Page 501: the elements with `x² = x` and `x + 1 = 1` are closed under addition... -/
theorem core_add {x y : R} (hx : x * x = x ∧ x + 1 = 1) (hy : y * y = y ∧ y + 1 = 1) :
    (x + y) * (x + y) = x + y ∧ (x + y) + 1 = 1 := by
  refine ⟨?_, by rw [add_assoc, hy.2, hx.2]⟩
  have hxy : x * y + x = x := mul_le_of_le_one hy.2 x
  calc (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := by ring
    _ = x * y + x + y := by rw [hx.1, hy.1, add_self h]; ring
    _ = x + y := by rw [hxy]

omit h in
/-- ... and multiplication... -/
theorem core_mul {x y : R} (hx : x * x = x ∧ x + 1 = 1) (hy : y * y = y ∧ y + 1 = 1) :
    (x * y) * (x * y) = x * y ∧ x * y + 1 = 1 := by
  refine ⟨by rw [mul_mul_mul_comm, hx.1, hy.1], ?_⟩
  have hxy : x * y + x = x := mul_le_of_le_one hy.2 x
  calc x * y + 1 = (x * y + x) + 1 := by rw [add_assoc, hx.2]
    _ = 1 := by rw [hxy, hx.2]

/-- ... and multiplication is the infimum for the order of addition: the core variety is that of
distributive lattices. -/
theorem core_mul_isGLB {x y : R} (hx : x * x = x ∧ x + 1 = 1) (hy : y * y = y ∧ y + 1 = 1) :
    Le (x * y) x ∧ Le (x * y) y ∧ ∀ z : R, z * z = z → Le z x → Le z y → Le (z * y) (x * y) ∧
      Le z (x * y) := by
  refine ⟨mul_le_of_le_one hy.2 x, by rw [mul_comm]; exact mul_le_of_le_one hx.2 y,
    fun z hz hzx hzy => ⟨le_mul_of_le h hzx (by rw [Le, add_self h]), ?_⟩⟩
  have := le_mul_of_le h hzx hzy
  rwa [hz] at this

omit h in
/-- Page 502: the elements with `x + 1 = 1` are closed under addition and multiplication. -/
theorem le_one_add_mul {x y : R} (hx : x + 1 = 1) (hy : y + 1 = 1) :
    (x + y) + 1 = 1 ∧ x * y + 1 = 1 := by
  refine ⟨by rw [add_assoc, hy, hx], ?_⟩
  calc x * y + 1 = (x * y + x) + 1 := by rw [add_assoc, hx]
    _ = 1 := by rw [mul_le_of_le_one hy x, hx]

omit h in
/-- Page 502: where every element is below `1`, `b` dividing `a` gives `a ≤ b`. -/
theorem le_of_dvd (le_one : ∀ x : R, x + 1 = 1) {a b : R} (hab : b ∣ a) : Le a b := by
  obtain ⟨c, rfl⟩ := hab
  exact mul_le_of_le_one (le_one c) b

/-- Page 502: the elements with `x ≤ x²` are closed under addition and multiplication. -/
theorem le_sq_add_mul {x y : R} (hx : Le x (x * x)) (hy : Le y (y * y)) :
    Le (x + y) ((x + y) * (x + y)) ∧ Le (x * y) ((x * y) * (x * y)) := by
  refine ⟨?_, by rw [mul_mul_mul_comm]; exact le_mul_of_le h hx hy⟩
  rw [Le] at hx hy ⊢
  calc x + y + (x + y) * (x + y) = (x + x * x) + (y + y * y) + (x * y + x * y) := by ring
    _ = x * x + y * y + x * y := by rw [hx, hy, add_self h]
    _ = (x + y) * (x + y) := by
      calc x * x + y * y + x * y = x * x + (x * y + x * y) + y * y := by rw [add_self h]; ring
        _ = (x + y) * (x + y) := by ring

/-- Page 502: an element belongs to this variety as soon as some `y` proves it, `x + y = x²`. -/
theorem le_sq_of_add_eq {x y : R} (hxy : x + y = x * x) : Le x (x * x) :=
  le_of_add_eq h hxy

/-! ## Idempotent 2-rigs are not a core variety

The subsets of the Klein four-group `K`, with union as addition and pointwise product as
multiplication, form a 2-rig. Its subgroups `{1, a}` and `{1, b}` are idempotent, and their union is
not: its square is the whole group. -/

open Pointwise

omit h

/-- The Klein four-group, written multiplicatively. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The subsets of the Klein four-group form a 2-rig. -/
theorem klein_isTwoRig : IsTwoRig (SetSemiring Klein) := by
  unfold IsTwoRig
  apply SetSemiring.down.injective
  simp [SetSemiring.down_add]

/-- The subgroup `{1, a}` of the Klein four-group. -/
def kleinLeft : Finset Klein := {1, Multiplicative.ofAdd (1, 0)}

/-- The subgroup `{1, b}` of the Klein four-group. -/
def kleinRight : Finset Klein := {1, Multiplicative.ofAdd (0, 1)}

/-- Page 501: a sum of idempotents need not be idempotent, so the idempotent 2-rigs are not a core
variety. -/
theorem idempotents_not_closed : ∃ x y : SetSemiring Klein,
    x * x = x ∧ y * y = y ∧ (x + y) * (x + y) ≠ x + y := by
  refine ⟨(kleinLeft : Set Klein).up, (kleinRight : Set Klein).up, ?_, ?_, ?_⟩
  · rw [← Set.up_mul, ← Finset.coe_mul, show kleinLeft * kleinLeft = kleinLeft by decide]
  · rw [← Set.up_mul, ← Finset.coe_mul, show kleinRight * kleinRight = kleinRight by decide]
  · rw [← Set.up_union, ← Finset.coe_union, ← Set.up_mul, ← Finset.coe_mul]
    intro hxy
    have := congrArg SetSemiring.down hxy
    simp only [SetSemiring.down_up, Finset.coe_inj] at this
    exact absurd this (by decide)

end DisCoLean.RigGeometry
