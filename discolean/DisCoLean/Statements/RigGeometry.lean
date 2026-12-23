import DisCoLean.RigGeometry

/-! # Core varieties of 2-rigs

Section 8 of Lawvere, *Core varieties, extensivity, and rig geometry* (2008). -/

open DisCoLean.RigGeometry

namespace DisCoLean.Statements.RigGeometry

variable {R : Type*} [CommSemiring R] (h : IsTwoRig R)
include h

/-- Page 501, against the paper: in a 2-rig `x + 1` is idempotent whenever `x` is. -/
theorem idempotent_add_one {x : R} (hx : x * x = x) : (x + 1) * (x + 1) = x + 1 :=
  DisCoLean.RigGeometry.idempotent_add_one h hx

/-- Page 501: `x² = x, x + 1 = 1` is a core variety, its solutions containing `0` and `1` and
closed under addition and multiplication, and multiplication is their infimum for the order of
addition: the distributive lattices. -/
theorem distributive_lattices :
    ((0 : R) * 0 = 0 ∧ (0 : R) + 1 = 1) ∧ ((1 : R) * 1 = 1 ∧ (1 : R) + 1 = 1) ∧
    ∀ {x y : R}, (x * x = x ∧ x + 1 = 1) → (y * y = y ∧ y + 1 = 1) →
      ((x + y) * (x + y) = x + y ∧ x + y + 1 = 1) ∧ (x * y * (x * y) = x * y ∧ x * y + 1 = 1) ∧
      (Le (x * y) x ∧ Le (x * y) y ∧ ∀ z : R, z * z = z → Le z x → Le z y → Le z (x * y)) :=
  ⟨⟨mul_zero 0, zero_add 1⟩, ⟨mul_one 1, h⟩,
    fun hx hy => ⟨core_add h hx hy, core_mul hx hy, core_mul_isGLB h hx hy⟩⟩

/-- Page 502: `x + 1 = 1` is a core variety, its solutions containing `0` and `1` and closed under
addition and multiplication; in it divisibility reverses the order. -/
theorem tropical : (0 : R) + 1 = 1 ∧ (1 : R) + 1 = 1 ∧
    ∀ {x y : R}, x + 1 = 1 → y + 1 = 1 → (x + y) + 1 = 1 ∧ x * y + 1 = 1 :=
  ⟨zero_add 1, h, fun hx hy => le_one_add_mul hx hy⟩

/-- Page 502: `x ≤ x²` is a core variety, its solutions containing `0` and `1` and closed under
addition and multiplication. -/
theorem dimension : Le (0 : R) (0 * 0) ∧ Le (1 : R) (1 * 1) ∧
    ∀ {x y : R}, Le x (x * x) → Le y (y * y) →
      Le (x + y) ((x + y) * (x + y)) ∧ Le (x * y) ((x * y) * (x * y)) :=
  ⟨by rw [Le, mul_zero, add_zero], by rw [Le, mul_one]; exact h, fun hx hy => le_sq_add_mul h hx hy⟩

omit h in
/-- Page 501, the conclusion that holds: idempotents are not closed under addition in every 2-rig,
so the idempotent 2-rigs are not a core variety. -/
theorem idempotents_not_core : ∃ (R : Type) (_ : CommSemiring R), IsTwoRig R ∧
    ∃ x y : R, x * x = x ∧ y * y = y ∧ (x + y) * (x + y) ≠ x + y :=
  ⟨SetSemiring Klein, inferInstance, klein_isTwoRig, idempotents_not_closed⟩

end DisCoLean.Statements.RigGeometry
