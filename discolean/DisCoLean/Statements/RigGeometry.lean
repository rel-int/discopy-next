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

/-- Page 501: `x² = x, x + 1 = 1` is a core variety, the distributive lattices. -/
theorem distributive_lattices {x y : R} (hx : x * x = x ∧ x + 1 = 1)
    (hy : y * y = y ∧ y + 1 = 1) :
    ((x + y) * (x + y) = x + y ∧ x + y + 1 = 1) ∧ (x * y * (x * y) = x * y ∧ x * y + 1 = 1) :=
  ⟨core_add h hx hy, core_mul hx hy⟩

omit h in
/-- Page 502: `x + 1 = 1` is a core variety, in which divisibility reverses the order. -/
theorem tropical {x y : R} (hx : x + 1 = 1) (hy : y + 1 = 1) : (x + y) + 1 = 1 ∧ x * y + 1 = 1 :=
  le_one_add_mul hx hy

/-- Page 502: `x ≤ x²` is a core variety. -/
theorem dimension {x y : R} (hx : Le x (x * x)) (hy : Le y (y * y)) :
    Le (x + y) ((x + y) * (x + y)) ∧ Le (x * y) ((x * y) * (x * y)) :=
  le_sq_add_mul h hx hy

omit h in
/-- Page 501, the conclusion that holds: idempotents are not closed under addition in every 2-rig,
so the idempotent 2-rigs are not a core variety. -/
theorem idempotents_not_core : ∃ (R : Type) (_ : CommSemiring R), IsTwoRig R ∧
    ∃ x y : R, x * x = x ∧ y * y = y ∧ (x + y) * (x + y) ≠ x + y :=
  ⟨SetSemiring Klein, inferInstance, klein_isTwoRig, idempotents_not_closed⟩

end DisCoLean.Statements.RigGeometry
