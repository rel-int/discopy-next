import DisCoLean.HileyHeisenberg
import Mathlib.Analysis.Complex.Basic

/-! # The Heisenberg algebra has no idempotent, and the vacuum projector extends it

Bohm, Davies and Hiley (2006), section 1, and Hiley (2014), section 4, for the Born–Jordan algebra
`[x, p] = i` and for the boson algebra `[a, a†] = 1`. The proofs are in
`DisCoLean.HileyHeisenberg`, for any nonzero commutator over a field of characteristic zero. -/

open DisCoLean.HileyHeisenberg Complex

namespace DisCoLean.Statements.HileyHeisenberg

/-- The Born–Jordan algebra has no idempotent but `0` and `1`, and no minimal left ideal. -/
theorem born_jordan :
    (∀ E : Heisenberg I, IsIdempotentElem E → E = 0 ∨ E = 1) ∧
    ∀ L : Ideal (Heisenberg I), L ≠ ⊥ → ∃ L' < L, L' ≠ ⊥ :=
  ⟨fun _ => idempotent_eq I_ne_zero, no_minimal_left_ideal I_ne_zero⟩

/-- In the boson algebra, represented on `ℂ[t]` with `a = d/dt` and `a† = t`, the vacuum projector
`Ω` is a primitive idempotent with `a Ω = 0` and `Ω a† = 0` that the algebra does not contain. -/
theorem boson_vacuum :
    IsIdempotentElem (vacuum ℂ) ∧ vacuum ℂ ≠ 0 ∧ vacuum ℂ ≠ 1 ∧
      (∀ A, ∃ k : ℂ, vacuum ℂ * A * vacuum ℂ = k • vacuum ℂ) ∧
      fock 1 (x 1) * vacuum ℂ = 0 ∧ vacuum ℂ * fock 1 (p 1) = 0 ∧
      vacuum ℂ ∉ (fock (1 : ℂ)).range ∧
      ∀ E : Heisenberg (1 : ℂ), IsIdempotentElem E → E = 0 ∨ E = 1 :=
  ⟨(vacuum_spec one_ne_zero).1, (vacuum_spec one_ne_zero).2.1, (vacuum_spec one_ne_zero).2.2.1,
    (vacuum_spec one_ne_zero).2.2.2.1, (vacuum_spec one_ne_zero).2.2.2.2.1,
    (vacuum_spec one_ne_zero).2.2.2.2.2.1, (vacuum_spec one_ne_zero).2.2.2.2.2.2,
    fun _ => idempotent_eq one_ne_zero⟩

end DisCoLean.Statements.HileyHeisenberg
