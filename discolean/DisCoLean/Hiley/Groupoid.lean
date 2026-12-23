import DisCoLean.Hiley
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Hiley's groupoid of process, Kauffman's iterants and the fermions

Sections 1 and 3 of B. J. Hiley, *Process, distinction, groupoids and Clifford algebras* (2011,
[arXiv:1211.2107](https://arxiv.org/abs/1211.2107)), on the algebra of process of
`DisCoLean.Hiley`:

- section 1 calls the point `[P P]` an idempotent, which section 2 contradicts when it sets
  `[P P] = -1`;
- section 3.1 says the processes form a Brandt groupoid. With signs, the arrows from `p` to `q` are
  `[p q]` and `-[p q]`, and composition is the product of the algebra; this reading is ours;
- section 3.2 compares the product with Kauffman's iterants `[A, B]`, multiplied and added by
  components;
- section 3.3 lets fermionic operators `a`, `a†` act on iterants. The action is not printed: we read
  `[A, B]` as the column `(A, B)` and the operators as matrices, which gives every printed action
  but one.
-/

open CategoryTheory Matrix

namespace DisCoLean.Hiley

variable {R I : Type*} [CommRing R]

/-! ## Section 1: the point is not idempotent when its sign is `-1` -/

/-- Section 1 says the point `[P P]` is an idempotent. Over the reals, a point with `[P P] = -1`,
as the Lorentz and Pauli algebras of section 2 have, is an idempotent only in the zero algebra. -/
theorem point_idempotent_collapse {g : Option I → ℝ} {p : Option I} (hp : g p = -1)
    (h : process g p p * process g p p = process g p p) : Subsingleton (Process g) := by
  rw [process_self, hp, ← map_mul] at h
  have two : algebraMap ℝ (Process g) 2 = 0 := by
    rw [show (2 : ℝ) = -1 * -1 - -1 by norm_num, map_sub, h, sub_self]
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (algebraMap ℝ (Process g)), show (1 : ℝ) = 1 / 2 * 2 by norm_num, map_mul, two,
    mul_zero]

/-! ## Section 3.1: the groupoid of process -/

/-- The points, the objects of the groupoid of process. -/
@[nolint unusedArguments]
abbrev Point (_g : Option I → R) := Option I

/-- The arrows from `p` to `q`: the processes `[p q]` and `-[p q]`. -/
def Arrow (g : Option I → R) (p q : Option I) : Type _ :=
  {x : Process g // x = process g p q ∨ x = -process g p q}

variable {g : Option I → R}

omit [CommRing R] in
theorem pm_mul {A : Type*} [CommRing R] [Ring A] [Algebra R A] {P Q S x y : A} {c : R}
    (hc : c = 1 ∨ c = -1) (h : P * Q = c • S) (hx : x = P ∨ x = -P) (hy : y = Q ∨ y = -Q) :
    x * y = S ∨ x * y = -S := by
  rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [h]

variable (g) in
theorem process_mul_swap (p q : Option I) :
    process g p q * process g q p = (g q * g p) • (1 : Process g) := by
  rw [process_mul, process_self, Algebra.algebraMap_eq_smul_one, smul_smul]

theorem inv_mem (hg : ∀ p, g p = 1 ∨ g p = -1) {p q : Option I} (x : Arrow g p q) :
    x.1 * process g q p * process g q p = process g q p ∨
      x.1 * process g q p * process g q p = -process g q p := by
  have hc : g q * g p = 1 ∨ g q * g p = -1 := by
    rcases hg q with h | h <;> rcases hg p with h' | h' <;> simp [h, h']
  have key : process g p q * process g q p * process g q p = (g q * g p) • process g q p := by
    rw [process_mul_swap, smul_mul_assoc, one_mul]
  rcases x.2 with h | h <;> rw [h] <;> [skip; rw [neg_mul, neg_mul]] <;> rw [key] <;>
    rcases hc with hc | hc <;> simp [hc]

/-- For a metric with values `±1`, the signed processes form a groupoid, composed by the product of
the algebra of process. The inverse of `x : p ⟶ q` is `x * [q p] * [q p]`. -/
@[instance_reducible]
def groupoid (hg : ∀ p, g p = 1 ∨ g p = -1) : Groupoid (Point g) where
  Hom p q := Arrow g p q
  id p := ⟨1, by
    rcases hg p with h | h
    · exact Or.inl (by rw [process_self, h, map_one])
    · exact Or.inr (by rw [process_self, h, map_neg, map_one, neg_neg])⟩
  comp {p q r} x y := ⟨x.1 * y.1, pm_mul (hg q) (process_mul g p q r) x.2 y.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  inv {p q} x := ⟨x.1 * process g q p * process g q p, inv_mem hg x⟩
  inv_comp {p q} x := Subtype.ext <| by
    have hsq (p) : g p * g p = 1 := by rcases hg p with h | h <;> simp [h]
    change x.1 * process g q p * process g q p * x.1 = 1
    rcases x.2 with h | h <;> rw [h] <;>
      simp only [neg_mul, mul_neg, neg_neg, process_mul_swap, smul_mul_assoc, one_mul,
        mul_smul_comm, smul_smul] <;>
      rw [show g q * g p * (g p * g q) = 1 by linear_combination (g q * g q) * hsq p + hsq q,
        one_smul]
  comp_inv {p q} x := Subtype.ext <| by
    have hsq (p) : g p * g p = 1 := by rcases hg p with h | h <;> simp [h]
    change x.1 * (x.1 * process g q p * process g q p) = 1
    rcases x.2 with h | h <;> rw [h] <;>
      simp only [neg_mul, mul_neg, neg_neg, process_mul_swap, smul_mul_assoc, one_mul,
        mul_smul_comm, smul_smul, mul_one, smul_neg] <;>
      rw [show g q * g p * (g q * g p) = 1 by linear_combination (g q * g q) * hsq p + hsq q,
        one_smul]

/-- Composition in the groupoid is the product of the algebra of process. -/
theorem groupoid_comp (hg : ∀ p, g p = 1 ∨ g p = -1) {p q r : Point g}
    (x : @Quiver.Hom _ (groupoid hg).toQuiver p q) (y : @Quiver.Hom _ (groupoid hg).toQuiver q r) :
    (@CategoryStruct.comp _ (groupoid hg).toCategoryStruct _ _ _ x y).1 = x.1 * y.1 := rfl

/-- The groupoid is connected, a Brandt groupoid: `[p q]` goes from any point to any other. -/
theorem groupoid_connected (hg : ∀ p, g p = 1 ∨ g p = -1) (p q : Point g) :
    Nonempty (@Quiver.Hom _ (groupoid hg).toQuiver p q) :=
  ⟨⟨process g p q, Or.inl rfl⟩⟩

/-! ## Section 3.2: Kauffman's iterants -/

/-- Kauffman's product of iterants by components, `[A, B] * [C, D] = [A C, B D]`, gives
`[A, B] * [B, C] = B [A, C]`, the order of succession with the sign `B`. -/
theorem iterant_succession (A B C : R) : ((A, B) : R × R) * (B, C) = B • (A, C) := by
  ext <;> simp [mul_comm]

/-- The iterants with Kauffman's product commute, so the quaternions of section 2.1 are not a
subalgebra of them: Hiley's algebra is a special case of Kauffman's only in the product rule. -/
theorem quaternions_not_iterants {S : Type*} [CommRing S]
    (f : Process (fun _ : Option (Fin 2) => (1 : ℝ)) →+* S × S) : ¬Function.Injective f := by
  intro hf
  set g : Option (Fin 2) → ℝ := fun _ => 1
  have hc : process g none (some 0) * process g none (some 1) =
      process g none (some 1) * process g none (some 0) :=
    hf (by rw [map_mul, map_mul, mul_comm])
  rw [process_none_mul, process_none_mul,
    process_swap g (by simp : (some 0 : Option (Fin 2)) ≠ some 1)]
    at hc
  obtain ⟨-, -, h01⟩ := equivQuaternion_process (g := g) (by simp [g]) rfl rfl
  have := congrArg (fun x => (equivQuaternion (g := g) (by simp [g]) rfl rfl x).imK) hc
  simp [h01, g] at this
  norm_num at this

/-- No iterant swaps by Kauffman's product, so the `σₓ ∗ [A, B] = [B, A]` of section 3.3 is another
operation than the product by components. -/
theorem iterant_no_swap [Nontrivial R] : ¬∃ s : R × R, ∀ A B : R, s * (A, B) = (B, A) := by
  rintro ⟨s, hs⟩
  simpa using congrArg Prod.snd (hs 1 0)

/-! ## Section 3.3: fermions acting on iterants -/

/-- The annihilation operator `a`, as a matrix acting on the column `(A, B)`. -/
def ann : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]

/-- The creation operator `a†`. -/
def cre : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, 0]

/-- The relations of section 3.3 with `g = 1`: `[a, a†]₊ = 1` and `a² = 0 = a†²`. -/
theorem fermion : ann * cre + cre * ann = (1 : Matrix (Fin 2) (Fin 2) R) ∧
    ann * ann = (0 : Matrix (Fin 2) (Fin 2) R) ∧
    cre * cre = (0 : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two]

/-- `a ∗ [A, B] = [B, 0]` and `a† ∗ [A, B] = [0, A]`, as printed. -/
theorem fermion_act (A B : R) : ann *ᵥ ![A, B] = ![B, 0] ∧ cre *ᵥ ![A, B] = ![0, A] := by
  constructor <;> ext i <;> fin_cases i <;> simp [ann, cre]

/-- `σₓ = a + a†` swaps, `σₓ ∗ [A, B] = [B, A]`, as printed. -/
theorem sigma_x_act (A B : R) : (ann + cre) *ᵥ ![A, B] = ![B, A] := by
  ext i; fin_cases i <;> simp [ann, cre]

/-- The printed `σ_z = a - a†` gives `[B, -A]`, not the printed `[A, -B]`, and squares to `-1`. -/
theorem sigma_z_as_printed (A B : R) :
    (ann - cre) *ᵥ ![A, B] = ![B, -A] ∧
      (ann - cre) * (ann - cre) = (-1 : Matrix (Fin 2) (Fin 2) R) := by
  constructor
  · ext i; fin_cases i <;> simp [ann, cre]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two]

/-- In any ring, `σ_z = a - a†` with `σ_z² = 1` forces `2 = 0`. -/
theorem sigma_z_collapse {A : Type*} [Ring A] (x y : A) (hx : x * x = 0) (hy : y * y = 0)
    (hxy : x * y + y * x = 1) (hz : (x - y) * (x - y) = 1) : (2 : A) = 0 := by
  have : (x - y) * (x - y) = -1 := by
    rw [sub_mul, mul_sub, mul_sub, hx, hy, ← hxy]; abel
  rw [← one_add_one_eq_two]
  nth_rewrite 1 [← hz]; rw [this, neg_add_cancel]

/-- The corrected `σ_z = a a† - a† a` gives the printed `σ_z ∗ [A, B] = [A, -B]`. -/
theorem sigma_z_act (A B : R) : (ann * cre - cre * ann) *ᵥ ![A, B] = ![A, -B] := by
  ext i; fin_cases i <;> simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mulVec, dotProduct]

/-- The algebraic spinors `ψ_{L₁} = a a† + a†` and `ψ_{L₂} = a† a + a` copy one side of the
distinction onto the other, as printed, and lie in the principal left ideals of the idempotents
`a a†` and `a† a`. Over a field these ideals are minimal; over a general ring they need not be, e.g.
`2 M₂(ℤ) E₀₀` is a smaller left ideal inside `M₂(ℤ) E₀₀`. -/
theorem spinor_act (A B : R) :
    (ann * cre + cre) *ᵥ ![A, B] = ![A, A] ∧ (cre * ann + ann) *ᵥ ![A, B] = ![B, B] ∧
    (ann * cre + cre) * (ann * cre) = (ann * cre + cre : Matrix (Fin 2) (Fin 2) R) ∧
    (cre * ann + ann) * (cre * ann) = (cre * ann + ann : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ann, cre, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[A, 0]` acts as the vacuum, `a ∗ [A, 0] = 0`, and `[0, B]` as the plenum, `a† ∗ [0, B] = 0`. -/
theorem vacuum_plenum (A B : R) : ann *ᵥ ![A, 0] = 0 ∧ cre *ᵥ ![0, B] = 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [ann, cre]

end DisCoLean.Hiley
