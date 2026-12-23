import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # Clifford algebras of diagonal forms, primitive idempotents and minimal left ideals

The algebra shared by B. J. Hiley and R. E. Callaghan, *The Clifford algebra approach to quantum
mechanics A and B* (2010, [arXiv:1011.4031](https://arxiv.org/abs/1011.4031) and
[arXiv:1011.4033](https://arxiv.org/abs/1011.4033)). Both papers start from a primitive idempotent
`ε` of a Clifford algebra and the minimal left ideal `𝒜 ε` it generates. Mathlib has Clifford
algebras but no primitive idempotents, so this file defines them, with minimal left ideals as the
atoms of the lattice of left ideals, and proves that the matrix unit `E₀₀` of a matrix algebra over
a division ring is a primitive idempotent generating a minimal left ideal. A ring isomorphism
carries both properties, which is how the papers' idempotents are shown primitive: each Clifford
algebra here is isomorphic to a matrix algebra by a representation that sends the idempotent to
`E₀₀`.

`Cl q` is the Clifford algebra of the diagonal form `∑ qᵢ xᵢ²` on `Fin n → R`, with generators
`e i` satisfying `e i * e i = q i` and `e j * e i = -(e i * e j)` for `i ≠ j`. The tactic `cl_norm`
sorts every product of generators, so that two expressions in the generators are equal when
`module` closes the sorted forms.
-/

open CliffordAlgebra

namespace DisCoLean.HileyCallaghan

/-! ## Primitive idempotents and minimal left ideals -/

section Ideals

variable {A B : Type*} [Ring A] [Ring B]

/-- An idempotent is primitive when it is nonzero and is not the sum of two nonzero orthogonal
idempotents: the only idempotents `f` below it, `f * ε = f = ε * f`, are `0` and `ε`. -/
def IsPrimitiveIdempotent (ε : A) : Prop :=
  IsIdempotentElem ε ∧ ε ≠ 0 ∧
    ∀ f : A, IsIdempotentElem f → f * ε = f → ε * f = f → f = 0 ∨ f = ε

/-- A minimal left ideal is an atom of the lattice of left ideals `Submodule A A`. -/
abbrev IsMinimalLeftIdeal (L : Submodule A A) : Prop := IsAtom L

theorem mem_span_singleton_idempotent {ε x : A} (h : IsIdempotentElem ε) :
    x ∈ Submodule.span A {ε} ↔ x * ε = x := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [smul_eq_mul, mul_assoc, h.eq]
  · intro hx
    exact ⟨x, hx⟩

/-- The left ideal of an idempotent `ε` is minimal when `ε ≠ 0` and each nonzero element `x = x ε`
of it generates `ε`. -/
theorem isMinimalLeftIdeal_span_iff {ε : A} (h : IsIdempotentElem ε) :
    IsMinimalLeftIdeal (Submodule.span A {ε}) ↔
      ε ≠ 0 ∧ ∀ x : A, x * ε = x → x ≠ 0 → ∃ a : A, a * x = ε := by
  constructor
  · intro hat
    refine ⟨fun h0 => hat.1 (by simp [h0]), fun x hx hx0 => ?_⟩
    have hle : Submodule.span A {x} ≤ Submodule.span A {ε} :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ((mem_span_singleton_idempotent h).2 hx)
    rcases hat.le_iff.1 hle with hbot | heq
    · exact absurd (by simpa using hbot) hx0
    · have : ε ∈ Submodule.span A {x} := heq ▸ Submodule.mem_span_singleton_self ε
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨a, ha⟩
  · rintro ⟨h0, hgen⟩
    refine ⟨by simpa using h0, fun L hL => ?_⟩
    by_contra hne
    have hLbot : L ≠ ⊥ := hne
    obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLbot
    have hxε : x * ε = x := (mem_span_singleton_idempotent h).1 (hL.le hxL)
    obtain ⟨a, ha⟩ := hgen x hxε hx0
    have : Submodule.span A {ε} ≤ L :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (ha ▸ L.smul_mem a hxL)
    exact hL.ne (le_antisymm hL.le this)

theorem IsPrimitiveIdempotent.map {ε : A} (h : IsPrimitiveIdempotent ε) (φ : A ≃+* B) :
    IsPrimitiveIdempotent (φ ε) := by
  obtain ⟨hid, h0, hmin⟩ := h
  refine ⟨hid.map φ, by simpa using h0, fun f hf hfε hεf => ?_⟩
  have := hmin (φ.symm f) (by simpa using hf.map φ.symm.toRingHom)
    (by simpa using congrArg φ.symm hfε) (by simpa using congrArg φ.symm hεf)
  rcases this with h1 | h1
  · left; simpa using congrArg φ h1
  · right; simpa using congrArg φ h1

theorem isMinimalLeftIdeal_map {ε : A} (h : IsIdempotentElem ε)
    (hmin : IsMinimalLeftIdeal (Submodule.span A {ε})) (φ : A ≃+* B) :
    IsMinimalLeftIdeal (Submodule.span B {φ ε}) := by
  obtain ⟨h0, hgen⟩ := (isMinimalLeftIdeal_span_iff h).1 hmin
  refine (isMinimalLeftIdeal_span_iff (h.map φ)).2 ⟨by simpa using h0, fun x hx hx0 => ?_⟩
  obtain ⟨a, ha⟩ := hgen (φ.symm x) (by simpa using congrArg φ.symm hx) (by simpa using hx0)
  exact ⟨φ a, by simpa using congrArg φ ha⟩

/-- Conjugating a primitive idempotent by a unit gives a primitive idempotent. -/
theorem IsPrimitiveIdempotent.conj {ε : A} (h : IsPrimitiveIdempotent ε) (u : Aˣ) :
    IsPrimitiveIdempotent ((u : A) * ε * ↑u⁻¹) :=
  h.map
    { toFun x := u * x * ↑u⁻¹
      invFun x := ↑u⁻¹ * x * u
      left_inv x := by simp [mul_assoc]
      right_inv x := by simp [mul_assoc]
      map_mul' x y := by simp [mul_assoc]
      map_add' x y := by simp [mul_add, add_mul] }

end Ideals

/-! ## The matrix unit `E₀₀` -/

section Matrix

variable {D : Type*} [DivisionRing D] {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
theorem single_ne_zero (i : m) : Matrix.single i i (1 : D) ≠ 0 := fun h => by
  simpa using congrFun (congrFun h i) i

theorem isIdempotentElem_single (i : m) : IsIdempotentElem (Matrix.single i i (1 : D)) := by
  simp [IsIdempotentElem, Matrix.single_mul_single_same]

theorem single_mul_mul_single (i : m) (f : Matrix m m D) :
    Matrix.single i i 1 * f * Matrix.single i i 1 = Matrix.single i i (f i i) := by
  simp [Matrix.single_mul_mul_single]

/-- `E₀₀` is a primitive idempotent of a matrix algebra over a division ring. -/
theorem isPrimitiveIdempotent_single (i : m) : IsPrimitiveIdempotent (Matrix.single i i (1 : D)) := by
  refine ⟨isIdempotentElem_single i, single_ne_zero i, fun f hf hfε hεf => ?_⟩
  have hf' : f = Matrix.single i i (f i i) := by
    rw [← single_mul_mul_single, hεf, hfε]
  have hsq : f i i * f i i = f i i := by
    have := congrFun (congrFun hf.eq i) i
    rw [hf'] at this
    simpa [Matrix.single_mul_single_same] using this
  rcases (IsIdempotentElem.iff_eq_zero_or_one (p := f i i)).1 hsq with h | h
  · left; rw [hf', h]; simp
  · right; rw [hf', h]

/-- `E₀₀` generates a minimal left ideal: the matrices supported on its column. -/
theorem isMinimalLeftIdeal_single (i : m) :
    IsMinimalLeftIdeal (Submodule.span (Matrix m m D) {Matrix.single i i (1 : D)}) := by
  refine (isMinimalLeftIdeal_span_iff (isIdempotentElem_single i)).2
    ⟨single_ne_zero i, fun x hx hx0 => ?_⟩
  have hcol : ∀ a b, b ≠ i → x a b = 0 := by
    intro a b hb
    have := congrFun (congrFun hx a) b
    rw [← this]
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hb]
  obtain ⟨k, hk⟩ : ∃ k, x k i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx0 (Matrix.ext fun a b => by
      by_cases hb : b = i
      · subst hb; simp [hall a]
      · simp [hcol a b hb])
  refine ⟨Matrix.single i k (x k i)⁻¹, ?_⟩
  ext a b
  by_cases ha : a = i
  · subst ha
    rw [Matrix.single_mul_apply_same]
    by_cases hb : b = a
    · subst hb; simp [hk]
    · simp [hcol k b hb, Matrix.single_apply, Ne.symm hb]
  · rw [Matrix.single_mul_apply_of_ne (h := ha)]
    simp [Matrix.single_apply, Ne.symm ha]

end Matrix

/-! ## Clifford algebras of diagonal forms -/

section Clifford

variable {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → R)

/-- The diagonal quadratic form `∑ qᵢ xᵢ²`. -/
abbrev diag : QuadraticForm R (Fin n → R) := QuadraticMap.weightedSumSquares R q

/-- The Clifford algebra of the diagonal form `∑ qᵢ xᵢ²`. -/
abbrev Cl := CliffordAlgebra (diag q)

/-- The generator `eᵢ`. -/
def e (i : Fin n) : Cl q := ι _ (Pi.single i (1 : R))

theorem e_mul_self (i : Fin n) : e q i * e q i = q i • 1 := by
  rw [e, ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem e_mul_e {i j : Fin n} (h : i ≠ j) : e q j * e q i = -(e q i * e q j) := by
  refine ι_mul_ι_comm_of_isOrtho ?_
  simp only [QuadraticMap.isOrtho_def, QuadraticMap.weightedSumSquares_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

theorem e_mul_e_of_lt {i j : Fin n} (h : i < j) : e q j * e q i = -(e q i * e q j) :=
  e_mul_e q h.ne

theorem e_mul_e_mul_of_lt {i j : Fin n} (h : i < j) (x : Cl q) :
    e q j * (e q i * x) = -(e q i * (e q j * x)) := by
  rw [← mul_assoc, e_mul_e_of_lt q h, neg_mul, mul_assoc]

theorem e_mul_e_mul_self (i : Fin n) (x : Cl q) : e q i * (e q i * x) = q i • x := by
  rw [← mul_assoc, e_mul_self, smul_mul_assoc, one_mul]

@[simp] theorem reverse_e (i : Fin n) : reverse (e q i) = e q i := reverse_ι _

@[simp] theorem involute_e (i : Fin n) : involute (e q i) = -e q i := involute_ι _

theorem ι_eq_sum (v : Fin n → R) : ι (diag q) v = ∑ i, v i • e q i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e, ← map_smul]
  congr 1
  ext j
  by_cases h : j = i <;> simp [Pi.single_apply, h]

/-- Clifford conjugation `x ↦ x̃`, the anti-automorphism that negates the generators: it is
`+, -, -, +` on the grades `0, 1, 2, 3` and `+` on the grade `4` of `C(1,3)`. -/
def conj : Cl q →ₗ[R] Cl q := reverse.comp (involute : Cl q →ₐ[R] Cl q).toLinearMap

@[simp] theorem conj_apply (x : Cl q) : conj q x = reverse (involute x) := rfl

theorem conj_mul (x y : Cl q) : conj q (x * y) = conj q y * conj q x := by
  simp [reverse.map_mul]

/-- A family that contains `1` and is closed, up to scalars, under multiplication by the
generators on the right spans the Clifford algebra. -/
theorem span_eq_top {m : ℕ} (b : Fin m → Cl q) (h1 : (1 : Cl q) ∈ Submodule.span R (Set.range b))
    (hmul : ∀ k i, b k * e q i ∈ Submodule.span R (Set.range b)) :
    Submodule.span R (Set.range b) = ⊤ := by
  refine Submodule.eq_top_iff'.2
    (CliffordAlgebra.right_induction (diag q) (P := fun x => x ∈ Submodule.span R (Set.range b)) ?_ ?_ ?_)
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1
  · exact fun _ _ => Submodule.add_mem _
  · intro v x hx
    rw [ι_eq_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact hmul k i
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

end Clifford

/-- A linear map onto a space of dimension `m` from a space spanned by `m` vectors is injective. -/
theorem injective_of_surjective_of_span {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {m : ℕ} (b : Fin m → V)
    (hb : Submodule.span K (Set.range b) = ⊤) (f : V →ₗ[K] W) (hf : Function.Surjective f)
    (hW : Module.finrank K W = m) : Function.Injective f := by
  classical
  have : Module.Finite K V := ⟨⟨Finset.univ.image b, by simpa using hb⟩⟩
  have hV : Module.finrank K V ≤ m := by
    have := finrank_range_le_card (R := K) b
    rw [Set.finrank, hb, finrank_top, Fintype.card_fin] at this
    exact this
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top, hW] at hsum
  have : Module.finrank K (LinearMap.ker f) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.1 this

/-- Expand Clifford conjugation and reversion of an expression in the generators. -/
macro "cl_expand" : tactic => `(tactic| (simp only [conj_apply, map_add, map_sub, map_smul,
  map_neg, map_one, map_mul, reverse.map_mul, reverse.map_one, involute_e, reverse_e, neg_mul,
  mul_neg, neg_neg, smul_neg, sub_neg_eq_add]))

/-- Sort the products of generators of a diagonal Clifford algebra and push scalars out. -/
macro "cl_norm" : tactic => `(tactic| (simp (disch := decide) only [add_mul, mul_add, sub_mul,
  mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, e_mul_e_mul_self,
  e_mul_self, e_mul_e_mul_of_lt, e_mul_e_of_lt, neg_mul, mul_neg, smul_neg, neg_neg, smul_add,
  smul_sub, smul_smul, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, one_smul]))

/-- Expand conjugations, sort products, evaluate the signature with the given lemmas, and close
the goal by `module`. -/
macro "cl_auto" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ((try cl_expand) <;> (try cl_norm) <;>
  (try simp only [$ts,*]) <;> (try simp only [one_smul, neg_smul, smul_neg, neg_neg]) <;>
  (try module)))

end DisCoLean.HileyCallaghan
