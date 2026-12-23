import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Tactic.LinearCombination

/-! # Hiley's algebra of process

Section 2 of B. J. Hiley, *Process, distinction, groupoids and Clifford algebras* (2011,
[arXiv:1211.2107](https://arxiv.org/abs/1211.2107)): the processes `[p q]` between the points `P₀`
and `Pᵢ` generate an algebra by orientation, `[q p] = -[p q]`, and the order of succession,
`[p q] • [q r] = ± [p r]`. The paper leaves the sign open and takes `[p p]` to be `1` or `-1`
case by case. We supply the rule for it: the sign of a succession is the value of the point it goes
through, a metric `g`, so that `[p p] = g p` and `[p q] • [q r] = g q • [p r]`. The algebra is then
a Clifford algebra for every finite set of points and every metric with `(g P₀)² = 1`.
-/

open CliffordAlgebra

namespace DisCoLean.Hiley

variable {R I : Type*} [CommRing R] (g : Option I → R)

/-- The relations between processes. The point `P₀` is `none`. -/
inductive Rel : FreeAlgebra R (Option I × Option I) → FreeAlgebra R (Option I × Option I) → Prop
  | point (p) : Rel (.ι R (p, p)) (algebraMap R _ (g p))
  | orientation {p q} : p ≠ q → Rel (.ι R (q, p)) (-.ι R (p, q))
  | succession (p q r) : Rel (.ι R (p, q) * .ι R (q, r)) (g q • .ι R (p, r))

/-- The algebra of process on the points `P₀` and `Pᵢ`. -/
def Process := RingQuot (Rel g)

instance : Ring (Process g) := inferInstanceAs (Ring (RingQuot (Rel g)))

instance : Algebra R (Process g) := inferInstanceAs (Algebra R (RingQuot (Rel g)))

/-- The process an expression in the brackets denotes. -/
def mk : FreeAlgebra R (Option I × Option I) →ₐ[R] Process g := RingQuot.mkAlgHom R (Rel g)

variable {g} in
theorem mk_rel {a b} (h : Rel g a b) : mk g a = mk g b := RingQuot.mkAlgHom_rel R h

/-- The process `[p q]` from `p` to `q`. -/
def process (p q : Option I) : Process g := mk g (.ι R (p, q))

theorem process_self (p : Option I) : process g p p = algebraMap R _ (g p) := by
  simpa [process] using mk_rel (Rel.point (g := g) p)

theorem process_swap {p q : Option I} (h : p ≠ q) : process g q p = -process g p q := by
  simpa [process] using mk_rel (Rel.orientation (g := g) h)

theorem process_mul (p q r : Option I) :
    process g p q * process g q r = g q • process g p r := by
  simpa [process] using mk_rel (Rel.succession (g := g) p q r)

theorem process_sq (i : I) : process g none (some i) * process g none (some i) =
    algebraMap R _ (-(g none * g (some i))) := by
  rw [← neg_neg (process g none (some i) * _), ← mul_neg,
    ← process_swap g (Option.some_ne_none i).symm, process_mul, process_self, Algebra.smul_def,
    ← map_mul, ← map_neg, mul_comm]

/-- Two processes from `P₀` compose through it. -/
theorem process_none_mul (i j : I) : process g none (some i) * process g none (some j) =
    -(g none • process g (some i) (some j)) := by
  rw [← process_mul, process_swap g (Option.some_ne_none i).symm, neg_mul, neg_neg]

theorem process_anticommute {i j : I} (h : i ≠ j) :
    process g none (some i) * process g none (some j) +
      process g none (some j) * process g none (some i) = 0 := by
  rw [process_none_mul, process_none_mul, process_swap g (fun hij => h (Option.some.inj hij)),
    smul_neg]
  simp

variable [Fintype I]

/-- The quadratic form of the metric: `eᵢ² = -g P₀ g Pᵢ`. -/
def form : QuadraticForm R (I → R) :=
  QuadraticMap.weightedSumSquares R fun i => -(g none * g (some i))

variable [DecidableEq I]

/-- The generator `eᵢ` of the Clifford algebra. -/
def e (i : I) : CliffordAlgebra (form g) := ι _ (Pi.single i 1)

theorem e_mul_self (i : I) : e g i * e g i = algebraMap R _ (-(g none * g (some i))) := by
  rw [e, ι_sq_scalar]
  simp [form, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem e_mul_e {i j : I} (h : i ≠ j) : e g j * e g i = -(e g i * e g j) := by
  refine ι_mul_ι_comm_of_isOrtho ?_
  simp only [QuadraticMap.isOrtho_def, form, QuadraticMap.weightedSumSquares_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

/-- The process `[p q]` in the Clifford algebra: `[P₀ Pᵢ] = eᵢ` and `[Pᵢ Pⱼ] = -g P₀ eᵢ eⱼ`. -/
def image : Option I → Option I → CliffordAlgebra (form g)
  | none, none => algebraMap R _ (g none)
  | none, some i => e g i
  | some i, none => -e g i
  | some i, some j => -(g none • (e g i * e g j))

variable {g}

theorem image_self (hg : g none * g none = 1) (p : Option I) :
    image g p p = algebraMap R _ (g p) := by
  cases p with
  | none => rfl
  | some i =>
    rw [image, e_mul_self, Algebra.smul_def, ← map_mul, ← map_neg]
    congr 1
    linear_combination g (some i) * hg

theorem image_swap {p q : Option I} (h : p ≠ q) : image g q p = -image g p q := by
  match p, q with
  | none, none => exact absurd rfl h
  | none, some i => rfl
  | some i, none => simp [image]
  | some i, some j => simp [image, e_mul_e g (fun hij => h (congrArg some hij))]

theorem image_mul (hg : g none * g none = 1) (p q r : Option I) :
    image g p q * image g q r = g q • image g p r := by
  have through (i : I) (x y : CliffordAlgebra (form g)) :
      x * e g i * (e g i * y) = -(g none * g (some i)) • (x * y) := by
    rw [mul_assoc, ← mul_assoc (e g i), e_mul_self, ← Algebra.smul_def, mul_smul_comm]
  match q with
  | none =>
    match p, r with
    | none, r => simp [image, Algebra.smul_def]
    | some i, none => simp [image, Algebra.smul_def, Algebra.commutes]
    | some i, some k => simp [image, smul_smul, hg]
  | some j =>
    have left (p) : ∃ x, image g p (some j) = x * e g j ∧ ∀ y, x * y = match p with
        | none => y
        | some i => -(g none • (e g i * y)) := by
      cases p with
      | none => exact ⟨1, by simp [image], by simp⟩
      | some i => exact ⟨-(g none • e g i), by simp [image], by simp⟩
    obtain ⟨x, hx, hxy⟩ := left p
    have right (r) : ∃ y, image g (some j) r = -(e g j * y) ∧ y = match r with
        | none => 1
        | some k => g none • e g k := by
      cases r <;> exact ⟨_, by simp [image], rfl⟩
    obtain ⟨y, hy, hyr⟩ := right r
    rw [hx, hy, mul_neg, through, hxy, hyr]
    match p, r with
    | none, none =>
      simp only [image, Algebra.smul_def, mul_one, ← map_mul, ← map_neg]
      rw [neg_neg, mul_comm]
    | none, some k => simp [image, smul_smul, mul_right_comm, hg]
    | some i, none => simp [image, smul_smul, mul_right_comm, hg]
    | some i, some k =>
      simp only [image, smul_smul, mul_smul_comm, ← neg_smul]
      congr 1
      linear_combination -(g none * g (some j)) * hg

/-- The processes from `P₀` generate the Clifford algebra. -/
def toClifford (hg : g none * g none = 1) : Process g →ₐ[R] CliffordAlgebra (form g) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun pq => image g pq.1 pq.2, fun _ _ h => by
    induction h with
    | point p => simpa using image_self hg p
    | orientation h => simpa using image_swap h
    | succession p q r => simpa using image_mul hg p q r⟩

@[simp]
theorem toClifford_process (hg : g none * g none = 1) (p q : Option I) :
    toClifford hg (process g p q) = image g p q := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (by simp)

/-- The vector `v` as the process `∑ᵢ vᵢ [P₀ Pᵢ]`. -/
def vector : (I → R) →ₗ[R] Process g :=
  Fintype.linearCombination R fun i => process g none (some i)

theorem vector_sq (v : I → R) : vector v * vector v = algebraMap R (Process g) (form g v) := by
  simp only [vector, Fintype.linearCombination_apply, Finset.sum_mul_sum, ← Finset.sum_product',
    smul_mul_smul_comm]
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag, Finset.sum_involution (s := Finset.offDiag _) fun p _ => p.swap]
  · simp [form, QuadraticMap.weightedSumSquares_apply, process_sq, Algebra.smul_def, mul_comm]
  · rintro ⟨i, j⟩ h
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm (v j), ← smul_add,
      process_anticommute g (Finset.mem_offDiag.1 h).2.2, smul_zero]
  · rintro ⟨i, j⟩ h _ hij
    exact (Finset.mem_offDiag.1 h).2.2 (congrArg Prod.snd hij)
  · simp +contextual [eq_comm]
  · simp

/-- The Clifford algebra maps to processes by its vectors. -/
def ofClifford : CliffordAlgebra (form g) →ₐ[R] Process g :=
  CliffordAlgebra.lift _ ⟨vector, vector_sq⟩

@[simp]
theorem ofClifford_e (i : I) : ofClifford (e g i) = process g none (some i) := by
  simp [ofClifford, e, vector, Fintype.linearCombination_apply_single]

theorem ofClifford_image (hg : g none * g none = 1) (p q : Option I) :
    ofClifford (image g p q) = process g p q := by
  match p, q with
  | none, none => simp [image, process_self]
  | none, some i => simp [image]
  | some i, none => simp [image, process_swap g (Option.some_ne_none i).symm]
  | some i, some j =>
    simp [image, process_none_mul, smul_smul, hg]

/-- The algebra of process is the Clifford algebra of its metric. -/
def equivClifford (hg : g none * g none = 1) : Process g ≃ₐ[R] CliffordAlgebra (form g) :=
  AlgEquiv.ofAlgHom (toClifford hg) ofClifford
    (by
      ext i
      change toClifford hg (ofClifford (e g i)) = e g i
      simp [image])
    (by
      refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun ⟨p, q⟩ => ?_))
      change ofClifford (toClifford hg (process g p q)) = process g p q
      rw [toClifford_process, ofClifford_image hg])

/-! ## Two points: the quaternions and the Lorentz group of a line -/

/-- With two points the form is the one of Mathlib's quaternion algebra `ℍ[R, c₁, 0, c₂]`. -/
def formTwo (g : Option (Fin 2) → R) :
    (form g).IsometryEquiv
      (CliffordAlgebraQuaternion.Q (-(g none * g (some 0))) (-(g none * g (some 1)))) where
  __ := LinearEquiv.finTwoArrow R R
  map_app' v := by simp [form, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, add_comm]

/-- The process algebra on two points besides `P₀` is a quaternion algebra. -/
def equivQuaternion {g : Option (Fin 2) → R} (hg : g none * g none = 1) {c₁ c₂ : R}
    (h₁ : -(g none * g (some 0)) = c₁) (h₂ : -(g none * g (some 1)) = c₂) :
    Process g ≃ₐ[R] QuaternionAlgebra R c₁ 0 c₂ := by
  subst h₁ h₂
  exact (equivClifford hg).trans
    ((equivOfIsometry (formTwo g)).trans CliffordAlgebraQuaternion.equiv)

/-- The processes from `P₀` are the generators `i` and `j`, and `[P₁ P₂]` is `-g P₀ i j`. -/
theorem equivQuaternion_process {g : Option (Fin 2) → R} (hg : g none * g none = 1) {c₁ c₂ : R}
    (h₁ : -(g none * g (some 0)) = c₁) (h₂ : -(g none * g (some 1)) = c₂) :
    equivQuaternion hg h₁ h₂ (process g none (some 0)) = ⟨0, 1, 0, 0⟩ ∧
    equivQuaternion hg h₁ h₂ (process g none (some 1)) = ⟨0, 0, 1, 0⟩ ∧
    equivQuaternion hg h₁ h₂ (process g (some 0) (some 1)) = ⟨0, 0, 0, -g none⟩ := by
  have gen (i : Fin 2) : equivQuaternion hg h₁ h₂ (process g none (some i)) =
      ⟨0, (Pi.single i 1 : Fin 2 → R) 0, (Pi.single i 1 : Fin 2 → R) 1, 0⟩ := by
    subst h₁ h₂
    change CliffordAlgebraQuaternion.toQuaternion
      (CliffordAlgebra.map (formTwo g).toIsometry (toClifford hg (process g none (some i)))) = _
    rw [toClifford_process, image, e, CliffordAlgebra.map_apply_ι,
      CliffordAlgebraQuaternion.toQuaternion_ι]
    rfl
  have pair : process g (some 0) (some 1) =
      -(g none • (process g none (some 0) * process g none (some 1))) := by
    rw [process_none_mul, smul_neg, smul_smul, hg, one_smul, neg_neg]
  refine ⟨by simp [gen], by simp [gen], ?_⟩
  rw [pair, map_neg, map_smul, map_mul, gen, gen]
  ext <;> simp

/-! ## Three points: the signs of the Pauli algebra -/

/-- The signs the paper prints for the Pauli algebra force `2 = 0`, when read with its own names for
the processes. The paper prints orientation, `[P₀ Pᵢ]² = 1` and `[ab] • [bc] = [ac]`. The succession
through `P₀`, `[Pᵢ P₀] • [P₀ Pⱼ] = [Pᵢ Pⱼ]`, is derived: it is orientation with the names
`[P₀ Pᵢ] = eᵢ` and `[Pᵢ Pⱼ] = eⱼ eᵢ` of section 2.1, which section 2.3 keeps. With `[Pᵢ Pⱼ] = eᵢ eⱼ`
instead, the printed `[ab] • [bc] = [ac]` holds and this one takes a minus sign. -/
theorem pauli_collapse {A : Type*} [Ring A] (b : Option (Fin 3) → Option (Fin 3) → A)
    (orientation : ∀ p q, p ≠ q → b q p = -b p q)
    (square : ∀ i, b none (some i) * b none (some i) = 1)
    (origin : ∀ i j, i ≠ j → b (some i) none * b none (some j) = b (some i) (some j))
    (succession : b (some 0) (some 1) * b (some 1) (some 2) = b (some 0) (some 2)) :
    (2 : A) = 0 := by
  have back (i : Fin 3) : b (some i) none = -b none (some i) := orientation _ _ (by simp)
  have pair (i j : Fin 3) (h : i ≠ j) :
      b (some i) (some j) = -(b none (some i) * b none (some j)) := by
    rw [← origin i j h, back, neg_mul]
  have anti (i j : Fin 3) (h : i ≠ j) :
      b none (some j) * b none (some i) = -(b none (some i) * b none (some j)) := by
    rw [← pair i j h, orientation (some j) (some i) (by simpa using h.symm), pair j i h.symm,
      neg_neg]
  rw [pair 0 1 (by decide), pair 1 2 (by decide), pair 0 2 (by decide), neg_mul_neg, mul_assoc,
    ← mul_assoc (b none (some 1)), square, one_mul] at succession
  have double : (2 : A) * (b none (some 0) * b none (some 2)) = 0 := by
    rw [two_mul]; nth_rewrite 1 [succession]; exact neg_add_cancel _
  calc (2 : A) = 2 * (b none (some 0) * b none (some 2)) * (b none (some 2) * b none (some 0)) := by
        rw [mul_assoc, mul_assoc (b none (some 0)), ← mul_assoc (b none (some 2)), square, one_mul,
          square, mul_one]
    _ = 0 := by rw [double, zero_mul]

end DisCoLean.Hiley
