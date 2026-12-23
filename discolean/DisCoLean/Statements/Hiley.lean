import DisCoLean.Hiley

/-! # The algebra of process is a Clifford algebra

Section 2 of *Process, distinction, groupoids and Clifford algebras* (2011). The paper checks
multiplication tables for two and three points; here the points are any finite set. -/

open DisCoLean.Hiley Quaternion

namespace DisCoLean.Statements.Hiley

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- For a metric `g` with `(g P₀)² = 1`, whose value at the middle point is the sign that the paper
writes `±` and leaves open, processes compose as the paper says, and their algebra is
the Clifford algebra with a generator `eᵢ = [P₀ Pᵢ]` of square `-g P₀ g Pᵢ` for each point `Pᵢ`. -/
theorem process_clifford (g : Option I → R) (hg : g none * g none = 1) :
    (∀ p, process g p p = algebraMap R _ (g p)) ∧
    (∀ p q, p ≠ q → process g q p = -process g p q) ∧
    (∀ p q r, process g p q * process g q r = g q • process g p r) ∧
    ∃ E : Process g ≃ₐ[R] CliffordAlgebra
        (QuadraticMap.weightedSumSquares R fun i => -(g none * g (some i))),
      ∀ i, E (process g none (some i)) = CliffordAlgebra.ι _ (Pi.single i 1) :=
  ⟨process_self g, fun _ _ => process_swap g, process_mul g, equivClifford hg,
    fun _ => toClifford_process hg _ _⟩

/-- Section 2.1: with every sign `+`, two points give the quaternions, with `[P₀ P₁] = i`,
`[P₀ P₂] = j` and `[P₁ P₂] = j i = -k`. -/
theorem quaternions : ∃ E : Process (fun _ : Option (Fin 2) => (1 : ℝ)) ≃ₐ[ℝ] ℍ[ℝ],
    E (process _ none (some 0)) = ⟨0, 1, 0, 0⟩ ∧ E (process _ none (some 1)) = ⟨0, 0, 1, 0⟩ ∧
    E (process _ (some 0) (some 1)) = ⟨0, 0, 0, -1⟩ :=
  ⟨equivQuaternion (by simp) (by simp) (by simp), equivQuaternion_process ..⟩

/-- Section 2.2: a point `T` with `[T T] = -1` and a point `P` with `[P P] = 1` give the algebra
with `e₀ = [P₀ T]` of square `1` and `e₁ = [P₀ P]` of square `-1`. Here `[T P] = -e₀ e₁`, so
`[P T] = e₀ e₁`, as in the table the paper prints. The name `[P T] = e₁₀` it prints below that table
agrees only if this section reverses the indices of section 2.1, where `e₂₁ = e₂ e₁`; it does so
again when it writes `e₀₁` for `[P₀ P] • [P₀ T]⁻¹ = e₁ e₀`. -/
theorem lorentz : ∃ E : Process (fun p : Option (Fin 2) => if p = some 0 then (-1 : ℝ) else 1)
    ≃ₐ[ℝ] QuaternionAlgebra ℝ 1 0 (-1),
    E (process _ none (some 0)) = ⟨0, 1, 0, 0⟩ ∧ E (process _ none (some 1)) = ⟨0, 0, 1, 0⟩ ∧
    E (process _ (some 0) (some 1)) = ⟨0, 0, 0, -1⟩ :=
  ⟨equivQuaternion (by simp) (by simp) (by simp), by
    simpa using equivQuaternion_process (R := ℝ)
      (g := fun p : Option (Fin 2) => if p = some 0 then (-1 : ℝ) else 1)
      (by simp) (by simp) (by simp)⟩

/-- Section 2.3: the Pauli algebra, whose three generators have square `1`, for either choice of
signs: `[P₀ P₀] = 1` and `[Pᵢ Pᵢ] = -1`, or the opposite. The first gives `[ab] • [bc] = -[ac]` and
the second `[ab] • [bc] = [ac]`, the sign the paper prints. -/
theorem pauli (ε : ℝ) (hε : ε * ε = 1) :
    (∀ a b c : Fin 3, process (fun p => if p = none then ε else -ε) (some a) (some b) *
      process _ (some b) (some c) = -ε • process _ (some a) (some c)) ∧
    Nonempty (Process (fun p : Option (Fin 3) => if p = none then ε else -ε) ≃ₐ[ℝ]
      CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 3 => (1 : ℝ))) :=
  have h := equivClifford (g := fun p : Option (Fin 3) => if p = none then ε else -ε)
    (by simpa using hε)
  have squares : (fun _ : Fin 3 => -(ε * -ε)) = fun _ => 1 := by simp [hε]
  ⟨fun a b c => by
    simpa using process_mul (fun p => if p = none then ε else -ε) (some a) (some b) (some c),
    squares ▸ ⟨h⟩⟩

/-- The signs section 2.3 prints for the Pauli algebra, with its names `[P₀ Pᵢ] = eᵢ` and
`[Pᵢ Pⱼ] = eⱼᵢ`, i.e. `eⱼ eᵢ`, mix the two choices: no algebra over the reals but the zero algebra
satisfies them. -/
theorem pauli_as_printed {A : Type*} [Ring A] [Algebra ℝ A]
    (b : Option (Fin 3) → Option (Fin 3) → A)
    (orientation : ∀ p q, p ≠ q → b q p = -b p q)
    (square : ∀ i, b none (some i) * b none (some i) = 1)
    (names : ∀ i j, i ≠ j → b (some i) (some j) = b none (some j) * b none (some i))
    (succession : b (some 0) (some 1) * b (some 1) (some 2) = b (some 0) (some 2)) :
    Subsingleton A := by
  have two := pauli_collapse b orientation square names succession
  refine subsingleton_of_zero_eq_one ?_
  have : (1 : A) = (1 / 2 : ℝ) • (2 : A) := by
    rw [Algebra.smul_def, ← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
  rw [this, two, smul_zero]

end DisCoLean.Statements.Hiley
