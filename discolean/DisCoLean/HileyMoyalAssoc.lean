import DisCoLean.HileyMoyal
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # The associativity of Moyal's star product

We prove associativity for the polynomial star product in Hiley (2012), section 2.7, (15). The
paper does not state it, but the isomorphism of the Moyal algebra with the operator algebra, its
main claim, needs it. The proof is the usual one: on three copies
`(xᵢ, pᵢ)` of phase space, `a ⋆ b` is `exp(iħ/2 · P₀₁)` applied to `a(x₀, p₀) b(x₁, p₁)` with the
copies then identified, where `P_ij = ∂xᵢ ∂pⱼ - ∂pᵢ ∂xⱼ`. Identifying copies `0` and `1` turns
`P₀₂` into `P₀₂ + P₁₂` by the chain rule, and identifying `1` and `2` turns `P₀₁` into
`P₀₁ + P₀₂`, so both bracketings of `a ⋆ b ⋆ e` are `exp(iħ/2 · (P₀₁ + P₀₂ + P₁₂))` applied to
`a(x₀, p₀) b(x₁, p₁) e(x₂, p₂)`. The `P_ij` commute and lower the degree, so their exponentials
are finite sums and multiply as exponentials do.
-/

open Complex MvPolynomial

namespace DisCoLean.HileyMoyal.Assoc

variable {σ : Type*}

/-- A partial derivative kills a polynomial or lowers its total degree. -/
theorem totalDegree_pderiv_lt (i : σ) (F : MvPolynomial σ ℂ) :
    pderiv i F = 0 ∨ (pderiv i F).totalDegree < F.totalDegree := by
  by_cases h0 : F.totalDegree = 0
  · left; rw [totalDegree_eq_zero_iff_eq_C.1 h0, pderiv_C]
  right
  have hle : (pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    rw [pderiv_monomial]
    by_cases h : s i = 0
    · simp [h]
    · refine (totalDegree_monomial_le _ _).trans ?_
      have h1 := le_totalDegree hs
      have hs' : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Ne.symm hj]
      have e : (s.sum fun _ e => e) = (s - Finsupp.single i 1).degree + 1 := by
        change s.degree = _
        conv_lhs => rw [hs']
        rw [map_add, Finsupp.degree_single]
      change (s - Finsupp.single i 1).degree ≤ _
      omega
  omega

/-- An operator lowers the total degree of every polynomial it does not kill. -/
def Lowers (D : Module.End ℂ (MvPolynomial σ ℂ)) : Prop :=
  ∀ F, D F = 0 ∨ (D F).totalDegree < F.totalDegree

/-- A partial derivative lowers the total degree. -/
theorem lowers_pderiv (i : σ) :
    Lowers (pderiv i : Derivation ℂ (MvPolynomial σ ℂ) _).toLinearMap :=
  totalDegree_pderiv_lt i

/-- A composite of lowering operators lowers. -/
theorem Lowers.comp {A B : Module.End ℂ (MvPolynomial σ ℂ)} (hA : Lowers A) (hB : Lowers B) :
    Lowers (A * B) := by
  intro F
  rcases hB F with h | h
  · left; simp [h]
  · rcases hA (B F) with h' | h'
    · left; simpa using h'
    · right; simpa using h'.trans h

/-- A combination of lowering operators that does not raise degrees lowers. -/
theorem Lowers.lin {A B : Module.End ℂ (MvPolynomial σ ℂ)} (hA : Lowers A) (hB : Lowers B)
    (G : MvPolynomial σ ℂ → MvPolynomial σ ℂ → MvPolynomial σ ℂ) (hG0 : G 0 0 = 0)
    (hG : ∀ u v, (G u v).totalDegree ≤ max u.totalDegree v.totalDegree) (F) :
    G (A F) (B F) = 0 ∨ (G (A F) (B F)).totalDegree < F.totalDegree := by
  by_cases h : G (A F) (B F) = 0
  · exact Or.inl h
  right
  have hpos : 0 < F.totalDegree := by
    by_contra h0
    have hA0 : A F = 0 := (hA F).resolve_right (by omega)
    have hB0 : B F = 0 := (hB F).resolve_right (by omega)
    exact h (by rw [hA0, hB0, hG0])
  refine lt_of_le_of_lt (hG _ _) (max_lt ?_ ?_)
  · rcases hA F with h' | h'
    · rw [h', totalDegree_zero]; exact hpos
    · exact h'
  · rcases hB F with h' | h'
    · rw [h', totalDegree_zero]; exact hpos
    · exact h'

/-- A difference of lowering operators lowers. -/
theorem Lowers.sub {A B : Module.End ℂ (MvPolynomial σ ℂ)} (hA : Lowers A) (hB : Lowers B) :
    Lowers (A - B) := fun F =>
  hA.lin hB (· - ·) (sub_zero 0) (MvPolynomial.totalDegree_sub) F

/-- A sum of lowering operators lowers. -/
theorem Lowers.add {A B : Module.End ℂ (MvPolynomial σ ℂ)} (hA : Lowers A) (hB : Lowers B) :
    Lowers (A + B) := fun F =>
  hA.lin hB (· + ·) (add_zero 0) (MvPolynomial.totalDegree_add) F

/-- `Dᵏ` kills `F` or lowers its degree by at least `k`. -/
theorem Lowers.pow {D : Module.End ℂ (MvPolynomial σ ℂ)} (hD : Lowers D) (k : ℕ) (F) :
    (D ^ k) F = 0 ∨ (D ^ k) F ≠ 0 ∧ ((D ^ k) F).totalDegree + k ≤ F.totalDegree := by
  induction k with
  | zero => by_cases h : F = 0 <;> simp [h]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases ih with h | ⟨h0, h⟩
    · left; rw [h, map_zero]
    · rcases hD ((D ^ k) F) with h' | h'
      · left; exact h'
      · by_cases hz : D ((D ^ k) F) = 0
        · left; exact hz
        · right; exact ⟨hz, by omega⟩

/-- `Dᵏ` kills every polynomial of degree below `k`. -/
theorem Lowers.pow_eq_zero {D : Module.End ℂ (MvPolynomial σ ℂ)} (hD : Lowers D) {k : ℕ} {F}
    (hk : F.totalDegree < k) : (D ^ k) F = 0 :=
  (hD.pow k F).resolve_right fun ⟨_, h⟩ => by omega


/-- The exponential `∑_{k < N} cᵏ/k! Dᵏ F`, truncated at `N`. -/
noncomputable def E (c : ℂ) (N : ℕ) (D : Module.End ℂ (MvPolynomial σ ℂ)) (F : MvPolynomial σ ℂ) :
    MvPolynomial σ ℂ :=
  ∑ k ∈ Finset.range N, (c ^ k / k.factorial) • (D ^ k) F

/-- `Aⁱ Bʲ` kills every polynomial of degree below `i + j`. -/
theorem pow_mul_pow_eq_zero {A B : Module.End ℂ (MvPolynomial σ ℂ)} (hA : Lowers A) (hB : Lowers B)
    {i j : ℕ} {F : MvPolynomial σ ℂ} (h : F.totalDegree < i + j) : (A ^ i) ((B ^ j) F) = 0 := by
  rcases hB.pow j F with h0 | ⟨_, h1⟩
  · rw [h0, map_zero]
  · exact hA.pow_eq_zero (by omega)

/-- `exp(c(A + B)) = exp(cA) exp(cB)` for commuting lowering operators, truncated above the
degree of `F`. -/
theorem E_add {c : ℂ} {A B : Module.End ℂ (MvPolynomial σ ℂ)} (hAB : Commute A B) (hA : Lowers A)
    (hB : Lowers B) {N F} (hN : F.totalDegree < N) : E c N (A + B) F = E c N A (E c N B F) := by
  set f : ℕ → ℕ → MvPolynomial σ ℂ := fun i j =>
    (c ^ i / i.factorial * (c ^ j / j.factorial)) • (A ^ i) ((B ^ j) F)
  have lhs : E c N (A + B) F = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), f m (k - m) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hAB.add_pow, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    simp only [f, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hm)
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hm' : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hkm : ((k - m).factorial : ℂ) ≠ 0 := by exact_mod_cast (k - m).factorial_ne_zero
    have hc : c ^ k = c ^ m * c ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ hm)]
    have h' : ((k.choose m : ℕ) : ℂ) * m.factorial * (k - m).factorial = k.factorial := by
      exact_mod_cast h
    have hch : ((k.choose m : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ hm)).ne'
    rw [hc, ← h']
    field_simp
  have rhs : E c N A (E c N B F) = ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N, f m j := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [E, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, map_smul, smul_smul]
  rw [lhs, rhs, Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  simp only [f]
  rw [pow_mul_pow_eq_zero hA hB (by omega), smul_zero]


/-! ## Three copies of the phase-space coordinates -/

/-- The variables of three symbols: `(i, 0)` is the `x` of copy `i` and `(i, 1)` its `p`. -/
abbrev V := Fin 3 × Fin 2

/-- `∂` along one variable, as an operator. -/
noncomputable abbrev d (k : V) : Module.End ℂ (MvPolynomial V ℂ) := (pderiv k).toLinearMap

/-- The bidifferential operator `P_ij = ∂xᵢ ∂pⱼ - ∂pᵢ ∂xⱼ`. -/
noncomputable def P (i j : Fin 3) : Module.End ℂ (MvPolynomial V ℂ) :=
  d (i, 0) * d (j, 1) - d (i, 1) * d (j, 0)

/-- A symbol as a polynomial in the variables of copy `i`. -/
noncomputable abbrev ι (i : Fin 3) : Symbol →ₐ[ℂ] MvPolynomial V ℂ := rename fun v => (i, v)

/-- Partial derivatives commute. -/
theorem commute_d (k l : V) : Commute (d k) (d l) := LinearMap.ext fun F => pderiv_comm k l F

/-- The `P_ij` commute. -/
theorem commute_P (i j k l : Fin 3) : Commute (P i j) (P k l) := by
  have h (a b c e : V) : Commute (d a * d b) (d c * d e) :=
    ((commute_d a c).mul_right (commute_d a e)).mul_left
      ((commute_d b c).mul_right (commute_d b e))
  exact ((h _ _ _ _).sub_right (h _ _ _ _)).sub_left ((h _ _ _ _).sub_right (h _ _ _ _))

/-- `P_ij` lowers the total degree. -/
theorem lowers_P (i j : Fin 3) : Lowers (P i j) :=
  ((lowers_pderiv _).comp (lowers_pderiv _)).sub ((lowers_pderiv _).comp (lowers_pderiv _))

/-- Copy `i` of the variables is injective. -/
theorem ι_injective (i : Fin 3) : Function.Injective fun v : Fin 2 => ((i, v) : V) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- A derivative along copy `i` of a symbol in copy `i`. -/
theorem d_ι_self (i : Fin 3) (v : Fin 2) (u : Symbol) : d (i, v) (ι i u) = ι i (pderiv v u) :=
  pderiv_rename (ι_injective i) v u

/-- A derivative along copy `j` kills a symbol in another copy. -/
theorem d_ι_ne {i j : Fin 3} (h : i ≠ j) (v : Fin 2) (u : Symbol) : d (j, v) (ι i u) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (vars_rename _ u hm)
  exact h (Prod.mk.inj hw).1

/-- A derivative along copy `i` ignores a factor in another copy. -/
theorem d_mul_ι (i : Fin 3) (v : Fin 2) (F : MvPolynomial V ℂ) {j : Fin 3} (h : j ≠ i)
    (u : Symbol) : d (i, v) (F * ι j u) = d (i, v) F * ι j u := by
  show pderiv (i, v) (F * ι j u) = pderiv (i, v) F * ι j u
  rw [pderiv_mul, show pderiv (i, v) (ι j u) = d (i, v) (ι j u) from rfl, d_ι_ne h, mul_zero,
    add_zero]

/-- `(∂ᵢ ∂ⱼ)ᵐ` on a product of symbols in copies `i ≠ j`. -/
theorem pair_pow {i j : Fin 3} (h : i ≠ j) (v w : Fin 2) (m : ℕ) (u z : Symbol) :
    ((d (i, v) * d (j, w)) ^ m) (ι i u * ι j z) =
      ι i ((pderiv v)^[m] u) * ι j ((pderiv w)^[m] z) := by
  induction m generalizing u z with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    have e1 : d (j, w) (ι i u * ι j z) = ι i u * ι j (pderiv w z) := by
      show pderiv (j, w) (ι i u * ι j z) = _
      rw [pderiv_mul, show pderiv (j, w) (ι i u) = d (j, w) (ι i u) from rfl, d_ι_ne h,
        show pderiv (j, w) (ι j z) = d (j, w) (ι j z) from rfl, d_ι_self]; ring
    have e2 : d (i, v) (ι i u * ι j (pderiv w z)) = ι i (pderiv v u) * ι j (pderiv w z) := by
      show pderiv (i, v) (ι i u * ι j (pderiv w z)) = _
      rw [pderiv_mul, show pderiv (i, v) (ι j (pderiv w z)) = d (i, v) (ι j (pderiv w z)) from rfl,
        d_ι_ne (Ne.symm h), show pderiv (i, v) (ι i u) = d (i, v) (ι i u) from rfl, d_ι_self]
      ring
    rw [e1, e2, ih, Function.iterate_succ_apply, Function.iterate_succ_apply]

/-- Merging copies by `h`, keeping the variable within each copy. -/
noncomputable abbrev merge (h : Fin 3 → Fin 3) : MvPolynomial V ℂ →ₐ[ℂ] MvPolynomial V ℂ :=
  rename fun k : V => (h k.1, k.2)

/-- The chain rule for merging copies: a derivative along copy `i` of the merge sums the
derivatives along every copy merged into `i`. -/
theorem d_merge (h : Fin 3 → Fin 3) (i : Fin 3) (v : Fin 2) (F : MvPolynomial V ℂ) :
    d (i, v) (merge h F) =
      ∑ j ∈ Finset.univ.filter (fun j => h j = i), merge h (d (j, v) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [d]
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib]
  | mul_X p k hp =>
    obtain ⟨j0, w⟩ := k
    have hp' : pderiv (i, v) (merge h p) =
        ∑ j ∈ Finset.univ.filter (fun j => h j = i), merge h (pderiv (j, v) p) := hp
    show pderiv (i, v) (merge h (p * X (j0, w))) =
      ∑ j ∈ Finset.univ.filter (fun j => h j = i), merge h (pderiv (j, v) (p * X (j0, w)))
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, map_add, Finset.sum_add_distrib, hp',
      Finset.sum_mul, Pi.single_apply, Prod.mk.injEq]
    congr 1
    by_cases hw : w = v
    · subst hw
      by_cases hj : h j0 = i
      · simp [hj]
      · simp only [hj, and_true, ite_false, mul_zero]
        refine (Finset.sum_eq_zero fun j hj' => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        have : j0 ≠ j := fun e => hj (e ▸ hj')
        simp [this]
    · simp [hw]

/-- `(-B)ᵐ = (-1)ᵐ Bᵐ`. -/
theorem neg_pow_apply (B : Module.End ℂ (MvPolynomial V ℂ)) (m : ℕ) (G : MvPolynomial V ℂ) :
    ((-B) ^ m) G = ((-1 : ℂ) ^ m) • (B ^ m) G := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.neg_apply, pow_succ' B,
      Module.End.mul_apply, pow_succ' (-1 : ℂ), mul_smul, neg_one_smul, smul_neg]

/-- Iterated derivatives along `x` and `p` commute. -/
theorem iterate_comm (j l : ℕ) (b : Symbol) :
    (pderiv 1)^[l] ((pderiv 0)^[j] b) = (pderiv 0)^[j] ((pderiv 1)^[l] b) :=
  (Function.Commute.iterate_iterate (fun F => pderiv_comm 1 0 F) l j) b

/-- `P_ij^k` on `ι i a * ι j b` is the `k`-th term of the series, before identifying copies. -/
theorem P_pow {i j : Fin 3} (h : i ≠ j) (k : ℕ) (a b : Symbol) :
    ((P i j) ^ k) (ι i a * ι j b) = ∑ l ∈ Finset.range (k + 1), ((-1) ^ l * k.choose l : ℂ) •
      (ι i ((pderiv 0)^[k - l] ((pderiv 1)^[l] a)) *
        ι j ((pderiv 0)^[l] ((pderiv 1)^[k - l] b))) := by
  have hc : Commute (-(d (i, 1) * d (j, 0))) (d (i, 0) * d (j, 1)) :=
    (((commute_d _ _).mul_right (commute_d _ _)).mul_left
      ((commute_d _ _).mul_right (commute_d _ _))).neg_left
  rw [P, sub_eq_neg_add, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Module.End.mul_apply, Module.End.natCast_apply, (hc.pow_pow l (k - l)).eq,
    Module.End.mul_apply, neg_pow_apply, map_nsmul, map_smul, map_nsmul, pair_pow h,
    pair_pow h, iterate_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- Identifying copies `i` and `j` sends `P_ijᵏ (a(i) b(j))` to `term k a b`. -/
theorem P_pow_map {A : Type*} [CommRing A] [Algebra ℂ A] {i j : Fin 3} (h : i ≠ j) (k : ℕ)
    (a b : Symbol) (φ : MvPolynomial V ℂ →ₐ[ℂ] A) (ψ : Symbol →ₐ[ℂ] A)
    (hi : φ.comp (ι i) = ψ) (hj : φ.comp (ι j) = ψ) :
    φ (((P i j) ^ k) (ι i a * ι j b)) = ψ (term k a b) := by
  have hi' (u : Symbol) : φ (ι i u) = ψ u := by rw [← hi]; rfl
  have hj' (u : Symbol) : φ (ι j u) = ψ u := by rw [← hj]; rfl
  rw [P_pow h, term]
  simp only [map_sum, map_smul, map_mul, hi', hj']

/-- Identifying the three copies. -/
noncomputable abbrev μ : MvPolynomial V ℂ →ₐ[ℂ] Symbol := rename Prod.snd

/-- Identifying copies undoes putting a symbol in one. -/
theorem μ_ι (i : Fin 3) : μ.comp (ι i) = AlgHom.id ℂ Symbol :=
  MvPolynomial.algHom_ext fun v => by simp

/-- Merging copies by `f` moves a symbol from copy `i` to copy `f i`. -/
theorem merge_ι (f : Fin 3 → Fin 3) (i : Fin 3) : (merge f).comp (ι i) = ι (f i) :=
  MvPolynomial.algHom_ext fun v => by simp

/-- Identifying copies after merging some is identifying them. -/
theorem μ_merge (f : Fin 3 → Fin 3) (F : MvPolynomial V ℂ) : μ (merge f F) = μ F := by
  rw [rename_rename]; rfl

/-- The star product as the exponential of `iħ/2 · P_ij`, followed by any identification of
copies `i` and `j`. -/
theorem star_map {A : Type*} [CommRing A] [Algebra ℂ A] (ħ : ℂ) {i j : Fin 3} (h : i ≠ j)
    (a b : Symbol) {N : ℕ} (hN : a.totalDegree < N) (φ : MvPolynomial V ℂ →ₐ[ℂ] A)
    (ψ : Symbol →ₐ[ℂ] A) (hi : φ.comp (ι i) = ψ) (hj : φ.comp (ι j) = ψ) :
    φ (E (ħ * I / 2) N (P i j) (ι i a * ι j b)) = ψ (star ħ a b) := by
  rw [star_eq ħ a b hN, E, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, P_pow_map h k a b φ ψ hi hj]

/-- An operator that ignores a factor commutes with multiplying by it. -/
theorem E_mul {D : Module.End ℂ (MvPolynomial V ℂ)} (G : MvPolynomial V ℂ)
    (hD : ∀ F, D (F * G) = D F * G) (c : ℂ) (N : ℕ) (F : MvPolynomial V ℂ) :
    E c N D (F * G) = E c N D F * G := by
  have hk (k : ℕ) (F) : (D ^ k) (F * G) = (D ^ k) F * G := by
    induction k generalizing F with
    | zero => rfl
    | succ k ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hD, ih]
  simp only [E, Finset.sum_mul, hk, smul_mul_assoc]

/-- `P_ij` ignores a factor in a third copy. -/
theorem P_mul_ι {i j l : Fin 3} (hi : l ≠ i) (hj : l ≠ j) (u : Symbol) (F : MvPolynomial V ℂ) :
    P i j (F * ι l u) = P i j F * ι l u := by
  simp only [P, LinearMap.sub_apply, Module.End.mul_apply, d_mul_ι _ _ _ hi, d_mul_ι _ _ _ hj,
    sub_mul]

/-- An operator that intertwines `Q` with `X` intertwines their exponentials. -/
theorem E_semiconj {M X Q : Module.End ℂ (MvPolynomial V ℂ)} (h : X * M = M * Q) (c : ℂ) (N : ℕ)
    (F : MvPolynomial V ℂ) : E c N X (M F) = M (E c N Q F) := by
  have hk (k : ℕ) : X ^ k * M = M * Q ^ k := ((SemiconjBy.pow_right h.symm k).eq).symm
  simp only [E, map_sum, map_smul, ← Module.End.mul_apply, hk]

/-- Copy `1` merged into copy `0`. -/
def h01 (i : Fin 3) : Fin 3 := if i = 1 then 0 else i

/-- Copy `2` merged into copy `1`. -/
def h12 (i : Fin 3) : Fin 3 := if i = 2 then 1 else i

/-- Merging copy `1` into copy `0` turns `P₀₂` into `P₀₂ + P₁₂`. -/
theorem P02_merge :
    P 0 2 * (merge h01).toLinearMap = (merge h01).toLinearMap * (P 0 2 + P 1 2) := by
  have e0 (v : Fin 2) (F) : d (0, v) (merge h01 F) = merge h01 (d (0, v) F + d (1, v) F) := by
    rw [d_merge, show Finset.univ.filter (fun j => h01 j = 0) = {0, 1} by decide,
      Finset.sum_pair (by decide), map_add]
  have e2 (v : Fin 2) (F) : d (2, v) (merge h01 F) = merge h01 (d (2, v) F) := by
    rw [d_merge, show Finset.univ.filter (fun j => h01 j = 2) = {2} by decide,
      Finset.sum_singleton]
  refine LinearMap.ext fun F => ?_
  simp only [P, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    AlgHom.toLinearMap_apply, e0, e2, map_add, map_sub]
  abel

/-- Merging copy `2` into copy `1` turns `P₀₁` into `P₀₁ + P₀₂`. -/
theorem P01_merge :
    P 0 1 * (merge h12).toLinearMap = (merge h12).toLinearMap * (P 0 1 + P 0 2) := by
  have e0 (v : Fin 2) (F) : d (0, v) (merge h12 F) = merge h12 (d (0, v) F) := by
    rw [d_merge, show Finset.univ.filter (fun j => h12 j = 0) = {0} by decide,
      Finset.sum_singleton]
  have e1 (v : Fin 2) (F) : d (1, v) (merge h12 F) = merge h12 (d (1, v) F + d (2, v) F) := by
    rw [d_merge, show Finset.univ.filter (fun j => h12 j = 1) = {1, 2} by decide,
      Finset.sum_pair (by decide), map_add]
  refine LinearMap.ext fun F => ?_
  simp only [P, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    AlgHom.toLinearMap_apply, e0, e1, map_add, map_sub]
  abel

end DisCoLean.HileyMoyal.Assoc

namespace DisCoLean.HileyMoyal

open Assoc

/-- The star product (15) of the 2012 paper is associative. -/
theorem star_assoc (ħ : ℂ) (a b e : Symbol) :
    star ħ (star ħ a b) e = star ħ a (star ħ b e) := by
  set c := ħ * I / 2
  set N := (star ħ a b).totalDegree + a.totalDegree + b.totalDegree + e.totalDegree + 1
  set G := ι 0 a * ι 1 b * ι 2 e
  have hG : G.totalDegree < N := by
    have h (i : Fin 3) (u : Symbol) : (ι i u).totalDegree ≤ u.totalDegree :=
      totalDegree_rename_le _ _
    have : G.totalDegree ≤ a.totalDegree + b.totalDegree + e.totalDegree :=
      (totalDegree_mul (ι 0 a * ι 1 b) (ι 2 e)).trans
      (add_le_add ((totalDegree_mul _ _).trans (add_le_add (h 0 a) (h 1 b))) (h 2 e))
    omega
  have lA : Lowers (P 0 2 + P 1 2) := (lowers_P _ _).add (lowers_P _ _)
  have lB : Lowers (P 0 1 + P 0 2) := (lowers_P _ _).add (lowers_P _ _)
  have lhs : star ħ (star ħ a b) e = μ (E c N (P 0 2 + P 1 2 + P 0 1) G) := by
    have hs := star_map ħ (by decide : (0 : Fin 3) ≠ 2) (star ħ a b) e (N := N) (by omega) μ _
      (μ_ι 0) (μ_ι 2)
    rw [AlgHom.id_apply] at hs
    rw [← hs]
    have h0 : ι 0 (star ħ a b) = merge h01 (E c N (P 0 1) (ι 0 a * ι 1 b)) :=
      (star_map ħ (by decide) a b (N := N) (by omega) _ _ (merge_ι h01 0) (merge_ι h01 1)).symm
    have h2 : ι 2 e = merge h01 (ι 2 e) := by
      rw [← AlgHom.comp_apply, merge_ι]; rfl
    rw [h0, h2, ← map_mul, ← E_mul _ (P_mul_ι (by decide) (by decide) e) c N]
    rw [show (merge h01) (E c N (P 0 1) G) = (merge h01).toLinearMap (E c N (P 0 1) G) from rfl,
      E_semiconj P02_merge, AlgHom.toLinearMap_apply, μ_merge,
      ← E_add ((commute_P _ _ _ _).add_left (commute_P _ _ _ _)) lA (lowers_P _ _) hG]
  have rhs : star ħ a (star ħ b e) = μ (E c N (P 0 1 + P 0 2 + P 1 2) G) := by
    have hs := star_map ħ (by decide : (0 : Fin 3) ≠ 1) a (star ħ b e) (N := N) (by omega) μ _
      (μ_ι 0) (μ_ι 1)
    rw [AlgHom.id_apply] at hs
    rw [← hs]
    have h1 : ι 1 (star ħ b e) = merge h12 (E c N (P 1 2) (ι 1 b * ι 2 e)) :=
      (star_map ħ (by decide) b e (N := N) (by omega) _ _ (merge_ι h12 1) (merge_ι h12 2)).symm
    have h0 : ι 0 a = merge h12 (ι 0 a) := by
      rw [← AlgHom.comp_apply, merge_ι]; rfl
    rw [h1, h0, ← map_mul, mul_comm (ι 0 a),
      ← E_mul _ (P_mul_ι (i := 1) (j := 2) (by decide) (by decide) a) c N,
      mul_comm _ (ι 0 a), ← mul_assoc]
    rw [show (merge h12) (E c N (P 1 2) G) = (merge h12).toLinearMap (E c N (P 1 2) G) from rfl,
      E_semiconj P01_merge, AlgHom.toLinearMap_apply, μ_merge,
      ← E_add ((commute_P _ _ _ _).add_left (commute_P _ _ _ _)) lB (lowers_P _ _) hG]
  rw [lhs, rhs, show P 0 2 + P 1 2 + P 0 1 = P 0 1 + P 0 2 + P 1 2 by abel]

end DisCoLean.HileyMoyal
