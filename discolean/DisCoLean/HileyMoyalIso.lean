import DisCoLean.HileyMoyalAssoc
import DisCoLean.HileyHeisenberg

/-! # The Moyal algebra is the Heisenberg algebra

Hiley (2012) concludes that "the algebraic structure of the Moyal approach is isomorphic to the
algebraic approach introduced in a much earlier paper by von Neumann". On polynomial symbols this is
proved here for every complex `ħ`: the symbols with the star product (15) form an algebra, by the
associativity of `DisCoLean.HileyMoyalAssoc`, and since `x ⋆ p - p ⋆ x = iħ` the Heisenberg
algebra `[x̂, p̂] = iħ` of `DisCoLean.HileyHeisenberg` maps to it, `x̂ ↦ x` and `p̂ ↦ p`. That map
`Ψ` sends the normally ordered `p̂ᵃ x̂ᵇ` to `pᵃ xᵇ` plus terms of lower degree, because `x ⋆ b` and
`p ⋆ b` are `x b` and `p b` plus a derivative of `b`. So `Ψ` is onto, by induction on the degree,
and one to one, since a nonzero combination of normal monomials keeps its top-degree
coefficients.
-/

open Complex MvPolynomial

namespace DisCoLean.HileyMoyal

/-! ## The star product is bilinear and unital -/

/-- The star product as the exponential of `iħ/2 · P₀₁` on two copies of phase space. -/
theorem star_eq_μ (ħ : ℂ) (a b : Symbol) {N : ℕ} (hN : a.totalDegree < N) :
    star ħ a b = Assoc.μ (Assoc.E (ħ * I / 2) N (Assoc.P 0 1) (Assoc.ι 0 a * Assoc.ι 1 b)) := by
  have h := Assoc.star_map ħ (by decide) a b hN Assoc.μ _ (Assoc.μ_ι 0) (Assoc.μ_ι 1)
  rw [AlgHom.id_apply] at h
  exact h.symm

/-- The truncated exponential is additive. -/
theorem E_add_right {σ : Type*} (c : ℂ) (N : ℕ) (D : Module.End ℂ (MvPolynomial σ ℂ))
    (F G : MvPolynomial σ ℂ) : Assoc.E c N D (F + G) = Assoc.E c N D F + Assoc.E c N D G := by
  simp only [Assoc.E, map_add, smul_add, Finset.sum_add_distrib]

/-- The truncated exponential is linear. -/
theorem E_smul_right {σ : Type*} (c : ℂ) (N : ℕ) (D : Module.End ℂ (MvPolynomial σ ℂ))
    (r : ℂ) (F : MvPolynomial σ ℂ) : Assoc.E c N D (r • F) = r • Assoc.E c N D F := by
  simp only [Assoc.E, map_smul, Finset.smul_sum, smul_comm r]

/-- The star product is additive on the left. -/
theorem star_add_left (ħ : ℂ) (a a' b : Symbol) :
    star ħ (a + a') b = star ħ a b + star ħ a' b := by
  have h := star_eq_μ ħ (N := a.totalDegree + a'.totalDegree + (a + a').totalDegree + 1)
  rw [h (a + a') b (by omega), h a b (by omega), h a' b (by omega), map_add, add_mul,
    E_add_right, map_add]

/-- The star product is additive on the right. -/
theorem star_add_right (ħ : ℂ) (a b b' : Symbol) :
    star ħ a (b + b') = star ħ a b + star ħ a b' := by
  have h := star_eq_μ ħ (N := a.totalDegree + 1)
  rw [h a (b + b') (by omega), h a b (by omega), h a b' (by omega), map_add, mul_add,
    E_add_right, map_add]

/-- The star product is linear on the left. -/
theorem star_smul_left (ħ r : ℂ) (a b : Symbol) : star ħ (r • a) b = r • star ħ a b := by
  have h := star_eq_μ ħ (N := a.totalDegree + (r • a).totalDegree + 1)
  rw [h (r • a) b (by omega), h a b (by omega), map_smul, smul_mul_assoc, E_smul_right, map_smul]

/-- The star product is linear on the right. -/
theorem star_smul_right (ħ r : ℂ) (a b : Symbol) : star ħ a (r • b) = r • star ħ a b := by
  have h := star_eq_μ ħ (N := a.totalDegree + 1)
  rw [h a (r • b) (by omega), h a b (by omega), map_smul, mul_smul_comm, E_smul_right, map_smul]

/-- `1` is a left unit of the star product. -/
theorem one_star (ħ : ℂ) (b : Symbol) : star ħ 1 b = b := by
  simp [star, totalDegree_one]

/-- `1` is a right unit of the star product. -/
theorem star_one (ħ : ℂ) (a : Symbol) : star ħ a 1 = a := by
  rw [star_eq ħ a 1 (Nat.lt_succ_self _), Finset.sum_range_succ']
  have h (k : ℕ) : term (k + 1) a 1 = 0 := by
    rw [term_swap, term_eq_zero a (by rw [totalDegree_one]; omega), smul_zero]
  simp [h, term_zero]

/-! ## The Moyal algebra -/

/-- The symbols with the star product as multiplication. -/
def Moyal (_ħ : ℂ) : Type := Symbol

namespace Moyal

variable (ħ : ℂ)

noncomputable instance : AddCommGroup (Moyal ħ) := inferInstanceAs (AddCommGroup Symbol)

noncomputable instance : Module ℂ (Moyal ħ) := inferInstanceAs (Module ℂ Symbol)

/-- A symbol as an element of the Moyal algebra. -/
noncomputable def of : Symbol ≃ₗ[ℂ] Moyal ħ := LinearEquiv.refl ℂ Symbol

noncomputable instance : Ring (Moyal ħ) :=
  { (inferInstance : AddCommGroup (Moyal ħ)) with
    mul := star ħ
    one := (1 : Symbol)
    left_distrib := star_add_right ħ
    right_distrib := star_add_left ħ
    zero_mul := fun b => by
      have h := star_smul_left ħ 0 (0 : Symbol) b
      rw [zero_smul, zero_smul] at h
      exact h
    mul_zero := fun a => by
      have h := star_smul_right ħ 0 a (0 : Symbol)
      rw [zero_smul, zero_smul] at h
      exact h
    mul_assoc := star_assoc ħ
    one_mul := one_star ħ
    mul_one := star_one ħ }

noncomputable instance : Algebra ℂ (Moyal ħ) :=
  Algebra.ofModule (fun r a b => star_smul_left ħ r a b) (fun r a b => star_smul_right ħ r a b)

/-- The product of the Moyal algebra is the star product. -/
theorem of_mul (a b : Symbol) : of ħ a * of ħ b = of ħ (star ħ a b) := rfl

/-- A scalar of the Moyal algebra is a constant symbol. -/
theorem algebraMap_eq (r : ℂ) : algebraMap ℂ (Moyal ħ) r = of ħ (C r) := by
  rw [Algebra.algebraMap_eq_smul_one]
  show r • (1 : Symbol) = C r
  rw [smul_eq_C_mul, mul_one]

end Moyal

open DisCoLean.HileyHeisenberg (Heisenberg Rel x p normal span_normal)

/-- The Heisenberg algebra `[x̂, p̂] = iħ` to the Moyal algebra, `x̂ ↦ x` and `p̂ ↦ p`. -/
noncomputable def Ψ (ħ : ℂ) : Heisenberg (I * ħ) →ₐ[ℂ] Moyal ħ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun i => Moyal.of ħ (X i), fun _ _ h => by
    cases h
    have e (a b : FreeAlgebra ℂ (Fin 2)) :=
      map_mul (FreeAlgebra.lift ℂ fun i => Moyal.of ħ (X i)) a b
    rw [map_add, AlgHom.commutes, e, e, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      Moyal.of_mul, Moyal.of_mul, Moyal.algebraMap_eq, ← map_add]
    exact congrArg (Moyal.of ħ) (by rw [← x_star_p ħ]; ring)⟩

/-- `Ψ x̂ = x`. -/
theorem Ψ_x (ħ : ℂ) : Ψ ħ (x _) = Moyal.of ħ (X 0) := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ 0)

/-- `Ψ p̂ = p`. -/
theorem Ψ_p (ħ : ℂ) : Ψ ħ (p _) = Moyal.of ħ (X 1) := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ 1)

/-! ## Ψ sends a normal monomial to its symbol, up to lower degrees -/

/-- `x ⋆ b = x b + (iħ/2) ∂ₚ b`. -/
theorem X0_star (ħ : ℂ) (b : Symbol) : star ħ (X 0) b = X 0 * b + (ħ * I / 2) • pderiv 1 b := by
  rw [star_eq ħ (X 0) b (M := 2) (by rw [totalDegree_X]; omega), Finset.sum_range_succ,
    Finset.sum_range_one, term_zero, term_one, poisson]
  simp [pderiv_X]

/-- `p ⋆ b = p b - (iħ/2) ∂ₓ b`. -/
theorem X1_star (ħ : ℂ) (b : Symbol) : star ħ (X 1) b = X 1 * b - (ħ * I / 2) • pderiv 0 b := by
  rw [star_eq ħ (X 1) b (M := 2) (by rw [totalDegree_X]; omega), Finset.sum_range_succ,
    Finset.sum_range_one, term_zero, term_one, poisson]
  simp [pderiv_X, sub_eq_add_neg]

/-- `r` has no monomial of degree `n` or more. -/
def Low (n : ℕ) (r : Symbol) : Prop := ∀ s : Fin 2 →₀ ℕ, n ≤ s.degree → r.coeff s = 0

/-- A polynomial of total degree below `n` has no monomial of degree `n` or more. -/
theorem low_of_lt {n : ℕ} {r : Symbol} (h : r.totalDegree < n) : Low n r :=
  fun s hs => coeff_eq_zero_of_totalDegree_lt (by change r.totalDegree < s.degree; omega)

/-- A polynomial with no monomial of degree `n` or more has total degree at most `n`. -/
theorem Low.totalDegree_le {n : ℕ} {r : Symbol} (h : Low n r) : r.totalDegree ≤ n :=
  Finset.sup_le fun s hs => by
    by_contra hn
    exact (mem_support_iff.1 hs) (h s (by change n ≤ s.sum fun _ e => e; omega))

/-- For `n > 0`, one with no monomial of degree `n` or more has total degree below `n`. -/
theorem Low.lt {n : ℕ} {r : Symbol} (h : Low n r) (hn : 0 < n) : r.totalDegree < n :=
  (Finset.sup_lt_iff hn).2 fun s hs => by
    by_contra hs'
    exact (mem_support_iff.1 hs) (h s (by change n ≤ s.sum fun _ e => e; omega))

/-- A polynomial with no monomial at all is `0`. -/
theorem Low.eq_zero {r : Symbol} (h : Low 0 r) : r = 0 :=
  MvPolynomial.ext _ _ fun s => by simpa using h s (Nat.zero_le _)

/-- Sums keep the bound. -/
theorem Low.add {n : ℕ} {r r' : Symbol} (h : Low n r) (h' : Low n r') : Low n (r + r') :=
  fun s hs => by simp [h s hs, h' s hs]

/-- Scalar multiples keep the bound. -/
theorem Low.smul {n : ℕ} {r : Symbol} (h : Low n r) (c : ℂ) : Low n (c • r) :=
  fun s hs => by simp [h s hs]

/-- Multiplying by a variable raises the bound by one. -/
theorem Low.X_mul {n : ℕ} {r : Symbol} (h : Low n r) (i : Fin 2) : Low (n + 1) (X i * r) :=
  fun s hs => by
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with hi
    · refine h _ ?_
      have e : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [Finsupp.mem_support_iff] at hi; simp; omega
        · simp [Ne.symm hj]
      have := congrArg Finsupp.degree e
      rw [map_add, Finsupp.degree_single] at this
      omega
    · rfl

/-- The step of `low_normal`: a star by `xᵢ` is a product by `xᵢ` up to lower degrees. -/
theorem low_star (ħ : ℂ) (i : Fin 2) {n : ℕ} {q m : Symbol} (hm : m.totalDegree ≤ n)
    (h : Low n (q - m)) : Low (n + 1) (star ħ (X i) q - X i * m) := by
  have hq : q.totalDegree ≤ n := by
    have := totalDegree_add m (q - m)
    rw [add_sub_cancel] at this
    exact this.trans (max_le hm h.totalDegree_le)
  have hd (j : Fin 2) : Low (n + 1) (pderiv j q) :=
    low_of_lt ((totalDegree_pderiv j q).trans_lt (by omega))
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show star ħ (X 0) q - X 0 * m = X 0 * (q - m) + (ħ * I / 2) • pderiv 1 q by
      rw [X0_star]; ring]
    exact (h.X_mul 0).add ((hd 1).smul _)
  · rw [show star ħ (X 1) q - X 1 * m = X 1 * (q - m) + (-(ħ * I / 2)) • pderiv 0 q by
      rw [X1_star, neg_smul]; ring]
    exact (h.X_mul 1).add ((hd 0).smul _)

/-- `k` star products by `xᵢ` are a product by `xᵢᵏ` up to lower degrees. -/
theorem low_star_iterate (ħ : ℂ) (i : Fin 2) (k : ℕ) {n : ℕ} {q m : Symbol}
    (hm : m.totalDegree ≤ n) (h : Low n (q - m)) :
    Low (n + k) ((star ħ (X i))^[k] q - X i ^ k * m) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← add_assoc]
    refine low_star ħ i ?_ ih
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]; omega)

/-- Powers in the Moyal algebra are iterated star products. -/
theorem Moyal.of_pow_mul (ħ : ℂ) (i : Fin 2) (k : ℕ) (q : Symbol) :
    Moyal.of ħ (X i) ^ k * Moyal.of ħ q = Moyal.of ħ ((star ħ (X i))^[k] q) := by
  induction k with
  | zero => exact one_mul _
  | succ k ih => rw [pow_succ', mul_assoc, ih, Function.iterate_succ_apply', Moyal.of_mul]

/-- `Ψ (p̂ᵃ x̂ᵇ)` is `pᵃ xᵇ` up to terms of lower degree. -/
theorem low_normal (ħ : ℂ) (a b : ℕ) :
    Low (a + b) ((Moyal.of ħ).symm (Ψ ħ (normal _ a b)) - X 1 ^ a * X 0 ^ b) := by
  have h0 := low_star_iterate ħ 0 b (n := 0) (q := 1) (m := 1) (by simp) (by simp [Low])
  rw [zero_add, mul_one] at h0
  have h1 := low_star_iterate ħ 1 a (by rw [totalDegree_X_pow]) h0
  rw [add_comm] at h1
  have e : Ψ ħ (normal _ a b) = Moyal.of ħ ((star ħ (X 1))^[a] ((star ħ (X 0))^[b] 1)) := by
    rw [normal, map_mul, map_pow, map_pow, Ψ_x, Ψ_p, ← Moyal.of_pow_mul,
      show Moyal.of ħ (X 0) ^ b = Moyal.of ħ (X 0) ^ b * Moyal.of ħ 1 from (mul_one _).symm,
      Moyal.of_pow_mul]
  rw [e, LinearEquiv.symm_apply_apply]
  exact h1

/-! ## Ψ is bijective -/

/-- The exponents of `pᵃ xᵇ` determine `a` and `b`. -/
theorem single_add_single_inj {a b a' b' : ℕ} :
    (Finsupp.single (1 : Fin 2) a + Finsupp.single 0 b = Finsupp.single 1 a' + Finsupp.single 0 b')
      ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h 1
    have h0 := DFunLike.congr_fun h 0
    simp at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `pᵃ xᵇ` has degree `a + b`. -/
theorem degree_single_add_single (a b : ℕ) :
    (Finsupp.single (1 : Fin 2) a + Finsupp.single 0 b).degree = a + b := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- `pᵃ xᵇ` as a monomial. -/
theorem X1_pow_mul_X0_pow (a b : ℕ) :
    (X 1 ^ a * X 0 ^ b : Symbol) = monomial (Finsupp.single 1 a + Finsupp.single 0 b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-- `Ψ` is one to one: a nonzero combination of normal monomials keeps a top-degree
coefficient. -/
theorem Ψ_injective (ħ : ℂ) : Function.Injective (Ψ ħ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz' : z ∈ Submodule.span ℂ (Set.range fun ab : ℕ × ℕ => normal (I * ħ) ab.1 ab.2) := by
    rw [span_normal]; exact Submodule.mem_top
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz'
  by_contra hne
  have hf : f ≠ 0 := by rintro rfl; exact hne (by simp)
  obtain ⟨ab0, h0, hmax⟩ := f.support.exists_max_image (fun ab => ab.1 + ab.2)
    (Finsupp.support_nonempty_iff.2 hf)
  set s0 : Fin 2 →₀ ℕ := Finsupp.single 1 ab0.1 + Finsupp.single 0 ab0.2
  have key (ab : ℕ × ℕ) (hab : ab ∈ f.support) :
      ((Moyal.of ħ).symm (Ψ ħ (normal _ ab.1 ab.2))).coeff s0 = if ab = ab0 then 1 else 0 := by
    have hr := low_normal ħ ab.1 ab.2 s0 (by rw [degree_single_add_single]; exact hmax ab hab)
    rw [← sub_add_cancel ((Moyal.of ħ).symm (Ψ ħ (normal _ ab.1 ab.2))) (X 1 ^ ab.1 * X 0 ^ ab.2),
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hr, zero_add, X1_pow_mul_X0_pow,
      coeff_monomial]
    congr 1
    rw [single_add_single_inj, Prod.ext_iff]
  have hc := congrArg (fun m : Moyal ħ => ((Moyal.of ħ).symm m).coeff s0) hz
  simp only [Finsupp.sum, map_sum, map_smul, map_zero] at hc
  rw [coeff_sum, Finset.sum_eq_single ab0] at hc
  · simp [key ab0 h0] at hc
    exact (Finsupp.mem_support_iff.1 h0) hc
  · intro ab hab hne'
    simp [key ab hab, hne']
  · intro h; exact absurd h0 h

/-- `Ψ` is onto, by induction on the degree. -/
theorem Ψ_surjective (ħ : ℂ) : Function.Surjective (Ψ ħ) := by
  suffices h : ∀ n (q : Symbol), q.totalDegree ≤ n →
      Moyal.of ħ q ∈ LinearMap.range (Ψ ħ).toLinearMap by
    intro q
    obtain ⟨z, hz⟩ := h _ ((Moyal.of ħ).symm q) le_rfl
    exact ⟨z, by simpa using hz⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q hq
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have es : s = Finsupp.single 1 (s 1) + Finsupp.single 0 (s 0) := by
    ext i; fin_cases i <;> simp
  have hsd : s 1 + s 0 ≤ n := by
    have := (le_totalDegree hs).trans hq
    change s.degree ≤ n at this
    rwa [es, degree_single_add_single] at this
  rw [es, show ∀ c : ℂ, monomial (Finsupp.single 1 (s 1) + Finsupp.single 0 (s 0)) c =
      c • (X 1 ^ s 1 * X 0 ^ s 0 : Symbol) from fun c => by
        rw [X1_pow_mul_X0_pow, smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hr := low_normal ħ (s 1) (s 0)
  set r := (Moyal.of ħ).symm (Ψ ħ (normal _ (s 1) (s 0))) - X 1 ^ s 1 * X 0 ^ s 0
  rw [show (X 1 ^ s 1 * X 0 ^ s 0 : Symbol) =
      (Moyal.of ħ).symm (Ψ ħ (normal _ (s 1) (s 0))) - r by simp [r], map_sub,
    LinearEquiv.apply_symm_apply]
  refine Submodule.sub_mem _ ⟨normal _ _ _, rfl⟩ ?_
  rcases Nat.eq_zero_or_pos (s 1 + s 0) with h0 | hpos
  · rw [h0] at hr
    rw [hr.eq_zero, map_zero]
    exact Submodule.zero_mem _
  · exact ih _ ((hr.lt hpos).trans_le hsd) r le_rfl

/-- The polynomial counterpart of the 2012 paper's conclusion, for every complex `ħ`: the Moyal
algebra of polynomial symbols is isomorphic to the Heisenberg algebra `[x̂, p̂] = iħ`, by a linear
bijection that sends the star product to the product and the coordinates to the operators. -/
theorem moyal_iso_complex (ħ : ℂ) :
    ∃ Φ : Symbol →ₗ[ℂ] Heisenberg (I * ħ), Function.Bijective Φ ∧
      Φ (X 0) = x _ ∧ Φ (X 1) = p _ ∧ ∀ a b, Φ (star ħ a b) = Φ a * Φ b := by
  let e := AlgEquiv.ofBijective (Ψ ħ) ⟨Ψ_injective ħ, Ψ_surjective ħ⟩
  refine ⟨e.symm.toLinearMap.comp (Moyal.of ħ).toLinearMap,
    e.symm.bijective.comp (Moyal.of ħ).bijective, ?_, ?_, fun a b => ?_⟩
  · exact (AlgEquiv.symm_apply_eq e).2 (Ψ_x ħ).symm
  · exact (AlgEquiv.symm_apply_eq e).2 (Ψ_p ħ).symm
  · exact (congrArg e.symm (Moyal.of_mul ħ a b).symm).trans (map_mul e.symm _ _)

end DisCoLean.HileyMoyal
