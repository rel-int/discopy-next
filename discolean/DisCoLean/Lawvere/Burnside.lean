import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.LinearCombination
import DisCoLean.Lawvere.Qualitative

/-! # The Burnside ring of `S^{P(T)ᵒᵖ}` and the exponential `I^I` in `S^{M(T)ᵒᵖ}`

Two theorems of Lawvere, *Qualitative distinctions between some toposes of generalized graphs*
(1989).

* p. 285–286. A presheaf on `P(T)`, the category with two objects `U`, `I` and `T` arrows `U ⟶ I`,
  is a set of nodes, a set of `T`-gons and the `t`-th vertex of each `T`-gon (p. 284), here the
  structure `PGraph T`. Its representables `U` and `I` satisfy `I² ≅ I + (T² - T) U`,
  `U² ≅ U` and `U I ≅ T U`. In any commutative algebra over a ring where `T² - T` is invertible,
  elements `x`, `u` with these relations satisfy `x³ = (1 + T)x² - Tx`, i.e. `x(x - 1)(x - T) = 0`,
  `u = (x² - x)/(T² - T)`, and `u² = u` follows from the other two. The theorem: the ring they
  present is the ring of functions on the three-point spectrum `{0, 1, T}`, i.e. `R³` with
  `x = (0, 1, T)`, `u = (0, 0, 1)` is initial among such algebras.
* pp. 292–293. In right `M(T)`-sets the exponential `I^I` of the regular representation is the
  set of `f : M × M → M` with `f(ut, vt) = f(u, v)t`, acted on by `(ft)(s, x) = f(ts, x)`. The
  theorem: for `T ≠ 2` it is a polynomial in `I`: `1 + I` when `T` has at least three elements
  (this file proves the map `1 + I ⟶ I^I` of p. 292 a bijection of `M(T)`-sets, for any such `T`),
  `1` when `T` is empty, and `2I²` when `T` has one element.

Interpretations: presheaves on `P(T)` are their concrete description of p. 284 rather than
functors, and the rationalized Burnside ring, which Mathlib lacks, is replaced by the universal
algebra presented by the relations that the isomorphisms give. This is weaker than p. 286: that
the map from `R³` onto the Yoneda-generated subring is injective is an informal bridge, not
proved here. For finite `T > 1` it follows from the marks (the number of `T`-gons with all
vertices equal, of all `T`-gons, of nodes), additive and multiplicative, which send `1`, `x`, `u`
to `(1, 1, 1)`, `(0, 1, T)`, `(0, 0, 1)` and so give a left inverse on the finite Burnside ring.
Not stated: that `I^I` is no polynomial when `T = 2`. -/

universe u

namespace DisCoLean.Lawvere.Burnside

open DisCoLean.Lawvere.Qualitative

section PGraph

variable (T : Type u)

/-- p. 284: a presheaf on `P(T)`, its `T`-gons, its nodes and the `t`-th vertex of each `T`-gon. -/
structure PGraph where
  /-- The `T`-gons. -/
  F : Type u
  /-- The nodes. -/
  N : Type u
  /-- The `t`-th vertex. -/
  v : T → F → N

variable {T}

/-- An isomorphism of presheaves on `P(T)`. -/
structure PGraph.Iso (X Y : PGraph T) where
  /-- On `T`-gons. -/
  f : X.F ≃ Y.F
  /-- On nodes. -/
  n : X.N ≃ Y.N
  comm : ∀ t x, n (X.v t x) = Y.v t (f x)

namespace PGraph

/-- The cartesian product. -/
def prod (X Y : PGraph T) : PGraph T := ⟨X.F × Y.F, X.N × Y.N, fun t p => (X.v t p.1, Y.v t p.2)⟩

/-- The sum. -/
def sum (X Y : PGraph T) : PGraph T := ⟨X.F ⊕ Y.F, X.N ⊕ Y.N, fun t => Sum.map (X.v t) (Y.v t)⟩

/-- The multiple `S × X` of `X` by a discrete set `S`. -/
def smul (S : Type u) (X : PGraph T) : PGraph T := ⟨S × X.F, S × X.N, fun t p => (p.1, X.v t p.2)⟩

variable (T)

/-- The representable `U`, the generic node. -/
def node : PGraph T := ⟨PEmpty, PUnit, fun _ => PEmpty.elim⟩

/-- The representable `I`, the generic `T`-gon, whose `t`-th vertex is `t`. -/
def gon : PGraph T := ⟨PUnit, T, fun t _ => t⟩

/-- `I² ≅ I + (T² - T) U`: the diagonal `T`-gon of `I²` and its `T² - T` bare nodes. -/
def gonSq [DecidableEq T] :
    Iso (prod (gon T) (gon T)) (sum (gon T) (smul {p : T × T // p.1 ≠ p.2} (node T))) where
  f := { toFun := fun _ => .inl PUnit.unit, invFun := fun _ => (PUnit.unit, PUnit.unit)
         left_inv := fun _ => rfl
         right_inv := by rintro (_ | ⟨_, x⟩); rfl; exact x.elim }
  n := { toFun := fun (p : T × T) => if h : p.1 = p.2 then .inl p.1 else .inr (⟨p, h⟩, PUnit.unit)
         invFun := fun (s : T ⊕ ({p : T × T // p.1 ≠ p.2} × PUnit)) =>
           match s with | .inl t => (t, t) | .inr (p, _) => p.1
         left_inv := fun (p : T × T) => by
           by_cases h : p.1 = p.2
           · simp only [h, ↓reduceDIte]; exact Prod.ext h.symm rfl
           · simp only [h, ↓reduceDIte]; rfl
         right_inv := by
           rintro (t | ⟨⟨p, h⟩, ⟨⟩⟩)
           · exact dite_eq_left_of_eq_true (eq_true (rfl : (t : T) = t))
           · show (if h : p.1 = p.2 then _ else _) = _
             simp only [h, ↓reduceDIte]; rfl }
  comm t _ := by
    exact dite_eq_left_of_eq_true (eq_true (rfl : (t : T) = t))

/-- `U² ≅ U`. -/
def nodeSq : Iso (prod (node T) (node T)) (node T) where
  f := { toFun := fun p => p.1.elim, invFun := fun x => x.elim
         left_inv := fun p => p.1.elim, right_inv := fun x => x.elim }
  n := { toFun := fun _ => PUnit.unit, invFun := fun _ => (PUnit.unit, PUnit.unit)
         left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  comm _ p := p.1.elim

/-- `U I ≅ T U`: the nodes of `I`. -/
def nodeGon : Iso (prod (node T) (gon T)) (smul T (node T)) where
  f := { toFun := fun p => p.1.elim, invFun := fun x => x.2.elim
         left_inv := fun p => p.1.elim, right_inv := fun x => x.2.elim }
  n := { toFun := fun p => (p.2, PUnit.unit), invFun := fun p => (PUnit.unit, p.1)
         left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  comm _ p := p.1.elim

end PGraph

end PGraph

section Rings

variable {A : Type*} [CommRing A]

/-- p. 286: from `x² = x + (T² - T) u` and `x u = T u`, `x³ = (1 + T) x² - T x`, which factors as
`x (x - 1) (x - T) = 0`. -/
theorem cubic {t x u : A} (h₁ : x ^ 2 = x + (t ^ 2 - t) * u) (h₃ : x * u = t * u) :
    x ^ 3 = (1 + t) * x ^ 2 - t * x ∧ x * (x - 1) * (x - t) = 0 := by
  constructor
  · linear_combination (x - t) * h₁ + (t ^ 2 - t) * h₃
  · linear_combination (x - t) * h₁ + (t ^ 2 - t) * h₃

/-- p. 286: when `T² - T` is invertible, `u = (x² - x) / (T² - T)` and the relation `u² = u`
follows from the other two. -/
theorem u_eq {t x u : A} (ht : IsUnit (t ^ 2 - t)) (h₁ : x ^ 2 = x + (t ^ 2 - t) * u)
    (h₃ : x * u = t * u) : u = ↑ht.unit⁻¹ * (x ^ 2 - x) ∧ u ^ 2 = u := by
  have hi : (↑ht.unit⁻¹ : A) * (t ^ 2 - t) = 1 := ht.val_inv_mul
  have hu : u = ↑ht.unit⁻¹ * (x ^ 2 - x) := by linear_combination (-u) * hi - ↑ht.unit⁻¹ * h₁
  refine ⟨hu, ?_⟩
  have hc := (cubic h₁ h₃).2
  -- `(T² - T)² (u² - u) = x (x - 1) (x - T) (x + T - 1)`
  have : (t ^ 2 - t) ^ 2 * (u ^ 2 - u) = 0 := by
    linear_combination (-((t ^ 2 - t) * u + x ^ 2 - x) + (t ^ 2 - t)) * h₁ + (x + t - 1) * hc
  have hu2 : (↑ht.unit⁻¹ : A) ^ 2 * ((t ^ 2 - t) ^ 2 * (u ^ 2 - u)) = u ^ 2 - u := by
    linear_combination (u ^ 2 - u) * (↑ht.unit⁻¹ * (t ^ 2 - t) + 1) * hi
  rw [this, mul_zero] at hu2
  exact (sub_eq_zero.1 hu2.symm)

end Rings

section Spectrum

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- `x = (0, 1, T)` and `u = (0, 0, 1)` in the functions on the spectrum `{0, 1, T}` satisfy the
relations. -/
theorem relations_spectrum (T : R) :
    ((0, 1, T) : R × R × R) ^ 2 = (0, 1, T) + (T ^ 2 - T) • (0, 0, 1) ∧
      ((0, 0, 1) : R × R × R) ^ 2 = (0, 0, 1) ∧
      ((0, 1, T) : R × R × R) * (0, 0, 1) = T • (0, 0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

/-- Every algebra map out of `R³` is determined by the images of `x = (0, 1, T)` and
`u = (0, 0, 1)`. -/
theorem eq_of_spectrum (T : R) (ψ : (R × R × R) →ₐ[R] A) (p : R × R × R) :
    ψ p = algebraMap R A p.1 * (1 - (ψ (0, 1, T) - algebraMap R A T * ψ (0, 0, 1)) - ψ (0, 0, 1)) +
      algebraMap R A p.2.1 * (ψ (0, 1, T) - algebraMap R A T * ψ (0, 0, 1)) +
      algebraMap R A p.2.2 * ψ (0, 0, 1) := by
  have hp : p = p.1 • (1 - ((0, 1, T) - T • (0, 0, 1)) - (0, 0, 1)) +
      p.2.1 • ((0, 1, T) - T • (0, 0, 1)) + p.2.2 • ((0, 0, 1) : R × R × R) := by
    ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_sub, map_one, map_smul]
  simp only [Algebra.smul_def]

/-- p. 286, Theorem: the ring presented by the generic figure `x` and the generic node `u`, with
`x² = x + (T² - T) u`, `u² = u` and `x u = T u`, is the ring of functions on the three-point
spectrum `{0, 1, T}` when `T` and `T - 1` are invertible: `R³` with `x = (0, 1, T)` and
`u = (0, 0, 1)` satisfies the relations, and maps uniquely to any algebra with such `x`, `u`. -/
theorem spectrum (T : R) (hT : IsUnit T) (hT1 : IsUnit (T - 1)) {x u : A}
    (h₁ : x ^ 2 = x + algebraMap R A (T ^ 2 - T) * u) (h₃ : x * u = algebraMap R A T * u) :
    ∃! φ : (R × R × R) →ₐ[R] A, φ (0, 1, T) = x ∧ φ (0, 0, 1) = u := by
  set t := algebraMap R A T
  set a := algebraMap R A ↑hT.unit⁻¹
  set b := algebraMap R A ↑hT1.unit⁻¹
  have ha : a * t = 1 := by rw [← map_mul, hT.val_inv_mul, map_one]
  have hb : b * (t - 1) = 1 := by rw [← map_one (algebraMap R A), ← map_sub, ← map_mul,
    hT1.val_inv_mul, map_one]
  have h₁' : x ^ 2 = x + (t ^ 2 - t) * u := by rw [h₁]; simp [t]
  have hc : x * (x - 1) * (x - t) = 0 := (cubic h₁' h₃).2
  set e₀ := a * ((x - 1) * (x - t))
  set e₁ := -b * (x * (x - t))
  set e₂ := a * b * (x * (x - 1))
  have hsum : e₀ + e₁ + e₂ = 1 := by
    linear_combination (-a * ((x - 1) * (x - t)) + 1) * hb + (b * (x * (x - t)) + b * (t - 1)) * ha
  have h00 : e₀ * e₀ = e₀ := by
    linear_combination a ^ 2 * (x - 1 - t) * hc + a * ((x - 1) * (x - t)) * ha
  have h11 : e₁ * e₁ = e₁ := by
    linear_combination b ^ 2 * (x - t + 1) * hc - b * (x * (x - t)) * hb
  have h22 : e₂ * e₂ = e₂ := by
    linear_combination a ^ 2 * b ^ 2 * (x + t - 1) * hc +
      a * b * (x * (x - 1)) * (b * (t - 1)) * ha + a * b * (x * (x - 1)) * hb
  have h01 : e₀ * e₁ = 0 := by linear_combination (-a * b * (x - t)) * hc
  have h02 : e₀ * e₂ = 0 := by linear_combination (a ^ 2 * b * (x - 1)) * hc
  have h12 : e₁ * e₂ = 0 := by linear_combination (-a * b ^ 2 * x) * hc
  let φ : (R × R × R) →ₐ[R] A :=
    { toFun := fun p => algebraMap R A p.1 * e₀ + algebraMap R A p.2.1 * e₁ +
        algebraMap R A p.2.2 * e₂
      map_one' := by simp [hsum]
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        linear_combination (-(algebraMap R A p.1 * algebraMap R A q.1)) * h00 -
          (algebraMap R A p.2.1 * algebraMap R A q.2.1) * h11 -
          (algebraMap R A p.2.2 * algebraMap R A q.2.2) * h22 -
          (algebraMap R A p.1 * algebraMap R A q.2.1 + algebraMap R A p.2.1 * algebraMap R A q.1) *
            h01 -
          (algebraMap R A p.1 * algebraMap R A q.2.2 + algebraMap R A p.2.2 * algebraMap R A q.1) *
            h02 -
          (algebraMap R A p.2.1 * algebraMap R A q.2.2 +
            algebraMap R A p.2.2 * algebraMap R A q.2.1) * h12
      map_zero' := by simp
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      commutes' := fun r => by
        simp only [Prod.algebraMap_apply]
        linear_combination algebraMap R A r * hsum }
  have hx : φ (0, 1, T) = x := by
    show algebraMap R A 0 * e₀ + algebraMap R A 1 * e₁ + algebraMap R A T * e₂ = x
    simp only [map_zero, map_one, zero_mul, zero_add, one_mul]
    linear_combination x * hb + b * (x * (x - 1)) * ha
  have hu : φ (0, 0, 1) = u := by
    show algebraMap R A 0 * e₀ + algebraMap R A 0 * e₁ + algebraMap R A 1 * e₂ = u
    simp only [map_zero, map_one, zero_mul, zero_add, one_mul]
    linear_combination (a * b) * h₁' + (u * b * (t - 1)) * ha + u * hb
  refine ⟨φ, ⟨hx, hu⟩, fun ψ ⟨hψx, hψu⟩ => AlgHom.ext fun p => ?_⟩
  rw [eq_of_spectrum T ψ p, eq_of_spectrum T φ p, hψx, hψu, hx, hu]

end Spectrum

section Exponential

variable (T : Type u)

/-- p. 292: the exponential `I^I` of the regular right representation `I = M(T)`: the maps
`f : M × M → M` with `f(ut, vt) = f(u, v) t`. -/
@[ext]
structure Exp where
  /-- The map of two variables. -/
  f : MT T → MT T → MT T
  eqv : ∀ u v t, f (u * t) (v * t) = f u v * t

variable {T}

/-- The right action `(f t)(s, x) = f(t s, x)` on `I^I`. -/
def Exp.act (e : Exp T) (t : MT T) : Exp T :=
  ⟨fun s x => e.f (t * s) x, fun u v t' => by rw [← mul_assoc, e.eqv]⟩

/-- The constant `a` of `M(T)`. -/
def cst (a : T) : MT T := some a

theorem cst_mul (a : T) (y : MT T) : cst a * y = cst a := rfl

theorem cst_inj {a b : T} : cst a = cst b ↔ a = b := Option.some_inj

theorem cst_ne_one (a : T) : cst a ≠ 1 := Option.some_ne_none a

theorem one_or_cst (y : MT T) : y = 1 ∨ ∃ b, y = cst b := by
  rcases y with _ | b
  · exact Or.inl rfl
  · exact Or.inr ⟨b, rfl⟩

variable (T)

/-- `1 + I`, with the trivial action on `1`. -/
def onePlusAct (p : Option (MT T)) (t : MT T) : Option (MT T) := p.map (· * t)

/-- p. 292: the map `1 + I ⟶ I^I`, the name of the identity (the second projection) and the
inclusion of constants `m ↦ ((s, x) ↦ m s)`. -/
def toExp : Option (MT T) → Exp T
  | none => ⟨fun _ x => x, fun _ _ _ => rfl⟩
  | some m => ⟨fun s _ => m * s, fun _ _ _ => (mul_assoc _ _ _).symm⟩

variable {T}

/-- `1 + I ⟶ I^I` is a map of right `M(T)`-sets. -/
theorem toExp_act (p : Option (MT T)) (t : MT T) :
    toExp T (onePlusAct T p t) = (toExp T p).act t := by
  cases p <;> ext <;> simp [toExp, onePlusAct, Exp.act, mul_assoc]

/-- p. 292, after Schanuel: for `T` with at least three elements, `1 + I ⟶ I^I` is an isomorphism,
so `I^I = Φ_T(I)` with `Φ_T(x) = 1 + x`. -/
theorem toExp_bijective (h3 : ∃ a b c : T, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Function.Bijective (toExp T) := by
  obtain ⟨a₀, b₀, c₀, hab, hac, hbc⟩ := h3
  have third : ∀ x y : T, ∃ z, z ≠ x ∧ z ≠ y := by
    intro x y
    by_cases h₁ : a₀ ≠ x ∧ a₀ ≠ y
    · exact ⟨a₀, h₁⟩
    by_cases h₂ : b₀ ≠ x ∧ b₀ ≠ y
    · exact ⟨b₀, h₂⟩
    refine ⟨c₀, ?_, ?_⟩ <;> rintro rfl <;> simp_all [eq_comm]
  have other : ∀ x : T, ∃ z, z ≠ x := fun x => (third x x).imp fun _ h => h.1
  constructor
  · intro p q hpq
    have e := fun u v => congrArg (fun g : Exp T => g.f u v) hpq
    have e₁ := e 1 1
    have e₂ := e 1 (cst a₀)
    obtain ⟨d, hd⟩ := other a₀
    rcases p with _ | p <;> rcases q with _ | q <;>
      simp only [toExp, mul_one, one_mul, cst_mul] at e₁ e₂
    · rfl
    · rcases one_or_cst q with rfl | ⟨b, rfl⟩
      · exact absurd e₂ (cst_ne_one a₀)
      · exact absurd e₁ (cst_ne_one b).symm
    · rcases one_or_cst p with rfl | ⟨b, rfl⟩
      · exact absurd e₂.symm (cst_ne_one a₀)
      · exact absurd e₁.symm (cst_ne_one b).symm
    · rw [e₁]
  · rintro ⟨f, hf⟩
    have F₁ : ∀ a b, f (cst a) (cst b) = f 1 (cst b) * cst a := fun a b => by
      simpa [one_mul, cst_mul] using hf 1 (cst b) (cst a)
    have F₂ : ∀ a b, f (cst a) (cst b) = f (cst a) 1 * cst b := fun a b => by
      simpa [one_mul, cst_mul] using hf (cst a) 1 (cst b)
    have F₃ : ∀ a, f (cst a) (cst a) = f 1 1 * cst a := fun a => by
      simpa [one_mul] using hf 1 1 (cst a)
    have key : ∀ a b, f 1 (cst b) * cst a = f (cst a) 1 * cst b := fun a b =>
      (F₁ a b).symm.trans (F₂ a b)
    have finish : ∀ p : Option (MT T), f 1 1 = (toExp T p).f 1 1 →
        (∀ b, f 1 (cst b) = (toExp T p).f 1 (cst b)) →
        (∀ a, f (cst a) 1 = (toExp T p).f (cst a) 1) → toExp T p = ⟨f, hf⟩ := by
      intro p hw hg hh
      refine Exp.ext (funext fun u => funext fun v => ?_)
      rcases one_or_cst u with rfl | ⟨a, rfl⟩ <;> rcases one_or_cst v with rfl | ⟨b, rfl⟩
      · exact hw.symm
      · exact (hg b).symm
      · exact (hh a).symm
      · show _ = f (cst a) (cst b)
        rw [F₁, hg b]
        simpa [one_mul, cst_mul] using ((toExp T p).eqv 1 (cst b) (cst a))
    by_cases hA : ∃ b₁, f 1 (cst b₁) = 1
    · -- the first projection, `p = 1`
      obtain ⟨b₁, hb₁⟩ := hA
      have hh₁ : ∀ a, a ≠ b₁ → f (cst a) 1 = cst a := fun a ha => by
        have := key a b₁
        rw [hb₁, one_mul] at this
        rcases one_or_cst (f (cst a) 1) with hfa | ⟨c, hfa⟩ <;> rw [hfa] at this ⊢
        · rw [one_mul] at this; exact absurd (cst_inj.1 this) ha
        · rw [cst_mul] at this; exact this.symm
      have hb₁' : f (cst b₁) 1 = 1 ∨ f (cst b₁) 1 = cst b₁ := by
        have := key b₁ b₁
        rw [hb₁, one_mul] at this
        rcases one_or_cst (f (cst b₁) 1) with hfa | ⟨c, hfa⟩
        · exact Or.inl hfa
        · rw [hfa, cst_mul] at this; exact Or.inr (hfa.trans this.symm)
      have hg : ∀ b, f 1 (cst b) = 1 := fun b => by
        by_cases hbb : b = b₁
        · rw [hbb, hb₁]
        obtain ⟨c, hc₁, hc₂⟩ := third b₁ b
        have e₁ := key c b
        rw [hh₁ c hc₁, cst_mul] at e₁
        have e₂ := key b₁ b
        rcases one_or_cst (f 1 (cst b)) with hfb | ⟨d, hfb⟩
        · exact hfb
        · exfalso
          rw [hfb, cst_mul] at e₁ e₂
          rw [e₁] at e₂
          rcases hb₁' with h' | h' <;> rw [h'] at e₂
          · rw [one_mul] at e₂; exact hc₂ (cst_inj.1 e₂)
          · rw [cst_mul] at e₂; exact hc₁ (cst_inj.1 e₂)
      have hh : ∀ a, f (cst a) 1 = cst a := fun a => by
        obtain ⟨b, hb⟩ := other a
        have := key a b
        rw [hg b, one_mul] at this
        rcases one_or_cst (f (cst a) 1) with hfa | ⟨c, hfa⟩ <;> rw [hfa] at this ⊢
        · rw [one_mul] at this; exact absurd (cst_inj.1 this).symm hb
        · rw [cst_mul] at this; exact this.symm
      have hw : f 1 1 = 1 := by
        rcases one_or_cst (f 1 1) with hfw | ⟨c, hfw⟩
        · exact hfw
        · exfalso
          obtain ⟨d, hd⟩ := other c
          have := (F₃ d).symm.trans (F₁ d d)
          rw [hfw, cst_mul, hg d, one_mul] at this
          exact hd (cst_inj.1 this).symm
      exact ⟨some 1, finish _ (by simp [toExp, hw]) (fun b => by simp [toExp, hg b])
        (fun a => by simp [toExp, hh a])⟩
    push Not at hA
    have hg' : ∀ b, ∃ c, f 1 (cst b) = cst c := fun b =>
      (one_or_cst (f 1 (cst b))).resolve_left (hA b)
    by_cases hB : ∃ a₁, f (cst a₁) 1 = 1
    · -- the second projection, `p = none`
      obtain ⟨a₁, ha₁⟩ := hB
      have hg : ∀ b, f 1 (cst b) = cst b := fun b => by
        obtain ⟨c, hc⟩ := hg' b
        have := key a₁ b
        rw [ha₁, one_mul, hc, cst_mul] at this
        rw [hc, this]
      have hh : ∀ a, f (cst a) 1 = 1 := fun a => by
        rcases one_or_cst (f (cst a) 1) with hfa | ⟨c, hfa⟩
        · exact hfa
        · exfalso
          obtain ⟨d, hd⟩ := other c
          have := key a d
          rw [hg d, hfa, cst_mul, cst_mul] at this
          exact hd (cst_inj.1 this)
      have hw : f 1 1 = 1 := by
        rcases one_or_cst (f 1 1) with hfw | ⟨c, hfw⟩
        · exact hfw
        · exfalso
          obtain ⟨d, hd⟩ := other c
          have := (F₃ d).symm.trans (F₁ d d)
          rw [hfw, cst_mul, hg d, cst_mul] at this
          exact hd (cst_inj.1 this).symm
      exact ⟨none, finish _ (by simp [toExp, hw]) (fun b => by simp [toExp, hg b])
        (fun a => by simp [toExp, hh a])⟩
    · -- a constant, `p = c`
      push Not at hB
      have hh' : ∀ a, ∃ c, f (cst a) 1 = cst c := fun a =>
        (one_or_cst (f (cst a) 1)).resolve_left (hB a)
      have all : ∀ a b, f 1 (cst b) = f (cst a) 1 := fun a b => by
        obtain ⟨d, hd⟩ := hg' b
        obtain ⟨e, he⟩ := hh' a
        have := key a b
        rw [hd, he, cst_mul, cst_mul] at this
        rw [hd, he, this]
      obtain ⟨c, hc⟩ := hg' a₀
      have hg : ∀ b, f 1 (cst b) = cst c := fun b => (all a₀ b).trans ((all a₀ a₀).symm.trans hc)
      have hh : ∀ a, f (cst a) 1 = cst c := fun a => (all a a₀).symm.trans hc
      have hw : f 1 1 = cst c := by
        rcases one_or_cst (f 1 1) with hfw | ⟨d, hfw⟩
        · exfalso
          obtain ⟨e, he⟩ := other c
          have := (F₃ e).symm.trans (F₁ e e)
          rw [hfw, one_mul, hg e, cst_mul] at this
          exact he (cst_inj.1 this)
        · have := (F₃ a₀).symm.trans (F₁ a₀ a₀)
          rw [hfw, cst_mul, hg a₀, cst_mul] at this
          rw [hfw, this]
      exact ⟨some (cst c), finish _ (by simp [toExp, hw, cst_mul])
        (fun b => by simp [toExp, hg b, cst_mul]) (fun a => by simp [toExp, hh a, cst_mul])⟩

/-- p. 293: `Φ₀ = 1`: for `T` empty, `I^I` has exactly one element. -/
theorem exp_empty [IsEmpty T] (e e' : Exp T) : e = e' := by
  have h : ∀ y : MT T, y = 1 := fun y =>
    (one_or_cst y).resolve_right fun ⟨b, _⟩ => isEmptyElim b
  ext u v
  rw [h (e.f u v), h (e'.f u v)]

/-- The underlying functions, to transfer finiteness and decidability to `I^I`. -/
def Exp.equivSubtype :
    Exp T ≃ {f : MT T → MT T → MT T // ∀ u v t, f (u * t) (v * t) = f u v * t} where
  toFun e := ⟨e.f, e.eqv⟩
  invFun f := ⟨f.1, f.2⟩

instance : Fintype (MT Unit) := inferInstanceAs (Fintype (Option Unit))
instance : DecidableEq (MT Unit) := inferInstanceAs (DecidableEq (Option Unit))
instance : Fintype (Exp Unit) := Fintype.ofEquiv _ Exp.equivSubtype.symm
instance : DecidableEq (Exp Unit) := Exp.equivSubtype.decidableEq

/-- The swap of `1` and the constant of `M(1)`. -/
def swap1 (y : MT Unit) : MT Unit := if y = 1 then cst () else 1

/-- The map `I^I ⟶ 2 I²` for `T = 1`: the component is told by `f(0, 1)`, and inside it `f` is
recorded by `(f(1, 1), f(1, 0))`, renamed so that the point of the component goes to `(0, 0)`. -/
def toTwoSq (e : Exp Unit) : Bool × (MT Unit × MT Unit) :=
  (decide (e.f (cst ()) 1 = 1),
    (if e.f (cst ()) 1 = 1 then swap1 (e.f 1 1) else e.f 1 1, e.f 1 (cst ())))

/-- p. 293: `Φ₁(x) = 2x²`: for `T` with one element, `I^I ≅ 2 I²` as right `M(T)`-sets, `I²` with
the diagonal action. -/
theorem toTwoSq_bijective : Function.Bijective toTwoSq := by decide

theorem toTwoSq_act (e : Exp Unit) (t : MT Unit) :
    toTwoSq (e.act t) = ((toTwoSq e).1, ((toTwoSq e).2.1 * t, (toTwoSq e).2.2 * t)) := by
  revert e t; decide

end Exponential

end DisCoLean.Lawvere.Burnside
