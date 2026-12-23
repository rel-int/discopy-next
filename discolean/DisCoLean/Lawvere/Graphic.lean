import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.TFAE
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.CategoryTheory.SingleObj

/-! # Graphic monoids

The definitions and propositions of F. William Lawvere, *Display of graphics and their
applications, as exemplified by 2-categories and the Hegelian "taco"* (Proceedings of the First
International Conference on Algebraic Methodology and Software Technology, Iowa City, 1989,
pp. 51–74), with the numbers of the paper.

A graphic monoid satisfies `x * y * x = x * y`. The paper also asks a graphic to be finite; here
finiteness is a separate hypothesis, taken only where a statement needs it. An application of `M`
is a right action, `MulAction Mᵐᵒᵖ X`, written `x <• a`. The product `a * b` of the paper is
composition `a ∘ b`, so that `x <• (a * b) = (x <• a) <• b` and the constants, `c * x = c`, are the
elements that absorb on the left.

The informal parts, such as the "displays" and the uses in libraries, are not stated, nor is the
remark after Proposition 14 about linear families of split epimorphisms, which does not say which
composites it takes. §IV is here only through the taco, Propositions 19 and 20, computed from a
multiplication table. Proposition 16 needs Kelly and Lawvere's ideals of a category and is not
stated. The skeleta are in `DisCoLean.Lawvere.GraphicToposes`, and the Aufhebung, Proposition 17
and the dimension in `DisCoLean.Lawvere.Dimension`; Proposition 18 is stated here as the
disconnectedness of `M ∖ {1}` its proof gives. The claim of Proposition 19 that `q` alone has no
adjoint, which needs the 2-cells of the taco, is not stated.
-/

open scoped RightActions Pointwise

universe u v

namespace DisCoLean.Lawvere.Graphic

/-- §I: a graphic monoid satisfies `xyx = xy`. -/
class IsGraphic (M : Type*) [Mul M] : Prop where
  mul_mul_self : ∀ x y : M, x * y * x = x * y

export IsGraphic (mul_mul_self)

section Basic

variable {M : Type*} [Monoid M]

/-- The right action of `a * b` is that of `a`, then that of `b`. -/
theorem act_mul {X : Type*} [MulAction Mᵐᵒᵖ X] (x : X) (a b : M) : x <• (a * b) = x <• a <• b := by
  rw [MulOpposite.op_mul, mul_smul]

/-- §II: every element of a graphic monoid is idempotent. -/
theorem mul_self [IsGraphic M] (x : M) : x * x = x := by
  simpa using mul_mul_self x (1 : M)

/-- An element `c` is a constant when `c * x = c` for all `x`. -/
def IsConstant (c : M) : Prop := ∀ x, c * x = c

/-- A left ideal, `M * S ⊆ S`. -/
def IsLeftIdeal (S : Set M) : Prop := ∀ m s, s ∈ S → m * s ∈ S

/-- A right ideal, `S * M ⊆ S`. -/
def IsRightIdeal (S : Set M) : Prop := ∀ s m, s ∈ S → s * m ∈ S

/-- The principal left ideal `M a`. -/
def lp (a : M) : Set M := Set.range (· * a)

/-- The principal right ideal `a M`. -/
def rp (a : M) : Set M := Set.range (a * ·)

/-- The stabilizer of an element of an application. -/
def Stab {X : Type*} [MulAction Mᵐᵒᵖ X] (x : X) : Set M := {a | x <• a = x}

/-- The fixed points `X a` of `a`. -/
def fixed (X : Type*) [MulAction Mᵐᵒᵖ X] (a : M) : Set X := {x | x <• a = x}

variable [IsGraphic M]

/-- Proposition 1: the stabilizer of any element of any application is a saturated submonoid. -/
theorem stab_mul {X : Type*} [MulAction Mᵐᵒᵖ X] (x : X) (a b : M) :
    a * b ∈ Stab x ↔ a ∈ Stab x ∧ b ∈ Stab x := by
  show x <• (a * b) = x ↔ x <• a = x ∧ x <• b = x
  constructor
  · intro h
    have ha : x <• a = x :=
      calc x <• a = x <• (a * b) <• a := by rw [h]
        _ = x <• (a * b * a) := (act_mul _ _ _).symm
        _ = x := by rw [mul_mul_self, h]
    refine ⟨ha, ?_⟩
    calc x <• b = x <• a <• b := by rw [ha]
      _ = x := by rw [← act_mul, h]
  · rintro ⟨ha, hb⟩
    rw [act_mul, ha, hb]

/-- Proposition 2: the fixed points of `a` are a sub-application. -/
theorem fixed_act {X : Type*} [MulAction Mᵐᵒᵖ X] {a : M} {x : X} (hx : x ∈ fixed X a) (b : M) :
    x <• b ∈ fixed X a := by
  change x <• a = x at hx
  change x <• b <• a = x <• b
  calc x <• b <• a = x <• a <• b <• a := by rw [hx]
    _ = x <• (a * b * a) := by rw [act_mul, act_mul]
    _ = x <• (a * b) := by rw [mul_mul_self]
    _ = x <• a <• b := act_mul _ _ _
    _ = x <• b := by rw [hx]

/-- Proposition 3: `aM ⊆ Ma`. -/
theorem rp_subset_lp (a : M) : rp a ⊆ lp a := by
  rintro _ ⟨x, rfl⟩
  exact ⟨a * x, mul_mul_self a x⟩

/-- §II: every left ideal is a right ideal. -/
theorem IsLeftIdeal.isRightIdeal {S : Set M} (hS : IsLeftIdeal S) : IsRightIdeal S :=
  fun s m hs => by simpa [mul_mul_self] using hS (s * m) s hs

/-- §II: every left ideal is idempotent, `SS = S`. -/
theorem IsLeftIdeal.mul_self {S : Set M} (hS : IsLeftIdeal S) : S * S = S := by
  ext x
  refine ⟨fun ⟨s, hs, t, ht, e⟩ => e ▸ hS s t ht, fun hx => ⟨x, hx, x, hx, Graphic.mul_self x⟩⟩

end Basic

/-- §II: if every element is idempotent, `aM ⊆ Ma` implies the graphic identity. -/
theorem isGraphic_of_rp_subset_lp {M : Type*} [Monoid M] (idem : ∀ x : M, x * x = x)
    (h : ∀ a : M, rp a ⊆ lp a) : IsGraphic M where
  mul_mul_self a x := by
    obtain ⟨y, e⟩ := h a ⟨x, rfl⟩
    simp only at e
    rw [← e, mul_assoc, idem]

section Ideals

variable {M : Type*} [Monoid M] [IsGraphic M]

/-- §II: `a ∈ Mb` iff `a = ab`. -/
theorem mem_lp_iff {a b : M} : a ∈ lp b ↔ a = a * b :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mul_assoc, mul_self], fun e => ⟨a, e.symm⟩⟩

/-- Proposition 4: `Ma = ⋃ bᵢ M` iff every `bᵢ = bᵢ a` and every `x a = bᵢ x` for some `i`. -/
theorem lp_eq_iUnion_iff {ι : Type*} (a : M) (b : ι → M) :
    lp a = ⋃ i, rp (b i) ↔ (∀ i, b i = b i * a) ∧ ∀ x, ∃ i, x * a = b i * x := by
  constructor
  · intro h
    have hi : ∀ i, b i = b i * a := fun i =>
      mem_lp_iff.1 (h.superset (Set.mem_iUnion.2 ⟨i, 1, mul_one _⟩))
    refine ⟨hi, fun x => ?_⟩
    obtain ⟨i, y, e⟩ := Set.mem_iUnion.1 (h.subset (⟨x, rfl⟩ : x * a ∈ lp a))
    change b i * y = x * a at e
    have h1 : x * a = b i * (x * a) := by rw [← e, ← mul_assoc, mul_self]
    refine ⟨i, ?_⟩
    calc x * a = b i * (x * a) := h1
      _ = b i * a * (x * a) := by rw [← hi]
      _ = b i * (a * x * a) := by simp only [mul_assoc]
      _ = b i * (a * x) := by rw [mul_mul_self]
      _ = b i * a * x := by simp only [mul_assoc]
      _ = b i * x := by rw [← hi]
  · rintro ⟨hi, h2⟩
    ext m
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, e⟩ := h2 x
      exact Set.mem_iUnion.2 ⟨i, x, e.symm⟩
    · intro hm
      obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 hm
      refine mem_lp_iff.2 ?_
      change b i * z = b i * z * a
      calc b i * z = b i * a * z := by rw [← hi]
        _ = b i * (a * z * a) := by rw [mul_mul_self, mul_assoc]
        _ = b i * z * a := by rw [← mul_assoc, ← mul_assoc, ← hi]

/-- Proposition 4: one of the `bᵢ` is `a` itself. -/
theorem exists_eq_of_lp_eq_iUnion {ι : Type*} {a : M} {b : ι → M} (h : lp a = ⋃ i, rp (b i)) :
    ∃ i, b i = a := by
  obtain ⟨-, h2⟩ := (lp_eq_iUnion_iff a b).1 h
  obtain ⟨i, e⟩ := h2 1
  exact ⟨i, by simpa using e.symm⟩

/-- Proposition 5: elements are faithfully represented by principal right ideals. -/
theorem eq_of_rp_eq {a b : M} (h : rp a = rp b) : a = b := by
  obtain ⟨x, hx⟩ : a ∈ rp b := by rw [← h]; exact ⟨1, mul_one a⟩
  obtain ⟨y, hy⟩ : b ∈ rp a := by rw [h]; exact ⟨1, mul_one b⟩
  change b * x = a at hx
  change a * y = b at hy
  have ha : a = b * a := by rw [← hx, ← mul_assoc, mul_self]
  have hb : b = a * b := by rw [← hy, ← mul_assoc, mul_self]
  calc a = b * a := ha
    _ = b * a * b := (mul_mul_self b a).symm
    _ = b * b := by rw [mul_assoc, ← hb]
    _ = b := mul_self b

/-- §II: `Ma ⊆ Mb` iff `a = ab`. -/
theorem lp_subset_lp_iff {a b : M} : lp a ⊆ lp b ↔ a = a * b := by
  refine ⟨fun h => mem_lp_iff.1 (h ⟨1, one_mul a⟩), fun e => ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨y * a, by simp only; rw [mul_assoc, ← e]⟩

/-- The three-element monoid `Δ₁ = {1, ∂₀, ∂₁}` with two constants, `∂ᵢ ∂ⱼ = ∂ᵢ`. -/
inductive Delta1 | one | d0 | d1
  deriving DecidableEq

namespace Delta1

instance : Fintype Delta1 := ⟨{one, d0, d1}, fun x => by cases x <;> decide⟩

instance : One Delta1 := ⟨one⟩

instance : Mul Delta1 := ⟨fun x y => match x with | one => y | d0 => d0 | d1 => d1⟩

instance : Monoid Delta1 where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : IsGraphic Delta1 := ⟨by decide⟩

@[simp] theorem one_mul' (y : Delta1) : one * y = y := rfl
@[simp] theorem d0_mul (y : Delta1) : d0 * y = d0 := rfl
@[simp] theorem d1_mul (y : Delta1) : d1 * y = d1 := rfl
theorem one_eq : one = 1 := rfl

/-- The images `1, a, b` of `1, ∂₀, ∂₁`. -/
def toM {M : Type*} [One M] (a b : M) : Delta1 → M
  | one => 1
  | d0 => a
  | d1 => b

theorem card : Fintype.card Delta1 = 3 := rfl

theorem d0_isConstant : IsConstant d0 := fun _ => rfl

theorem d1_isConstant : IsConstant d1 := fun _ => rfl

end Delta1

/-- Proposition 6: `Ma = Mb` iff `a = ab` and `b = ba`, iff `Stab a = Stab b` in the right regular
representation, iff `a` and `b` are the images of `∂₀, ∂₁` under a homomorphism from `Δ₁`. -/
theorem lp_eq_lp_tfae (a b : M) :
    [lp a = lp b, a = a * b ∧ b = b * a, {x | a * x = a} = {x | b * x = b},
      ∃ f : Delta1 →* M, f .d0 = a ∧ f .d1 = b].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [subset_antisymm_iff, lp_subset_lp_iff, lp_subset_lp_iff]
  tfae_have 2 → 3 := by
    rintro ⟨hab, hba⟩
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h; rw [hba, mul_assoc, h, ← hba]
    · intro h; rw [hab, mul_assoc, h, ← hab]
  tfae_have 3 → 2 := by
    intro h
    refine ⟨?_, ?_⟩
    · have : b ∈ {x | a * x = a} := h ▸ (mul_self b : b * b = b)
      exact this.symm
    · have : a ∈ {x | b * x = b} := h.symm ▸ (mul_self a : a * a = a)
      exact this.symm
  tfae_have 2 → 4 := by
    rintro ⟨hab, hba⟩
    refine ⟨⟨⟨Delta1.toM a b, rfl⟩, ?_⟩, rfl, rfl⟩
    rintro (_ | _ | _) (_ | _ | _) <;>
      simp only [Delta1.one_mul', Delta1.d0_mul, Delta1.d1_mul, Delta1.toM, one_mul, mul_one,
        Graphic.mul_self] <;> assumption
  tfae_have 4 → 2 := by
    rintro ⟨f, rfl, rfl⟩
    exact ⟨by rw [← map_mul]; rfl, by rw [← map_mul]; rfl⟩
  tfae_finish

/-- Proposition 7: `Mab = Ma ∩ Mb` and `M1 = M`. -/
theorem lp_mul (a b : M) : lp (a * b) = lp a ∩ lp b := by
  ext x
  simp only [Set.mem_inter_iff, mem_lp_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · calc x = x * (a * b) := h
        _ = x * (a * b * a) := by rw [mul_mul_self]
        _ = x * (a * b) * a := by rw [mul_assoc x]
        _ = x * a := by rw [← h]
    · calc x = x * (a * b) := h
        _ = x * (a * b) * b := by simp only [mul_assoc, Graphic.mul_self]
        _ = x * b := by rw [← h]
  · rintro ⟨ha, hb⟩
    rw [← mul_assoc, ← ha, ← hb]

theorem lp_one : lp (1 : M) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, mul_one x⟩

/-- Proposition 7: hence `Mab = Mba`. -/
theorem lp_mul_comm (a b : M) : lp (a * b) = lp (b * a) := by
  rw [lp_mul, lp_mul, Set.inter_comm]

/-- §II (Kimura): every homomorphism to a commutative graphic monoid, i.e. a semilattice, factors
through `a ↦ Ma`, which by Proposition 7 sends products to intersections. -/
theorem map_eq_of_lp_eq {N : Type*} [CommMonoid N] [IsGraphic N] (f : M →* N) {a b : M}
    (h : lp a = lp b) : f a = f b := by
  obtain ⟨hab, hba⟩ := ((lp_eq_lp_tfae a b).out 1 2).1 h
  calc f a = f (a * b) := by rw [← hab]
    _ = f b * f a := by rw [map_mul, mul_comm]
    _ = f (b * a) := (map_mul f b a).symm
    _ = f b := by rw [← hba]

/-- §II: the action of `b` on a right ideal `A` of the truth-value application. -/
def colon (A : Set M) (b : M) : Set M := {x | b * x ∈ A}

/-- Proposition 8: the left ideals are a sub-application of the truth values. -/
theorem IsLeftIdeal.colon {S : Set M} (hS : IsLeftIdeal S) (a : M) : IsLeftIdeal (colon S a) :=
  fun c b hb => by
    change a * b ∈ S at hb
    change a * (c * b) ∈ S
    have e : a * (c * b) = a * c * (a * b) := by
      rw [← mul_assoc, ← mul_assoc, mul_mul_self]
    exact e ▸ hS _ _ hb

/-- §II: the characteristic map `φₐ` of the sub-application `X a`. -/
def phi {X : Type*} [MulAction Mᵐᵒᵖ X] (a : M) (x : X) : Set M := {b | x <• b <• a = x <• b}

/-- Proposition 9: `φₐ(x)` is a left ideal iff `x b a = x b` implies `x λ b a = x λ b`. -/
theorem phi_isLeftIdeal_iff {X : Type*} [MulAction Mᵐᵒᵖ X] (a : M) (x : X) :
    IsLeftIdeal (phi a x) ↔ ∀ b l : M, x <• b <• a = x <• b → x <• l <• b <• a = x <• l <• b := by
  simp only [IsLeftIdeal, phi, Set.mem_setOf_eq, act_mul]
  exact ⟨fun h b l hb => h l b hb, fun h l b hb => h b l hb⟩

/-- Proposition 10: in a monoid of constants and `1`, every `φₐ(x)` of the regular representation
is a left ideal. -/
theorem phi_isLeftIdeal_of_constants (hM : ∀ m : M, m = 1 ∨ IsConstant m) (a x : M) :
    IsLeftIdeal (phi a x) := by
  rw [phi_isLeftIdeal_iff]
  intro b l hb
  simp only [op_smul_eq_mul] at hb ⊢
  rcases hM b with rfl | hb'
  · rcases hM l with rfl | hl
    · simpa using hb
    · simp [mul_assoc, hl a]
  · rw [mul_assoc (x * l), hb' a]

/-- A product that absorbs `y` absorbs it after any `z`. -/
theorem absorb {N : Type*} [Monoid N] [IsGraphic N] {Q y : N}
    (h : Q * y = Q) (z : N) : Q * z * y = Q * z :=
  calc Q * z * y = Q * y * z * y := by rw [h]
    _ = Q * (y * z * y) := by simp only [mul_assoc]
    _ = Q * (y * z) := by rw [mul_mul_self]
    _ = Q * z := by rw [← mul_assoc, h]

/-- The product of a list absorbs on the right any of its factors. -/
theorem prod_mul_mem {N : Type*} [Monoid N] [IsGraphic N] {l : List N} {x : N} (hx : x ∈ l) :
    l.prod * x = l.prod := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact mul_mul_self _ _
    · rw [mul_assoc, ih h]

/-- Proposition 11: a finite graphic monoid has a constant, the product of all its elements. -/
theorem exists_isConstant [Fintype M] : ∃ c : M, IsConstant c :=
  ⟨Finset.univ.toList.prod, fun x => prod_mul_mem (Finset.mem_toList.2 (Finset.mem_univ x))⟩

/-- Proposition 12: if `c` is a constant, so is `a c`. -/
theorem IsConstant.mul_left {c : M} (hc : IsConstant c) (a : M) : IsConstant (a * c) :=
  fun x => by rw [mul_assoc, hc]

/-- Proposition 12: every non-empty left ideal contains every constant. -/
theorem IsConstant.mem {c : M} (hc : IsConstant c) {S : Set M} (hS : IsLeftIdeal S)
    (hne : S.Nonempty) : c ∈ S := by
  obtain ⟨s, hs⟩ := hne
  simpa [hc s] using hS c s hs

/-- Proposition 12: a unique constant `o` satisfies `a o = o`. -/
theorem IsConstant.mul_eq_of_unique {o : M} (ho : IsConstant o) (h : ∀ c, IsConstant c → c = o)
    (a : M) : a * o = o :=
  h _ (ho.mul_left a)

/-- Proposition 13: the left ideals are linearly ordered iff `a = ab` or `b = ba` for all `a, b`. -/
theorem leftIdeals_linear_iff :
    (∀ S T : Set M, IsLeftIdeal S → IsLeftIdeal T → S ⊆ T ∨ T ⊆ S) ↔
      ∀ a b : M, a = a * b ∨ b = b * a := by
  constructor
  · intro h a b
    have hl : ∀ c : M, IsLeftIdeal (lp c) := fun c m _ ⟨y, e⟩ =>
      ⟨m * y, by subst e; exact mul_assoc m y c⟩
    rcases h _ _ (hl a) (hl b) with h | h
    · exact Or.inl (lp_subset_lp_iff.1 h)
    · exact Or.inr (lp_subset_lp_iff.1 h)
  · intro h S T hS hT
    by_contra hc
    simp only [not_or, Set.not_subset] at hc
    obtain ⟨⟨s, hs, hsT⟩, ⟨t, ht, htS⟩⟩ := hc
    rcases h s t with e | e
    · exact hsT (by rw [e]; exact hT s t ht)
    · exact htS (by rw [e]; exact hS t s hs)

/-- Proposition 14, in the retracts of a graphic `M`: a split epimorphism from the retract of `a` to
that of `b`, i.e. `p ∈ bMa` and `s ∈ aMb` with `ps = b`, exists iff `Mb ⊆ Ma`. -/
theorem exists_split_iff (a b : M) :
    (∃ p s : M, b * p * a = p ∧ a * s * b = s ∧ p * s = b) ↔ lp b ⊆ lp a := by
  rw [lp_subset_lp_iff]
  constructor
  · rintro ⟨p, s, hp, hs, e⟩
    have as : a * s = s := by rw [← hs, ← mul_assoc, ← mul_assoc, Graphic.mul_self]
    calc b = p * s := e.symm
      _ = p * (a * s) := by rw [as]
      _ = p * (a * s * a) := by rw [mul_mul_self]
      _ = p * (a * s) * a := by simp only [mul_assoc]
      _ = b * a := by rw [as, e]
  · intro e
    refine ⟨b, a * b, ?_, ?_, ?_⟩
    · rw [Graphic.mul_self, ← e]
    · rw [← mul_assoc, Graphic.mul_self, mul_assoc, Graphic.mul_self]
    · rw [← mul_assoc, ← e, Graphic.mul_self]

end Ideals

/-! ### The free graphic monoid -/

/-- §I: the free graphic monoid on `α`, the lists without repetitions. -/
@[ext]
structure FreeGraphic (α : Type u) where
  /-- The word. -/
  val : List α
  nodup : val.Nodup

namespace FreeGraphic

variable {α : Type u} [DecidableEq α] {n : ℕ}

/-- The product of words: concatenate, and cancel second occurrences. -/
def mulList (l m : List α) : List α := l ++ m.filter (fun x => x ∉ l)

theorem mem_mulList {l m : List α} {x : α} : x ∈ mulList l m ↔ x ∈ l ∨ x ∈ m := by
  simp only [mulList, List.mem_append, List.mem_filter, decide_eq_true_eq]; tauto

theorem nodup_mulList {l m : List α} (hl : l.Nodup) (hm : m.Nodup) : (mulList l m).Nodup := by
  rw [mulList, List.nodup_append]
  refine ⟨hl, hm.filter _, fun a ha b hb => ?_⟩
  rintro rfl
  simp only [List.mem_filter, decide_eq_true_eq] at hb
  exact hb.2 ha

theorem mulList_assoc (l m n : List α) : mulList (mulList l m) n = mulList l (mulList m n) := by
  simp only [mulList, List.filter_append, List.append_assoc, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro x _
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases h1 : x ∈ l <;> by_cases h2 : x ∈ m <;> simp [h1, h2]

/-- The product concatenates and cancels second occurrences. -/
instance : Mul (FreeGraphic α) := ⟨fun l m => ⟨mulList l.1 m.1, nodup_mulList l.2 m.2⟩⟩

instance : One (FreeGraphic α) := ⟨⟨[], List.nodup_nil⟩⟩

theorem mul_val (l m : FreeGraphic α) : (l * m).1 = mulList l.1 m.1 := rfl

theorem one_val : (1 : FreeGraphic α).1 = [] := rfl

instance : Monoid (FreeGraphic α) where
  mul_assoc l m n := FreeGraphic.ext (mulList_assoc l.1 m.1 n.1)
  one_mul l := FreeGraphic.ext (by simp [mul_val, one_val, mulList])
  mul_one l := FreeGraphic.ext (by simp [mul_val, one_val, mulList])

instance : IsGraphic (FreeGraphic α) := ⟨fun l m => FreeGraphic.ext (by
  rw [mul_val, mul_val]
  conv_rhs => rw [← List.append_nil (mulList l.1 m.1)]
  rw [mulList, List.filter_eq_nil_iff.2]
  intro x hx
  simp [mem_mulList, hx])⟩

/-- The words are the lists without repetition. -/
def equivNodup : FreeGraphic α ≃ {l : List α // l.Nodup} :=
  ⟨fun w => ⟨w.1, w.2⟩, fun l => ⟨l.1, l.2⟩, fun _ => rfl, fun _ => rfl⟩

instance [Fintype α] : Fintype (FreeGraphic α) := Fintype.ofEquiv _ equivNodup.symm

instance : DecidableEq (FreeGraphic α) := fun l m =>
  decidable_of_iff (l.1 = m.1) FreeGraphic.ext_iff.symm

/-- A generator, the one-letter word. -/
def of (a : α) : FreeGraphic α := ⟨[a], List.nodup_singleton a⟩

theorem prod_filter {N : Type*} [Monoid N] [IsGraphic N] (f : α → N) (l m : List α) (Q : N)
    (hQ : ∀ x ∈ l, Q * f x = Q) :
    Q * ((m.filter (fun x => x ∉ l)).map f).prod = Q * (m.map f).prod := by
  induction m generalizing Q with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a ∈ l
    · rw [List.filter_cons_of_neg (by simpa using ha), ih Q hQ, List.map_cons, List.prod_cons,
        ← mul_assoc, hQ a ha]
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
        ih (Q * f a) (fun x hx => absorb (hQ x hx) _)]

/-- The homomorphism a map to a graphic monoid extends to: a word goes to the product of the
images of its letters. -/
def lift {N : Type*} [Monoid N] [IsGraphic N] (f : α → N) : FreeGraphic α →* N where
  toFun w := (w.1.map f).prod
  map_one' := rfl
  map_mul' x y := by
    change ((mulList x.1 y.1).map f).prod = _
    rw [mulList, List.map_append, List.prod_append,
      prod_filter f x.1 y.1 _ fun a ha => prod_mul_mem (List.mem_map_of_mem ha)]

/-- §I: the lists without repetitions are the free graphic monoid. -/
theorem lift_of {N : Type*} [Monoid N] [IsGraphic N] (f : α → N) (a : α) : lift f (of a) = f a := by
  change ([a].map f).prod = f a
  simp

theorem of_mul {a : α} {l : List α} (h : (a :: l).Nodup) :
    (⟨a :: l, h⟩ : FreeGraphic α) = of a * ⟨l, h.of_cons⟩ := FreeGraphic.ext (by
  rw [mul_val]
  simp only [of, mulList, List.singleton_append, List.mem_singleton]
  rw [List.filter_eq_self.2]
  have ha : a ∉ l := (List.nodup_cons.1 h).1
  intro x hx
  have : x ≠ a := fun e => ha (e ▸ hx)
  simpa using this)

theorem hom_ext {N : Type*} [Monoid N] {g h : FreeGraphic α →* N} (e : ∀ a, g (of a) = h (of a)) :
    g = h := by
  ext ⟨l, hl⟩
  induction l with
  | nil => exact (map_one g).trans (map_one h).symm
  | cons a t ih => rw [of_mul hl, map_mul, map_mul, e, ih]

/-- The words of length `k` on `n` letters are the injections of `k` into `n`. -/
def equivEmbedding (n k : ℕ) : {w : FreeGraphic (Fin n) // w.1.length = k} ≃ (Fin k ↪ Fin n) where
  toFun w := ⟨fun i => w.1.1.get (i.cast w.2.symm),
    (List.nodup_iff_injective_get.1 w.1.2).comp (Fin.cast_injective _)⟩
  invFun e := ⟨⟨List.ofFn e, List.nodup_ofFn.2 e.injective⟩, List.length_ofFn⟩
  left_inv w := Subtype.ext (FreeGraphic.ext (List.ext_get (by simp [w.2]) (by simp)))
  right_inv e := by ext i; simp

theorem card_length (n k : ℕ) :
    Fintype.card {w : FreeGraphic (Fin n) // w.1.length = k} = n.descFactorial k := by
  rw [Fintype.card_congr (equivEmbedding n k), Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin]

theorem length_le (w : FreeGraphic (Fin n)) : w.1.length ≤ n := by
  simpa using w.2.length_le_card

/-- §I: the free graphic monoid on `n` letters has `n! ∑ᵢ 1/i!` elements, i.e. `∑ₖ n!/(n-k)!`, the
number of words without repetitions. -/
theorem card (n : ℕ) :
    Fintype.card (FreeGraphic (Fin n)) = ∑ k ∈ Finset.range (n + 1), n.descFactorial k := by
  let len : FreeGraphic (Fin n) → Fin (n + 1) := fun w =>
    ⟨w.1.length, Nat.lt_succ_of_le (length_le w)⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv len).symm, Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← card_length]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => Fin.ext_iff)

theorem isConstant_iff (c : FreeGraphic (Fin n)) : IsConstant c ↔ c.1.length = n := by
  have all : IsConstant c ↔ ∀ a, a ∈ c.1 := by
    constructor
    · intro h a
      by_contra ha
      have := congrArg (fun w : FreeGraphic (Fin n) => w.1.length) (h (of a))
      simp [mul_val, mulList, of, ha] at this
    · intro h x
      apply FreeGraphic.ext
      rw [mul_val, mulList, List.filter_eq_nil_iff.2 (fun a _ => by simp [h a]), List.append_nil]
  have univ : c.1.toFinset.card = n ↔ c.1.toFinset = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  rw [all, ← List.toFinset_card_of_nodup c.2, univ, Finset.eq_univ_iff_forall]
  simp

/-- §III: the free graphic monoid on `n` generators has `n!` constants, its words of maximal
length. -/
theorem card_constants (n : ℕ) :
    Nat.card {c : FreeGraphic (Fin n) // IsConstant c} = n.factorial := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight isConstant_iff), Nat.card_eq_fintype_card,
    card_length, Nat.descFactorial_self]

/-- §I (Schützenberger): a finitely generated graphic monoid is finite. -/
theorem _root_.DisCoLean.Lawvere.Graphic.finite_of_fg {M : Type*} [Monoid M] [IsGraphic M]
    (S : Finset M) (hS : Submonoid.closure (S : Set M) = ⊤) : Finite M := by
  classical
  let F := lift (α := S) (fun s => (s : M))
  have hle : Submonoid.closure (S : Set M) ≤ MonoidHom.mrange F :=
    Submonoid.closure_le.2 fun s hs => ⟨of ⟨s, hs⟩, lift_of _ _⟩
  exact Finite.of_surjective F fun m => hle (hS ▸ Submonoid.mem_top m)

/-- A connected sub-application of the right regular representation: non-empty, and any two of its
elements are joined by a zigzag of right multiplications that stays inside it. -/
def _root_.DisCoLean.Lawvere.Graphic.IsConnected {M : Type*} [Monoid M] (S : Set M) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.EqvGen (fun u v => u ∈ S ∧ v ∈ S ∧ ∃ m, v = u * m) x y

/-- Proposition 18: on two or more generators, `M ∖ {1}` is not connected, the step of its proof
that gives `dim M = 1`. -/
theorem not_isConnected (a b : α) (hab : a ≠ b) : ¬ IsConnected {x : FreeGraphic α | x ≠ 1} := by
  rintro ⟨-, h⟩
  have head : ∀ x y, Relation.EqvGen
      (fun u v => u ∈ {x : FreeGraphic α | x ≠ 1} ∧ v ∈ {x : FreeGraphic α | x ≠ 1} ∧
        ∃ m, v = u * m)
      x y → x.1.head? = y.1.head? := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      obtain ⟨hu, -, m, rfl⟩ := huv
      have : u.1 ≠ [] := fun e => hu (FreeGraphic.ext e)
      rw [mul_val, mulList, List.head?_append_of_ne_nil _ this]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have ne : ∀ c : α, of c ∈ {x : FreeGraphic α | x ≠ 1} := fun c e =>
    List.cons_ne_nil c [] (congrArg FreeGraphic.val e)
  exact hab (Option.some.inj (head _ _ (h _ (ne a) _ (ne b))))

end FreeGraphic

/-- §III: `Δ₁ × Δ₁` is a graphic monoid of nine elements. -/
instance {M N : Type*} [Monoid M] [Monoid N] [IsGraphic M] [IsGraphic N] : IsGraphic (M × N) :=
  ⟨fun x y => Prod.ext (mul_mul_self x.1 y.1) (mul_mul_self x.2 y.2)⟩

theorem Delta1.card_sq : Fintype.card (Delta1 × Delta1) = 9 := rfl

/-- §III: in `Δ₁ × Δ₁`, `xᵢ yⱼ = yⱼ xᵢ` for `xᵢ = (∂ᵢ, 1)` and `yⱼ = (1, ∂ⱼ)`. -/
theorem Delta1.sq_comm (i j : Delta1) (hi : i ≠ 1) (hj : j ≠ 1) :
    ((i, 1) : Delta1 × Delta1) * (1, j) = (1, j) * (i, 1) := by
  revert i j; decide

/-- §III: adjoining a new identity to a graphic monoid gives a graphic monoid. The paper adjoins it
to a monoid; for a graphic semigroup that is not idempotent, such as `x y = 0`, it would fail. -/
instance {S : Type*} [Monoid S] [IsGraphic S] : IsGraphic (WithOne S) := ⟨fun x y => by
  induction x using WithOne.cases_on <;> induction y using WithOne.cases_on <;>
    simp [← WithOne.coe_mul, Graphic.mul_self, mul_mul_self]⟩

/-- Proposition 15: the free graphic monoid on two generators embeds in `(Δ₁ × Δ₁) × Δ₁`, by
`a ↦ (f, ∂₀)` and `b ↦ (s, ∂₁)` for `f = (∂₀, 1)` and `s = (1, ∂₀)`, which satisfy
`s ≠ fs = sf ≠ f`. -/
def freeGraphicTwo : FreeGraphic (Fin 2) →* (Delta1 × Delta1) × Delta1 :=
  FreeGraphic.lift ![((.d0, 1), .d0), ((1, .d0), .d1)]

/-- The five words on two letters. -/
theorem FreeGraphic.two_cases (w : FreeGraphic (Fin 2)) :
    w.1 = [] ∨ w.1 = [0] ∨ w.1 = [1] ∨ w.1 = [0, 1] ∨ w.1 = [1, 0] := by
  obtain ⟨l, hl⟩ := w
  change l = [] ∨ l = [0] ∨ l = [1] ∨ l = [0, 1] ∨ l = [1, 0]
  match l, hl with
  | [], _ => simp
  | [a], _ => revert a; decide
  | [a, b], hl =>
    have : a ≠ b := by simpa using hl
    revert this; revert a b; decide
  | a :: b :: c :: t, hl =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    obtain ⟨⟨h1, h2, -⟩, ⟨h3, -⟩, -⟩ := hl
    revert h1 h2 h3; revert a b c; decide

theorem freeGraphicTwo_injective : Function.Injective freeGraphicTwo := by
  intro x y h
  have hv : ∀ w : FreeGraphic (Fin 2), freeGraphicTwo w =
      (w.1.map ![((.d0, 1), .d0), ((1, .d0), .d1)]).prod := fun _ => rfl
  rw [hv, hv] at h
  apply FreeGraphic.ext
  rcases FreeGraphic.two_cases x with hx | hx | hx | hx | hx <;>
  rcases FreeGraphic.two_cases y with hy | hy | hy | hy | hy <;>
  rw [hx, hy] at h ⊢ <;> revert h <;> decide

/-! ### Reflexive graphs are the applications of `Δ₁` -/

/-- A reflexive directed graph. -/
structure ReflGraph where
  V : Type u
  E : Type u
  src : E → V
  tgt : E → V
  refl : V → E
  src_refl : ∀ v, src (refl v) = v
  tgt_refl : ∀ v, tgt (refl v) = v

/-- §I: an application of `Δ₁` is a reflexive graph: its points are the elements fixed by `∂₀`,
and `x ∂₀`, `x ∂₁` begin and end the edge `x`. -/
def ReflGraph.ofAction (X : Type u) [MulAction Delta1ᵐᵒᵖ X] : ReflGraph where
  V := fixed X Delta1.d0
  E := X
  src x := ⟨x <• Delta1.d0, by simp [fixed, ← act_mul]⟩
  tgt x := ⟨x <• Delta1.d1, by simp [fixed, ← act_mul]⟩
  refl v := v.1
  src_refl v := Subtype.ext v.2
  tgt_refl v := Subtype.ext (by
    have hv : v.1 <• Delta1.d0 = v.1 := v.2
    show v.1 <• Delta1.d1 = v.1
    calc v.1 <• Delta1.d1 = v.1 <• Delta1.d0 <• Delta1.d1 := by rw [hv]
      _ = v.1 <• (Delta1.d0 * Delta1.d1) := (act_mul _ _ _).symm
      _ = v.1 := hv)

/-- §I: a reflexive graph is an application of `Δ₁` on its edges. -/
def ReflGraph.act (G : ReflGraph) : G.E → Delta1 → G.E
  | e, .one => e
  | e, .d0 => G.refl (G.src e)
  | e, .d1 => G.refl (G.tgt e)

theorem ReflGraph.act_one (G : ReflGraph) (e : G.E) : G.act e 1 = e := rfl

theorem ReflGraph.act_mul (G : ReflGraph) (e : G.E) (a b : Delta1) :
    G.act e (a * b) = G.act (G.act e a) b := by
  cases a <;> cases b <;> simp [act, G.src_refl, G.tgt_refl]

/-- §I: an application of `Δ₁` is recovered from its reflexive graph. -/
theorem ReflGraph.act_ofAction (X : Type u) [MulAction Delta1ᵐᵒᵖ X] (x : X) (a : Delta1) :
    (ReflGraph.ofAction X).act x a = x <• a := by
  cases a
  · exact (one_smul _ x).symm
  · rfl
  · rfl

/-- §I: a reflexive graph is recovered from its application: the points of the latter are the
loops `refl v`, in bijection with the points of the graph, compatibly with `src`, `tgt` and
`refl`. -/
theorem ReflGraph.points_act (G : ReflGraph) :
    ∃ φ : G.V ≃ {e : G.E // G.act e .d0 = e},
      (∀ v, (φ v).1 = G.refl v) ∧ (∀ e, (φ (G.src e)).1 = G.act e .d0) ∧
        ∀ e, (φ (G.tgt e)).1 = G.act e .d1 :=
  ⟨⟨fun v => ⟨G.refl v, by simp [act, G.src_refl]⟩, fun e => G.src e.1,
    fun v => G.src_refl v, fun e => Subtype.ext e.2⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### The generic 2-graph -/

/-- §III: the five-element graphic monoid of the generic 2-graph: `𝒟ᵢ` are the domain and codomain
categories, `Dᵢ` the domain and codomain functors, with `𝒟ᵢ 𝒟ⱼ = 𝒟ᵢ`, `Dᵢ Dⱼ = Dᵢ`, `Dᵢ 𝒟ⱼ = 𝒟ⱼ`
and `𝒟ᵢ Dⱼ = 𝒟ᵢ`. -/
inductive TwoGraph | one | cat0 | cat1 | fun0 | fun1
  deriving DecidableEq

namespace TwoGraph

instance : Fintype TwoGraph :=
  ⟨{one, cat0, cat1, fun0, fun1}, fun x => by cases x <;> decide⟩

instance : One TwoGraph := ⟨one⟩

instance : Mul TwoGraph := ⟨fun x y => match x, y with
  | one, y => y
  | cat0, _ => cat0
  | cat1, _ => cat1
  | fun0, one => fun0
  | fun0, cat0 => cat0
  | fun0, cat1 => cat1
  | fun0, _ => fun0
  | fun1, one => fun1
  | fun1, cat0 => cat0
  | fun1, cat1 => cat1
  | fun1, _ => fun1⟩

instance : Monoid TwoGraph where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : IsGraphic TwoGraph := ⟨by decide⟩

/-- §III: the left ideals of the generic 2-graph are linearly ordered, `-∞ < 0 < 1 < 2`. -/
theorem leftIdeals (S : TwoGraph → Bool) :
    (∀ m s, S s → S (m * s)) ↔ S = (fun _ => false) ∨ S = (fun x => x = cat0 ∨ x = cat1) ∨
      S = (fun x => x ≠ one) ∨ S = (fun _ => true) := by
  revert S; decide

end TwoGraph


/-! ### The Hegelian taco -/

/-- §IV, Proposition 19: the eight endofunctors of the taco, `0` and `1` the constant functors at
the initial and terminal objects, `ℓ = non 𝒞`, `q = L r`, `r = pure 𝒞`, `L = non ℬ`, `R = pure ℬ`
and the identity `1_𝒜`, here `bot`, `top`, `l`, `q`, `r`, `L`, `R` and `id`. -/
inductive Taco | bot | top | l | q | r | L | R | id
  deriving DecidableEq

namespace Taco

instance : Fintype Taco :=
  ⟨{bot, top, l, q, r, L, R, id}, fun x => by cases x <;> decide⟩

/-- The multiplication table of the taco: `x * y` is the composite `x ∘ y`, the functor `y` first.
`0` and `1` are constants, every other functor preserves them, `ℓ, q, r` are constant on the rest,
and `L ℓ = R ℓ = ℓ`, `L q = L r = q`, `R q = R r = r`, `L R = L`, `R L = R`. -/
def mul : Taco → Taco → Taco
  | id, y => y
  | x, id => x
  | bot, _ => bot
  | top, _ => top
  | _, bot => bot
  | _, top => top
  | l, _ => l
  | q, _ => q
  | r, _ => r
  | L, l => l
  | L, q => q
  | L, r => q
  | L, L => L
  | L, R => L
  | R, l => l
  | R, q => r
  | R, r => r
  | R, L => R
  | R, R => R

instance : One Taco := ⟨id⟩

instance : Mul Taco := ⟨mul⟩

instance : Monoid Taco where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Proposition 19: the taco is a graphic monoid of eight elements. -/
instance : IsGraphic Taco := ⟨by decide⟩

theorem card : Fintype.card Taco = 8 := rfl

/-- The table is that of the composition of monotone maps on the chain `⊥ < 0 < 1 < 2 < ⊤`, the
images of the categories `∅ < ℓ𝒜 < q𝒜 < r𝒜 < 1`. -/
def toFun : Taco → Fin 5 → Fin 5
  | bot => fun _ => 0
  | top => fun _ => 4
  | l => fun i => if i = 0 then 0 else if i = 4 then 4 else 1
  | q => fun i => if i = 0 then 0 else if i = 4 then 4 else 2
  | r => fun i => if i = 0 then 0 else if i = 4 then 4 else 3
  | L => fun i => if i = 3 then 2 else i
  | R => fun i => if i = 2 then 3 else i
  | id => fun i => i

theorem toFun_mul (x y : Taco) : toFun (x * y) = toFun x ∘ toFun y := by
  revert x y; decide

theorem toFun_injective : Function.Injective toFun := by
  intro x y h; revert x y; decide

theorem toFun_monotone (x : Taco) (i j : Fin 5) (h : i ≤ j) : toFun x i ≤ toFun x j := by
  revert x i j; decide

set_option maxRecDepth 20000 in
/-- Proposition 19: the five left ideals `∅ ⊂ {0, 1} ⊂ [ℓ, q, r] ⊂ [L, R] ⊂ [1_𝒜]`. -/
theorem leftIdeals (S : Taco → Bool) :
    (∀ m s, S s → S (m * s)) ↔ S = (fun _ => false) ∨ S = (fun x => x = bot ∨ x = top) ∨
      S = (fun x => x ≠ L ∧ x ≠ R ∧ x ≠ id) ∨ S = (fun x => x ≠ id) ∨ S = (fun _ => true) := by
  revert S; decide

/-- Proposition 19: the left ideal `[ℓ, q, r]` is principal, generated by `ℓ`. -/
theorem lp_l : lp l = {x | x ≠ L ∧ x ≠ R ∧ x ≠ id} := by
  ext x; change (∃ y, y * l = x) ↔ _; revert x; decide

/-- Proposition 19: `[ℓ, q, r]` is connected as an application, by the right actions of `0` and
`1`: `ℓ 0 = q 0 = r 0 = 0` and `ℓ 1 = 1`. -/
theorem lp_l_isConnected : IsConnected (lp l) := by
  rw [lp_l]
  let S : Set Taco := {x | x ≠ L ∧ x ≠ R ∧ x ≠ id}
  have step : ∀ x m, x ∈ S → x * m ∈ S →
      Relation.EqvGen (fun u v => u ∈ S ∧ v ∈ S ∧ ∃ m, v = u * m) x (x * m) :=
    fun x m hx hxm => .rel _ _ ⟨hx, hxm, m, rfl⟩
  have toBot : ∀ x ∈ S, Relation.EqvGen (fun u v => u ∈ S ∧ v ∈ S ∧ ∃ m, v = u * m) x bot := by
    intro x hx
    cases x
    · exact .refl _
    · exact .trans _ _ _ (.symm _ _ (step l top (by decide) (by decide)))
        (step l bot (by decide) (by decide))
    · exact step l bot (by decide) (by decide)
    · exact step q bot (by decide) (by decide)
    · exact step r bot (by decide) (by decide)
    all_goals exact absurd hx (by decide)
  exact ⟨⟨l, by decide⟩, fun x hx y hy => .trans _ _ _ (toBot x hx) (.symm _ _ (toBot y hy))⟩

set_option maxRecDepth 20000 in
/-- Proposition 20: the slice without `0` and `1` acts on the middle `{ℓ, q, r} = {0, 1, 2}` of the
chain by the monotone maps of `Fin 3` other than `001, 002, 112, 122`, and on each of them by
exactly one element of the slice. -/
theorem slice (f : Fin 3 → Fin 3) :
    ((∀ i j, i ≤ j → f i ≤ f j) ∧ f ≠ ![0, 0, 1] ∧ f ≠ ![0, 0, 2] ∧ f ≠ ![1, 1, 2] ∧
      f ≠ ![1, 2, 2]) ↔
      ∃ x : Taco, x ≠ bot ∧ x ≠ top ∧
      ∀ i : Fin 3, toFun x i.succ.castSucc = (f i).succ.castSucc := by
  revert f; decide

/-- Proposition 20: an element of the slice is determined by its action on the middle. -/
theorem slice_injective (x y : Taco) (hx : x ≠ bot ∧ x ≠ top) (hy : y ≠ bot ∧ y ≠ top)
    (h : ∀ i : Fin 3, toFun x i.succ.castSucc = toFun y i.succ.castSucc) : x = y := by
  revert x y; decide

end Taco

/-! ### Graphic categories -/

open CategoryTheory

/-- §I: a graphic category, each of whose endomorphism monoids is graphic. With the composition of
`End`, `f * g = g ≫ f`, the identity `xyx = xy` reads `x ≫ y ≫ x = y ≫ x`. -/
def IsGraphicCat (C : Type u) [Category.{v} C] : Prop :=
  ∀ (X : C) (f g : X ⟶ X), f ≫ g ≫ f = g ≫ f

theorem isGraphicCat_iff (C : Type u) [Category.{v} C] :
    IsGraphicCat C ↔ ∀ X : C, IsGraphic (End X) := by
  refine ⟨fun h X => ⟨fun x y => End.ext (by simpa using h X x.asHom y.asHom)⟩, fun h X f g => ?_⟩
  simpa using congrArg End.asHom ((h X).mul_mul_self (End.of f) (End.of g))

/-- §I: the retracts of the objects of a graphic, its Karoubi envelope, form a graphic. -/
theorem IsGraphicCat.karoubi {C : Type u} [Category.{v} C] (h : IsGraphicCat C) :
    IsGraphicCat (Idempotents.Karoubi C) := fun P f g => by
  ext
  simp [h P.X f.f g.f]

/-- §I: the category of elements `G/X` of an application `X` of a graphic is a graphic. -/
theorem IsGraphicCat.elements {C : Type u} [Category.{v} C] (h : IsGraphicCat C)
    (X : Cᵒᵖ ⥤ Type v) : IsGraphicCat (CostructuredArrow yoneda X) := fun A f g => by
  ext
  simp [h A.left f.left g.left]

/-- Proposition 14 (Schanuel): if the endomorphisms of `A` are graphic, there is at most one split
epimorphism from `A` to any `B`. -/
theorem split_epi_unique {C : Type u} [Category.{v} C] {A B : C}
    (hA : ∀ f g : A ⟶ A, f ≫ g ≫ f = g ≫ f) (p q : A ⟶ B) [IsSplitEpi p] [IsSplitEpi q] :
    p = q := by
  have h := hA (p ≫ section_ q) (q ≫ section_ p)
  simp only [Category.assoc, IsSplitEpi.id_assoc] at h
  exact (cancel_mono (section_ q)).1 h

end DisCoLean.Lawvere.Graphic
