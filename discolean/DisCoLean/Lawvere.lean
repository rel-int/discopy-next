import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.Topology.Bases
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Order

/-! # Lawvere's diagonal argument

The definitions and theorems of F. William Lawvere, *Diagonal arguments and cartesian closed
categories* (1969, [TAC Reprints 15](http://www.tac.mta.ca/tac/reprints/articles/15/tr15abs.html)),
sections 1 to 3, with the numbers of the paper. A point of an object is a morphism from the unit.
Mathlib has the theorem for types and functions, `Function.exists_fixed_point_of_surjective`.

Remark 2.1 (the Yoneda embedding preserves exponentials) and Proposition 2.3 (natural operators)
are not here: the paper itself says that Theorem 2.2 has a direct proof, which is the one below.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

namespace DisCoLean.Lawvere

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {A X Y Z Ω : C}

/-- Every point of `Z` is the image of a point of `X`. -/
def PointSurjective (g : X ⟶ Z) : Prop :=
  ∀ z : 𝟙_ C ⟶ Z, ∃ x : 𝟙_ C ⟶ X, x ≫ g = z

/-- Every `f : A ⟶ Y` is given on points by a point of `X`: the hypothesis (a) of Theorem 2.2,
which needs no exponential. -/
def Represents (g : A ⊗ X ⟶ Y) : Prop :=
  ∀ f : A ⟶ Y, ∃ x : 𝟙_ C ⟶ X, ∀ a : 𝟙_ C ⟶ A, lift a x ≫ g = a ≫ f

/-- Every endomorphism of `Y` fixes a point. -/
def FixedPointProperty (Y : C) : Prop :=
  ∀ t : Y ⟶ Y, ∃ y : 𝟙_ C ⟶ Y, y ≫ t = y

theorem Represents.fixedPointProperty {g : A ⊗ A ⟶ Y} (hg : Represents g) :
    FixedPointProperty Y := fun t => by
  obtain ⟨x, hx⟩ := hg (lift (𝟙 A) (𝟙 A) ≫ g ≫ t)
  refine ⟨lift x x ≫ g, ?_⟩
  simpa [comp_lift_assoc] using (hx x).symm

section Closed

variable [Closed A]

/-- The value of a map into the exponential on a point is that of `f`, for every point. -/
def WeaklyPointSurjective (g : X ⟶ (ihom A).obj Y) : Prop :=
  ∀ f : A ⟶ Y, ∃ x : 𝟙_ C ⟶ X, ∀ a : 𝟙_ C ⟶ A, lift a (x ≫ g) ≫ (ihom.ev A).app Y = a ≫ f

theorem weaklyPointSurjective_iff (g : X ⟶ (ihom A).obj Y) :
    WeaklyPointSurjective g ↔ Represents (MonoidalClosed.uncurry g) := by
  simp [WeaklyPointSurjective, Represents, MonoidalClosed.uncurry_eq]

theorem PointSurjective.weakly {g : X ⟶ (ihom A).obj Y} (hg : PointSurjective g) :
    WeaklyPointSurjective g := fun f => by
  obtain ⟨x, hx⟩ := hg (MonoidalClosed.curry (fst A (𝟙_ C) ≫ f))
  refine ⟨x, fun a => ?_⟩
  have : lift a (𝟙 (𝟙_ C)) ≫ A ◁ MonoidalClosed.curry (fst A (𝟙_ C) ≫ f) =
      lift a (MonoidalClosed.curry (fst A (𝟙_ C) ≫ f)) := by simp
  rw [hx, ← this, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  simp

end Closed

/-! Section 3: a theory as the category of its formulas, with an object `A` of terms and an
object `Ω`, written 2 in the paper, of formulas up to provable equivalence. -/

/-- A negation that fixes no sentence: the consequence of consistency that the paper uses, stated in
the category. It does not define consistency of a theory. -/
def Consistent (Ω : C) : Prop :=
  ∃ neg : Ω ⟶ Ω, ∀ φ : 𝟙_ C ⟶ Ω, φ ≫ neg ≠ φ

/-- A formula says of a constant `a` and the number of `φ` what `φ` says of `a`. -/
def SatisfactionDefinable (A Ω : C) : Prop :=
  ∃ sat : A ⊗ A ⟶ Ω, Represents sat

/-- Condition 1: a term sends `a` and the number of `φ` to a number of `φ(a)`. -/
def SubstitutionDefinable (Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop) : Prop :=
  ∃ subst : A ⊗ A ⟶ A, ∀ φ : A ⟶ Ω, ∃ c : 𝟙_ C ⟶ A, ∀ a : 𝟙_ C ⟶ A,
    Γ (lift a c ≫ subst) (a ≫ φ)

/-- Condition 2: a formula says of a number of `σ` what `σ` says. -/
def TruthDefinable (Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop) : Prop :=
  ∃ truth : A ⟶ Ω, ∀ σ d, Γ d σ → d ≫ truth = σ

/-- Condition 3: a formula is provable of a number of `σ` exactly when `σ` is provable. -/
def ProvabilityRepresentable (Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop) (true : 𝟙_ C ⟶ Ω) : Prop :=
  ∃ pr : A ⟶ Ω, ∀ σ d, Γ d σ → (d ≫ pr = true ↔ σ = true)

/-- Every sentence is provable or refutable. -/
def Complete (true false : 𝟙_ C ⟶ Ω) : Prop :=
  ∀ σ : 𝟙_ C ⟶ Ω, σ = false ∨ σ = true

theorem Consistent.not_fixedPointProperty (h : Consistent Ω) : ¬FixedPointProperty Ω :=
  fun fixed => let ⟨neg, hneg⟩ := h; let ⟨φ, hφ⟩ := fixed neg; hneg φ hφ

theorem SubstitutionDefinable.satisfaction {Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop}
    (hs : SubstitutionDefinable Γ) (ht : TruthDefinable Γ) : SatisfactionDefinable A Ω := by
  obtain ⟨subst, hsubst⟩ := hs
  obtain ⟨truth, htruth⟩ := ht
  refine ⟨subst ≫ truth, fun φ => ?_⟩
  obtain ⟨c, hc⟩ := hsubst φ
  exact ⟨c, fun a => by simpa using htruth _ _ (hc a)⟩

theorem ProvabilityRepresentable.truth {Γ : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ Ω) → Prop}
    {true false : 𝟙_ C ⟶ Ω} (hp : ProvabilityRepresentable Γ true)
    (hc : Complete true false) : TruthDefinable Γ := by
  obtain ⟨pr, hpr⟩ := hp
  refine ⟨pr, fun σ d hd => ?_⟩
  have iff := hpr σ d hd
  rcases hc σ with h | h <;> rcases hc (d ≫ pr) with h' | h'
  · rw [h, h']
  · rw [h', iff.1 h']
  · rw [h, iff.2 h]
  · rw [h, h']

/-! A model of the hypotheses of Theorem 3.3 in topological spaces, so that the theorem is not
about nothing. There is none in sets, where Cantor's argument applies to every subset: here only
an open set of numbers is the truth set of a formula, and the open sets are enumerated by a
countable basis. -/

namespace Model

open TopologicalSpace

/-- The numbers: sets of naturals, i.e. a countable product of Sierpiński spaces, whose topology
has the basis `{S | F ⊆ S}` for `F` finite. -/
abbrev Numbers : TopCat := TopCat.of (ℕ → Prop)
/-- The sentences: an open truth value and a sign, which negation flips. -/
abbrev Sentences : TopCat := TopCat.of (Prop × Bool)
/-- The point with a given value. -/
def pt (X : TopCat) (x : X) : 𝟙_ TopCat ⟶ X := TopCat.ofHom ⟨fun _ => x, continuous_const⟩
/-- The value of a point. -/
def val {X : TopCat} (p : 𝟙_ TopCat ⟶ X) : X := p.hom PUnit.unit

theorem pt_val {X : TopCat} (p : 𝟙_ TopCat ⟶ X) : pt X (val p) = p := by
  ext x; rfl

theorem val_inj {X : TopCat} {p q : 𝟙_ TopCat ⟶ X} : p = q ↔ val p = val q :=
  ⟨fun h => h ▸ rfl, fun h => by rw [← pt_val p, ← pt_val q, h]⟩

theorem enumeration : ∃ b : ℕ → Set (ℕ → Prop), IsTopologicalBasis (Set.range b) := by
  obtain ⟨B, hB, _, h⟩ := exists_countable_basis (ℕ → Prop)
  obtain ⟨b, rfl⟩ := hB.exists_eq_range (Set.nonempty_iff_ne_empty.2 fun e => by
    have := h.sUnion_eq
    rw [e, Set.sUnion_empty] at this
    exact Set.empty_ne_univ this)
  exact ⟨b, h⟩

/-- A set of naturals is a number of `σ` when it contains 0 exactly if `σ` is the true sentence. -/
def Γ (d : 𝟙_ TopCat ⟶ Numbers) (σ : 𝟙_ TopCat ⟶ Sentences) : Prop :=
  (val d) 0 ↔ val σ = (True, true)

theorem consistent : Consistent Sentences :=
  ⟨TopCat.ofHom ⟨fun p => (p.1, !p.2), by fun_prop⟩, fun φ h => by
    have := congrArg Prod.snd (val_inj.1 h)
    exact Bool.not_ne_self _ this⟩

theorem provability : ProvabilityRepresentable Γ (pt Sentences (True, true)) :=
  ⟨TopCat.ofHom ⟨fun d => (d 0, true), by fun_prop⟩, fun σ d h => by
    rw [val_inj, val_inj]
    refine Iff.trans ?_ h
    change ((val d) 0, true) = (True, true) ↔ _
    simp⟩

theorem substitution : SubstitutionDefinable Γ := by
  obtain ⟨b, hb⟩ := enumeration
  have cont : Continuous fun p : (ℕ → Prop) × (ℕ → Prop) => ∃ n, p.2 n ∧ p.1 ∈ b n := by
    rw [continuous_Prop, Set.ofPred_exists]
    refine isOpen_iUnion fun n => ?_
    exact (continuous_Prop.1 ((continuous_apply n).comp continuous_snd)).inter
      ((hb.isOpen ⟨n, rfl⟩).preimage continuous_fst)
  refine ⟨TopCat.ofHom ⟨fun p _ => ∃ n, p.2 n ∧ p.1 ∈ b n, continuous_pi fun _ => cont⟩,
    fun φ => ?_⟩
  have op : IsOpen {a : ℕ → Prop | φ.hom a = (True, true)} := by
    have h1 := continuous_Prop.1 (continuous_fst.comp φ.hom.continuous)
    have h2 := (isOpen_discrete {true}).preimage (continuous_snd.comp φ.hom.continuous)
    convert h1.inter h2 using 1
    ext a
    simp [Prod.ext_iff]
  refine ⟨pt Numbers fun n => b n ⊆ {a | φ.hom a = (True, true)}, fun a => ?_⟩
  change (∃ n, b n ⊆ {a | φ.hom a = (True, true)} ∧ val a ∈ b n) ↔ φ.hom (val a) = (True, true)
  constructor
  · rintro ⟨n, h, ha⟩; exact h ha
  · intro h
    obtain ⟨_, ⟨n, rfl⟩, ha, hs⟩ := hb.exists_subset_of_mem_open (show val a ∈ _ from h) op
    exact ⟨n, hs, ha⟩

end Model

end DisCoLean.Lawvere
