import DisCoLean.Level
import DisCoLean.Lawvere.Graphic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.LinearCombination

/-! # Unity and identity of opposites in calculus and physics

Lawvere, *Unity and identity of opposites in calculus and physics* (1996).

* §I. A unity and identity (UI) of two maps `i₀ : B₀ ⟶ C` and `i₁ : B₁ ⟶ C`, whose domains may
  differ, is a third map `r : C ⟶ B` composing with both to isomorphisms. Its maps are monos, it
  is isomorphic to one with both composites the identity, and then the intersection of the two
  subobjects is their equaliser, the endomaps `r ≫ i₀` and `r ≫ i₁` give a left action of the
  three-element monoid `Delta1` with `eᵢ eⱼ = eᵢ`, and a bipointed object gives cylinders `I × B`.
  Every homotopy invariant identifies homotopic maps, and conversely under Lawvere's axiom on the
  distinguished idempotents. A UI whose two maps are adjointly opposite (UIAO) is a
  `DisCoLean.Level`.
* §II. A UI in commutative rings, with `Δy = y₁ - y₀`: the elements `y` with `Δy = g Δx` form a
  subring `A(x)`, on which `dy/dx`, the image of `g` downstairs, is well defined when `x` is
  variable and obeys the Leibniz and chain rules; `Δ(x³) = (x₀² + x₀x₁ + x₁²) Δx`.
* §III. The dual numbers over a ring with a derivation `ξ` are a UI in rings, in which `x` is
  variable iff `ξ x` is a non-zero divisor, and `dy/dx = ξ y / ξ x` when `ξ x` is invertible.
* §IV. Noll's continuous bodies: for any topological space, the sets `S` with
  `clo S = clo int S` and `int S = int clo S` form a level over the regular open sets, with the
  regular open realisation as left adjoint and the regular closed one as right adjoint. The two
  agree exactly on the clopen sets, only `∅` and the whole space when it is connected, and the
  sets over a regular open `U` are those between `U` and its closure, i.e. the subsets of its
  boundary.

Not formalised: the 6-element monoid of a composite of UIAOs, the van der Waals example, the
smooth-manifold example (i), the topos remark on classifying maps, Quillen's weaker axiom, the
Grothendieck topology question at the end, and the claim of p. 174 that the regular closed subsets
of the boundary of `U` correspond to the `S` of the form `int U ∪ clo C`. Read as an iff it fails:
for `U` the open upper half-plane and `C` an open disc inside it tangent to the boundary line,
`U ∪ clo C` adds one point to `U`, which is not regular closed in the line. -/

open CategoryTheory Limits

universe w v u

namespace DisCoLean.Lawvere.Opposites

section UI

variable {𝒞 : Type u} [Category.{v} 𝒞] {B C : 𝒞}

/-- A unity and identity (UI) of two maps `i₀ : B₀ ⟶ C` and `i₁ : B₁ ⟶ C` with a common codomain:
a third map `r : C ⟶ B` which composes with both to give isomorphisms (p. 167). -/
def IsUI {B₀ B₁ B C : 𝒞} (i₀ : B₀ ⟶ C) (i₁ : B₁ ⟶ C) (r : C ⟶ B) : Prop :=
  IsIso (i₀ ≫ r) ∧ IsIso (i₁ ≫ r)

section General

variable {B₀ B₁ : 𝒞} {i₀ : B₀ ⟶ C} {i₁ : B₁ ⟶ C} {r : C ⟶ B}

/-- The two maps of a UI are subobject inclusions with isomorphic domains. -/
theorem IsUI.mono (h : IsUI i₀ i₁ r) : Mono i₀ ∧ Mono i₁ ∧ Nonempty (B₀ ≅ B₁) := by
  obtain ⟨h₀, h₁⟩ := h
  exact ⟨mono_of_mono i₀ r, mono_of_mono i₁ r, ⟨asIso (i₀ ≫ r) ≪≫ (asIso (i₁ ≫ r)).symm⟩⟩

/-- Any UI is isomorphic to one in which both composites are the identity: reparametrise both
domains by `B`, through isomorphisms `φ₀ : B ≅ B₀` and `φ₁ : B ≅ B₁`, so that `r` becomes a common
retraction of `φ₀ i₀` and `φ₁ i₁`. -/
theorem IsUI.normalise (h : IsUI i₀ i₁ r) :
    ∃ (φ₀ : B ≅ B₀) (φ₁ : B ≅ B₁), (φ₀.hom ≫ i₀) ≫ r = 𝟙 B ∧ (φ₁.hom ≫ i₁) ≫ r = 𝟙 B := by
  obtain ⟨h₀, h₁⟩ := h
  exact ⟨(asIso (i₀ ≫ r)).symm, (asIso (i₁ ≫ r)).symm, by simp, by simp⟩

end General

variable {i₀ i₁ : B ⟶ C} {r : C ⟶ B}

variable (h₀ : i₀ ≫ r = 𝟙 B) (h₁ : i₁ ≫ r = 𝟙 B)
include h₀ h₁

/-- With a common retraction, the intersection of the two subobjects is the equaliser of the
inclusions: two maps that land in both subobjects at the same place are equal. -/
theorem eq_of_comp_eq {T : 𝒞} {a b : T ⟶ B} (h : a ≫ i₀ = b ≫ i₁) : a = b := by
  have := congrArg (· ≫ r) h
  simpa [h₀, h₁] using this

/-- The endomaps `e₀ = r ≫ i₀` and `e₁ = r ≫ i₁` of `C` give a left action of the three-element
monoid `Delta1`, `eᵢ eⱼ = eᵢ`. Only this direction: that the action determines the diagram up to
splitting idempotents (p. 168) is not formalised. -/
def delta1Action : Graphic.Delta1 →* End C where
  toFun
    | .one => 1
    | .d0 => .of (r ≫ i₀)
    | .d1 => .of (r ≫ i₁)
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;> ext <;>
      simp [reassoc_of% h₀, reassoc_of% h₁]

omit h₀ h₁

/-- A bipointed object `p₀ p₁ : 1 ⟶ I` gives, for each base `B`, a cylinder `I × B` uniting its
left and right ends by the projection. -/
theorem cylinder [HasTerminal 𝒞] [HasBinaryProducts 𝒞] {I : 𝒞} (p₀ p₁ : ⊤_ 𝒞 ⟶ I) (B : 𝒞) :
    prod.lift (terminal.from B ≫ p₀) (𝟙 B) ≫ prod.snd = 𝟙 B ∧
      prod.lift (terminal.from B ≫ p₁) (𝟙 B) ≫ prod.snd = 𝟙 B := by
  simp

/- The paper's distinguished class is a class of idempotents; here `D` is any class of endomaps,
a generalisation: no statement below uses idempotency. -/
variable (D : ∀ X : 𝒞, Set (X ⟶ X))

/-- A distinguished cylinder: a UI with both composites the identity whose two idempotents
`r i₀` and `r i₁` are distinguished. -/
def IsCylinder {B C : 𝒞} (i₀ i₁ : B ⟶ C) (r : C ⟶ B) : Prop :=
  i₀ ≫ r = 𝟙 B ∧ i₁ ≫ r = 𝟙 B ∧ r ≫ i₀ ∈ D C ∧ r ≫ i₁ ∈ D C

/-- Two maps `f g : B ⟶ Y` are homotopic when they are the two ends of a map out of a
distinguished cylinder with base `B`. -/
def Homotopic {B Y : 𝒞} (f g : B ⟶ Y) : Prop :=
  ∃ (C : 𝒞) (i₀ i₁ : B ⟶ C) (r : C ⟶ B), IsCylinder D i₀ i₁ r ∧
    ∃ h : C ⟶ Y, i₀ ≫ h = f ∧ i₁ ≫ h = g

/-- A homotopy invariant: a functor that sends the distinguished idempotents to identities. -/
def IsHomotopyInvariant {𝒟 : Type*} [Category 𝒟] (F : 𝒞 ⥤ 𝒟) : Prop :=
  ∀ (X : 𝒞), ∀ e ∈ D X, F.map e = 𝟙 (F.obj X)

variable {D}

/-- Every homotopy invariant identifies homotopic maps. -/
theorem IsHomotopyInvariant.map_eq {𝒟 : Type*} [Category 𝒟] {F : 𝒞 ⥤ 𝒟}
    (hF : IsHomotopyInvariant D F) {B Y : 𝒞} {f g : B ⟶ Y} (hfg : Homotopic D f g) :
    F.map f = F.map g := by
  obtain ⟨C, i₀, i₁, r, ⟨h₀, h₁, d₀, d₁⟩, h, rfl, rfl⟩ := hfg
  have e₀ : F.map r ≫ F.map i₀ = 𝟙 _ := by rw [← F.map_comp, hF C _ d₀]
  have e₁ : F.map i₁ ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, h₁, F.map_id]
  have : F.map i₀ = F.map i₁ := by
    calc F.map i₀ = (F.map i₁ ≫ F.map r) ≫ F.map i₀ := by rw [e₁, Category.id_comp]
      _ = F.map i₁ := by rw [Category.assoc, e₀, Category.comp_id]
  rw [F.map_comp, F.map_comp, this]

/-- Conversely, when every distinguished idempotent is homotopic to the identity, every functor
which identifies homotopic maps is a homotopy invariant. -/
theorem isHomotopyInvariant_of (hD : ∀ (X : 𝒞), ∀ e ∈ D X, Homotopic D e (𝟙 X))
    {𝒟 : Type*} [Category 𝒟] {F : 𝒞 ⥤ 𝒟}
    (hF : ∀ {B Y : 𝒞} {f g : B ⟶ Y}, Homotopic D f g → F.map f = F.map g) :
    IsHomotopyInvariant D F :=
  fun X e he => (hF (hD X e he)).trans (F.map_id X)

end UI

section Calculus

/-- A UI in commutative rings: a ring `S` of "even-more-variable" quantities, two homomorphisms
`i₀ i₁ : R → S` splitting each quantity `y` into `y₀` and `y₁`, and a common retraction `r`
collapsing them again. -/
structure RingCylinder (R S : Type*) [CommRing R] [CommRing S] where
  /-- The first united map, `y ↦ y₀`. -/
  i₀ : R →+* S
  /-- The second united map, `y ↦ y₁`. -/
  i₁ : R →+* S
  /-- The uniting map. -/
  r : S →+* R
  r_i₀ : ∀ y, r (i₀ y) = y
  r_i₁ : ∀ y, r (i₁ y) = y

namespace RingCylinder

variable {R S : Type*} [CommRing R] [CommRing S] (K : RingCylinder R S)

/-- The change `Δy = y₁ - y₀`. -/
def Δ (y : R) : S := K.i₁ y - K.i₀ y

theorem r_Δ (y : R) : K.r (K.Δ y) = 0 := by simp [Δ, K.r_i₀, K.r_i₁]

/-- `x` is variable when `q Δx = 0` implies that `q` collapses to `0`. -/
def IsVariable (x : R) : Prop := ∀ q : S, q * K.Δ x = 0 → K.r q = 0

/-- `A(x)`, the `y` with `Δy = g Δx` for some `g`, a subring. -/
def A (x : R) : Subring R where
  carrier := {y | ∃ g, K.Δ y = g * K.Δ x}
  one_mem' := ⟨0, by simp [Δ]⟩
  zero_mem' := ⟨0, by simp [Δ]⟩
  add_mem' := by
    rintro y z ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g + h, by simp only [Δ, map_add] at *; rw [add_mul, ← hg, ← hh]; ring⟩
  neg_mem' := by
    rintro y ⟨g, hg⟩
    exact ⟨-g, by simp only [Δ, map_neg] at *; rw [neg_mul, ← hg]; ring⟩
  mul_mem' := by
    rintro y z ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨K.i₀ y * h + g * K.i₁ z, ?_⟩
    simp only [Δ, map_mul] at *
    linear_combination (K.i₀ y) * hh + (K.i₁ z) * hg

theorem mem_A {x y : R} : y ∈ K.A x ↔ ∃ g, K.Δ y = g * K.Δ x := Iff.rfl

variable {K}

/-- When `x` is variable, the secant slope `g` with `Δy = g Δx` specialises unambiguously. -/
theorem r_eq_of_variable {x y : R} (hx : K.IsVariable x) {g g' : S} (hg : K.Δ y = g * K.Δ x)
    (hg' : K.Δ y = g' * K.Δ x) : K.r g = K.r g' :=
  sub_eq_zero.1 (by rw [← map_sub]; exact hx _ (by rw [sub_mul, ← hg, ← hg', sub_self]))

variable (K)

open Classical in
/-- `dy/dx`, the quantity downstairs to which every `g` with `Δy = g Δx` collapses. -/
noncomputable def deriv (x y : R) : R :=
  if h : ∃ g, K.Δ y = g * K.Δ x then K.r h.choose else 0

variable {K}

theorem deriv_eq {x y : R} (hx : K.IsVariable x) {g : S} (hg : K.Δ y = g * K.Δ x) :
    K.deriv x y = K.r g := by
  have h : ∃ g, K.Δ y = g * K.Δ x := ⟨g, hg⟩
  simp only [deriv, h, ↓reduceDIte]
  exact r_eq_of_variable hx h.choose_spec hg

/-- `dx/dx = 1`. -/
theorem deriv_self {x : R} (hx : K.IsVariable x) : K.deriv x x = 1 := by
  rw [deriv_eq hx (g := 1) (one_mul _).symm, map_one]

/-- `d(u + v)/dx = du/dx + dv/dx`. -/
theorem deriv_add {x u v : R} (hx : K.IsVariable x) (hu : u ∈ K.A x) (hv : v ∈ K.A x) :
    K.deriv x (u + v) = K.deriv x u + K.deriv x v := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨h, hh⟩ := hv
  rw [deriv_eq hx hg, deriv_eq hx hh, deriv_eq hx (g := g + h)
    (by simp only [Δ, map_add] at *; rw [add_mul, ← hg, ← hh]; ring), map_add]

/-- The Leibniz rule `d(uv)/dx = u dv/dx + du/dx v`. -/
theorem deriv_mul {x u v : R} (hx : K.IsVariable x) (hu : u ∈ K.A x) (hv : v ∈ K.A x) :
    K.deriv x (u * v) = u * K.deriv x v + K.deriv x u * v := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨h, hh⟩ := hv
  rw [deriv_eq hx hg, deriv_eq hx hh, deriv_eq hx (g := K.i₀ u * h + g * K.i₁ v)]
  · simp [K.r_i₀, K.r_i₁]
  · simp only [Δ, map_mul] at *
    linear_combination (K.i₀ u) * hh + (K.i₁ v) * hg

/-- If `y ∈ A(x)` then `A(y) ⊆ A(x)`. -/
theorem A_le {x y : R} (hy : y ∈ K.A x) : K.A y ≤ K.A x := by
  obtain ⟨h, hh⟩ := hy
  rintro z ⟨g, hg⟩
  exact ⟨g * h, by rw [hg, hh, mul_assoc]⟩

/-- The chain rule: if `y ∈ A(x)` is also variable, `dz/dx = dz/dy dy/dx` for `z ∈ A(y)`. -/
theorem deriv_chain {x y z : R} (hx : K.IsVariable x) (hyv : K.IsVariable y) (hy : y ∈ K.A x)
    (hz : z ∈ K.A y) : K.deriv x z = K.deriv y z * K.deriv x y := by
  obtain ⟨h, hh⟩ := hy
  obtain ⟨g, hg⟩ := hz
  rw [deriv_eq hyv hg, deriv_eq hx hh, deriv_eq hx (g := g * h) (by rw [hg, hh, mul_assoc]),
    map_mul]

/-- In any cylinder in rings, `Δ(x³) = (x₀² + x₀ x₁ + x₁²) Δx`, so `d(x³)/dx = 3x²`. -/
theorem deriv_cube {x : R} (hx : K.IsVariable x) : K.deriv x (x ^ 3) = 3 * x ^ 2 := by
  rw [deriv_eq hx (g := K.i₀ x ^ 2 + K.i₀ x * K.i₁ x + K.i₁ x ^ 2)]
  · simp [K.r_i₀, K.r_i₁]; ring
  · simp only [Δ, map_pow]; ring

end RingCylinder

end Calculus

section Dual

open TrivSqZeroExt

variable {R : Type*} [CommRing R] (ξ : Derivation ℤ R R)

/-- `f ↦ f + ξ(f) ε` into the dual numbers, a ring homomorphism since `ξ` is a derivation. -/
def flow : R →+* TrivSqZeroExt R R where
  toFun f := inl f + inr (ξ f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext
    · simp
    · simp [ξ.leibniz, smul_eq_mul]; ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp [add_add_add_comm]

/-- The dual numbers over a ring with a derivation `ξ`, a UI in rings uniting `f ↦ f` and
`f ↦ f + ξ(f) ε` by `ε ↦ 0`. -/
def dual : RingCylinder R (TrivSqZeroExt R R) where
  i₀ := inlHom R R
  i₁ := flow ξ
  r :=
    { toFun := fst
      map_one' := fst_one
      map_mul' := fst_mul
      map_zero' := fst_zero
      map_add' := fst_add }
  r_i₀ y := fst_inl R y
  r_i₁ y := by simp [flow]

variable {ξ}

/-- `Δf = ξ(f) ε`. -/
theorem dual_Δ (f : R) : (dual ξ).Δ f = inr (ξ f) := by
  ext <;> simp [dual, RingCylinder.Δ, flow]

/-- `x` is variable relative to `ξ` iff `ξ(x)` is a non-zero divisor. -/
theorem dual_isVariable_iff (x : R) :
    (dual ξ).IsVariable x ↔ ∀ f : R, f * ξ x = 0 → f = 0 := by
  constructor
  · intro h f hf
    have := h (inl f) (by rw [dual_Δ]; ext <;> simp [hf])
    simpa [dual] using this
  · intro h q hq
    rw [dual_Δ] at hq
    have := congrArg snd hq
    simp at this
    exact h _ (by simpa [dual] using this)

/-- When `ξ(x)` is invertible, every `y` is in `A(x)` and `dy/dx = ξ(y) / ξ(x)`, the derivative
along `ξ` with respect to `x`. -/
theorem dual_deriv {x : R} (hx : IsUnit (ξ x)) (y : R) :
    y ∈ (dual ξ).A x ∧ (dual ξ).deriv x y = ξ y * ↑hx.unit⁻¹ := by
  have hg : (dual ξ).Δ y = inl (ξ y * ↑hx.unit⁻¹) * (dual ξ).Δ x := by
    rw [dual_Δ, dual_Δ]
    ext
    · simp
    · simp [mul_assoc]
  have hv : (dual ξ).IsVariable x :=
    (dual_isVariable_iff x).2 fun f hf => (hx.mul_left_eq_zero).1 hf
  exact ⟨⟨_, hg⟩, by rw [RingCylinder.deriv_eq hv hg]; simp [dual]⟩

end Dual

section Noll

variable (X : Type u) [TopologicalSpace X]

/-- The regular open sets, `int clo U = U`, the parts of a body. -/
def RegOpen : Type u := {U : Set X // interior (closure U) = U}

/-- The sets `S` with `clo S = clo int S` and `int S = int clo S`, each a part "and" its
relationships. -/
def Parts : Type u :=
  {S : Set X // closure S = closure (interior S) ∧ interior S = interior (closure S)}

instance : PartialOrder (RegOpen X) := inferInstanceAs (PartialOrder {_U : Set X // _})
instance : PartialOrder (Parts X) := inferInstanceAs (PartialOrder {_S : Set X // _})

variable {X}

theorem RegOpen.isOpen (U : RegOpen X) : IsOpen U.1 := U.2 ▸ isOpen_interior

theorem RegOpen.interior_eq (U : RegOpen X) : interior U.1 = U.1 :=
  U.isOpen.interior_eq

/-- The part `int S` underlying `S`. -/
def interiorPart (S : Parts X) : RegOpen X :=
  ⟨interior S.1, by rw [← S.2.1, ← S.2.2]⟩

/-- The regular open realisation of a part. -/
def openPart (U : RegOpen X) : Parts X :=
  ⟨U.1, by rw [U.interior_eq], by rw [U.interior_eq, U.2]⟩

/-- The regular closed realisation of a part. -/
def closedPart (U : RegOpen X) : Parts X :=
  ⟨closure U.1, by rw [closure_closure, U.2], by rw [closure_closure]⟩

theorem gc_open : GaloisConnection (openPart (X := X)) interiorPart := fun U S =>
  show U.1 ⊆ S.1 ↔ U.1 ⊆ interior S.1 from
    ⟨fun h => interior_maximal h U.isOpen, fun h => h.trans interior_subset⟩

theorem gc_closed : GaloisConnection (interiorPart (X := X)) closedPart := fun S U =>
  show interior S.1 ⊆ U.1 ↔ S.1 ⊆ closure U.1 from
    ⟨fun h => subset_closure.trans (S.2.1 ▸ closure_mono h),
      fun h => (interior_mono h).trans_eq U.2⟩

/-- Noll's body as a UIAO, for one fixed spatial realisation, a topological space, rather than
Noll's points-free Boolean algebra of parts and its momentary locales (weaker than the paper):
`S ↦ int S` onto the regular open sets has the regular open realisation as left adjoint and the
regular closed realisation as right adjoint, both full inclusions. -/
def noll : Level.{u, u} (Parts X) where
  L := RegOpen X
  iL := gc_open.monotone_l.functor
  p := gc_open.monotone_u.functor
  iR := gc_closed.monotone_u.functor
  triple := ⟨gc_open.adjunction, gc_closed.adjunction⟩
  full := ⟨fun {_ _} f => ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩⟩
  faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩

/-- The two realisations of `U` agree iff `U` is clopen. -/
theorem openPart_eq_closedPart_iff (U : RegOpen X) :
    openPart U = closedPart U ↔ IsClopen U.1 := by
  have : openPart U = closedPart U ↔ U.1 = closure U.1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [this, eq_comm, closure_eq_iff_isClosed]
  exact ⟨fun h => ⟨h, U.isOpen⟩, fun h => h.1⟩

/-- In a connected body the only parts at which the two inclusions agree are `0` and `1`. -/
theorem openPart_eq_closedPart_iff_of_connected [ConnectedSpace X] (U : RegOpen X) :
    openPart U = closedPart U ↔ U.1 = ∅ ∨ U.1 = Set.univ := by
  rw [openPart_eq_closedPart_iff, isClopen_iff]

/-- The sets `S` over a regular open `U` are those between `U` and its closure. -/
theorem fibre_iff (U : RegOpen X) (S : Set X) :
    ((closure S = closure (interior S) ∧ interior S = interior (closure S)) ∧ interior S = U.1) ↔
      U.1 ⊆ S ∧ S ⊆ closure U.1 := by
  constructor
  · rintro ⟨⟨h₁, -⟩, h⟩
    exact ⟨h ▸ interior_subset, subset_closure.trans (h₁ ▸ h ▸ subset_rfl)⟩
  · rintro ⟨h₁, h₂⟩
    have hi : interior S = U.1 :=
      le_antisymm ((interior_mono h₂).trans_eq U.2) (interior_maximal h₁ U.isOpen)
    have hc : closure S = closure U.1 :=
      le_antisymm (closure_minimal h₂ isClosed_closure) (closure_mono h₁)
    exact ⟨⟨by rw [hc, hi], by rw [hi, hc, U.2]⟩, hi⟩

/-- The sets between `U` and its closure are the subsets of the boundary of `U`. -/
def fibreIso (U : RegOpen X) :
    {S : Set X // U.1 ⊆ S ∧ S ⊆ closure U.1} ≃o Set (frontier U.1) where
  toFun S := {x | x.1 ∈ S.1}
  invFun T := ⟨U.1 ∪ Subtype.val '' T, Set.subset_union_left, Set.union_subset subset_closure
    (by rintro _ ⟨x, -, rfl⟩; exact frontier_subset_closure x.2)⟩
  left_inv S := by
    apply Subtype.ext
    refine le_antisymm (Set.union_subset S.2.1 (by rintro _ ⟨x, hx, rfl⟩; exact hx)) ?_
    intro s hs
    by_cases hU : s ∈ U.1
    · exact Or.inl hU
    · refine Or.inr ⟨⟨s, ?_⟩, hs, rfl⟩
      change s ∈ closure U.1 \ interior U.1
      rw [U.interior_eq]
      exact ⟨S.2.2 hs, hU⟩
  right_inv T := by
    ext x
    have hx : x.1 ∉ U.1 := by
      have : x.1 ∈ closure U.1 \ interior U.1 := x.2
      rw [U.interior_eq] at this
      exact this.2
    simp [hx, Subtype.val_injective.eq_iff]
  map_rel_iff' {S S'} := by
    change {x : frontier U.1 | x.1 ∈ S.1} ⊆ {x | x.1 ∈ S'.1} ↔ S.1 ⊆ S'.1
    refine ⟨fun h s hs => ?_, fun h x hx => h hx⟩
    by_cases hU : s ∈ U.1
    · exact S'.2.1 hU
    · have hs' : s ∈ frontier U.1 := by
        change s ∈ closure U.1 \ interior U.1
        rw [U.interior_eq]
        exact ⟨S.2.2 hs, hU⟩
      exact h (show (⟨s, hs'⟩ : frontier U.1).1 ∈ S.1 from hs)

end Noll

end DisCoLean.Lawvere.Opposites
