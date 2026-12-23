import DisCoLean.Lawvere.Opposites

/-! # Unity and identity of opposites in calculus and physics

The statements of Lawvere, *Unity and identity of opposites in calculus and physics* (1996). -/

open CategoryTheory Limits DisCoLean.Lawvere DisCoLean.Lawvere.Opposites

universe v u

namespace DisCoLean.Statements.Lawvere.Opposites

section UI

variable {𝒞 : Type u} [Category.{v} 𝒞] {B C : 𝒞}

/-- A UI of `i₀ : B₀ ⟶ C` and `i₁ : B₁ ⟶ C` by `r : C ⟶ B` makes its two maps subobject inclusions
with isomorphic domains, and is isomorphic to one with both composites the identity. -/
theorem ui {B₀ B₁ : 𝒞} {i₀ : B₀ ⟶ C} {i₁ : B₁ ⟶ C} {r : C ⟶ B} (h : IsUI i₀ i₁ r) :
    (Mono i₀ ∧ Mono i₁ ∧ Nonempty (B₀ ≅ B₁)) ∧
      ∃ (φ₀ : B ≅ B₀) (φ₁ : B ≅ B₁), (φ₀.hom ≫ i₀) ≫ r = 𝟙 B ∧ (φ₁.hom ≫ i₁) ≫ r = 𝟙 B :=
  ⟨h.mono, h.normalise⟩

/-- With a common retraction, the intersection of the two subobjects is their equaliser, and
`e₀ = r i₀`, `e₁ = r i₁` give a left action of the three-element monoid with `eᵢ eⱼ = eᵢ`
(the forward direction only, not the reconstruction up to splitting idempotents). -/
theorem common_retraction {i₀ i₁ : B ⟶ C} {r : C ⟶ B} (h₀ : i₀ ≫ r = 𝟙 B) (h₁ : i₁ ≫ r = 𝟙 B) :
    (∀ {T : 𝒞} {a b : T ⟶ B}, a ≫ i₀ = b ≫ i₁ → a = b) ∧
      ∃ φ : Graphic.Delta1 →* End C, φ .d0 = .of (r ≫ i₀) ∧ φ .d1 = .of (r ≫ i₁) :=
  ⟨eq_of_comp_eq h₀ h₁, delta1Action h₀ h₁, rfl, rfl⟩

/-- A bipointed object `1 ⇉ I` gives the cylinder `I × B` on any base `B`. -/
theorem bipointed_cylinder [HasTerminal 𝒞] [HasBinaryProducts 𝒞] {I : 𝒞} (p₀ p₁ : ⊤_ 𝒞 ⟶ I)
    (B : 𝒞) : IsUI (prod.lift (terminal.from B ≫ p₀) (𝟙 B)) (prod.lift (terminal.from B ≫ p₁) (𝟙 B))
      (prod.snd : I ⨯ B ⟶ B) := by
  obtain ⟨h₀, h₁⟩ := cylinder p₀ p₁ B
  rw [IsUI, h₀, h₁]
  exact ⟨inferInstance, inferInstance⟩

/-- For any class `D` of endomaps, a generalisation of the paper's distinguished idempotents:
every homotopy invariant identifies homotopic maps, and conversely when every distinguished
idempotent is homotopic to the identity. -/
theorem homotopy (D : ∀ X : 𝒞, Set (X ⟶ X)) {𝒟 : Type*} [Category 𝒟] (F : 𝒞 ⥤ 𝒟) :
    (IsHomotopyInvariant D F → ∀ {B Y : 𝒞} {f g : B ⟶ Y}, Homotopic D f g → F.map f = F.map g) ∧
    ((∀ (X : 𝒞), ∀ e ∈ D X, Homotopic D e (𝟙 X)) →
      (∀ {B Y : 𝒞} {f g : B ⟶ Y}, Homotopic D f g → F.map f = F.map g) →
        IsHomotopyInvariant D F) :=
  ⟨fun hF _ _ _ _ h => hF.map_eq h, fun hD hF => isHomotopyInvariant_of hD hF⟩

end UI

section Calculus

variable {R S : Type*} [CommRing R] [CommRing S] (K : RingCylinder R S)

/-- §II, first proposition: `A(x)` is a ring, and if `x` is variable `d/dx` is well defined on it
and obeys the Leibniz rule. -/
theorem leibniz {x : R} (hx : K.IsVariable x) :
    (∀ y, y ∈ K.A x ↔ ∃ g, K.Δ y = g * K.Δ x) ∧
    (∀ {y : R} {g g' : S}, K.Δ y = g * K.Δ x → K.Δ y = g' * K.Δ x → K.r g = K.r g') ∧
    (∀ {y : R} {g : S}, K.Δ y = g * K.Δ x → K.deriv x y = K.r g) ∧
    ∀ {u v : R}, u ∈ K.A x → v ∈ K.A x →
      K.deriv x (u * v) = u * K.deriv x v + K.deriv x u * v :=
  ⟨fun _ => Iff.rfl, fun hg hg' => RingCylinder.r_eq_of_variable hx hg hg',
    fun hg => RingCylinder.deriv_eq hx hg, fun hu hv => RingCylinder.deriv_mul hx hu hv⟩

/-- §II, second proposition: the chain rule. -/
theorem chain {x y : R} (hx : K.IsVariable x) (hyv : K.IsVariable y) (hy : y ∈ K.A x) :
    K.A y ≤ K.A x ∧ ∀ z ∈ K.A y, K.deriv x z = K.deriv y z * K.deriv x y :=
  ⟨RingCylinder.A_le hy, fun _ hz => RingCylinder.deriv_chain hx hyv hy hz⟩

/-- The basic example `y = x³` in any cylinder in rings. -/
theorem cube {x : R} (hx : K.IsVariable x) : K.deriv x (x ^ 3) = 3 * x ^ 2 :=
  RingCylinder.deriv_cube hx

end Calculus

/-- §III: in the dual numbers of a derivation `ξ`, `Δf = ξ(f) ε`, `x` is variable iff `ξ(x)` is a
non-zero divisor, and `dy/dx = ξ(y) / ξ(x)` when `ξ(x)` is invertible. -/
theorem dual_numbers {R : Type*} [CommRing R] (ξ : Derivation ℤ R R) :
    (∀ f, (dual ξ).Δ f = TrivSqZeroExt.inr (ξ f)) ∧
    (∀ x, (dual ξ).IsVariable x ↔ ∀ f : R, f * ξ x = 0 → f = 0) ∧
    ∀ {x : R} (hx : IsUnit (ξ x)) (y : R),
      y ∈ (dual ξ).A x ∧ (dual ξ).deriv x y = ξ y * ↑hx.unit⁻¹ :=
  ⟨dual_Δ, dual_isVariable_iff, dual_deriv⟩

/-- §IV, for a fixed spatial realisation (weaker than the paper's locale setting): Noll's body is
a UIAO over its regular open parts, whose two realisations agree only on
clopen parts, `0` and `1` for a connected body, and whose sets over a part `U` are those between
`U` and its closure, the Boolean algebra of subsets of its boundary. -/
theorem noll_body {X : Type u} [TopologicalSpace X] :
    (∀ S : Parts X, (noll.p.obj S).1 = interior S.1) ∧
    (∀ U : RegOpen X, (noll.iL.obj U).1 = U.1 ∧ (noll.iR.obj U).1 = closure U.1) ∧
    (∀ U : RegOpen X, openPart U = closedPart U ↔ IsClopen U.1) ∧
    (ConnectedSpace X → ∀ U : RegOpen X, openPart U = closedPart U ↔ U.1 = ∅ ∨ U.1 = Set.univ) ∧
    (∀ (U : RegOpen X) (S : Set X),
      ((closure S = closure (interior S) ∧ interior S = interior (closure S)) ∧ interior S = U.1) ↔
        U.1 ⊆ S ∧ S ⊆ closure U.1) ∧
    ∀ U : RegOpen X, Nonempty ({S : Set X // U.1 ⊆ S ∧ S ⊆ closure U.1} ≃o Set (frontier U.1)) :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, openPart_eq_closedPart_iff,
    fun _ => openPart_eq_closedPart_iff_of_connected, fibre_iff, fun U => ⟨fibreIso U⟩⟩

end DisCoLean.Statements.Lawvere.Opposites
