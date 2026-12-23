import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import DisCoLean.Lawvere.Graphic

/-! # Qualitative distinctions between some toposes of generalized graphs

The definite mathematics of F. William Lawvere, *Qualitative distinctions between some toposes of
generalized graphs* (Contemporary Mathematics 92, 1989, pp. 261–299), §III: the monoids `M(T)` of
a set `T` of constants and an identity, the truth values of their applications, and the nodal
categories of the last pages, which turn the comma categories of `M(T)` into petit toposes.

The theorems on the Burnside ring of `S^{P(T)}` (p. 286) and on the exponential `I^I`
(pp. 292–293) are in `DisCoLean.Lawvere.Burnside`.

Not stated: the essay of §I and the review of §II; the topological and bornological embeddings
into `S^{M(T)}` of pp. 289–291, whose claims ("full when restricted to locally arcwise-connected
spaces", "has many good properties", the largest extension of `I` with the same points) depend on
a meaning of `T_cts` and `T_bor` the paper leaves open ("depending on the meaning fixed for
`T_cts`") and would need the category of topological spaces with a fixed topologised `T` as
generic figure; that `I^I` is no polynomial for `T = 2`; and the Dirichlet-series Burnside ring of
`S^{M(1)}` on p. 291.
-/

open CategoryTheory

universe v u

namespace DisCoLean.Lawvere.Qualitative

open DisCoLean.Lawvere.Graphic

/-- §III, p. 286: `M(T)`, the monoid of `T + 1` elements, `T` and an identity `none`, with
`t s = t` for `t ∈ T`. -/
def MT (T : Type u) := Option T

namespace MT

variable {T : Type u}

instance : One (MT T) := ⟨none⟩

instance : Mul (MT T) := ⟨fun x y => match x with | none => y | some t => some t⟩

instance : Monoid (MT T) where
  mul_assoc x y z := by cases x <;> rfl
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl

/-- p. 286: every pair of elements of `M(T)` satisfies `αβα = αβ`. -/
instance : IsGraphic (MT T) := ⟨fun x y => by cases x <;> cases y <;> rfl⟩

instance [Fintype T] : Fintype (MT T) := inferInstanceAs (Fintype (Option T))

theorem card [Fintype T] : Fintype.card (MT T) = Fintype.card T + 1 := Fintype.card_option

/-- The elements of `T` are the constants of `M(T)`, when there is one. -/
theorem isConstant_iff [Nonempty T] (x : MT T) : IsConstant x ↔ x ≠ 1 := by
  cases x with
  | none =>
    obtain ⟨t⟩ := ‹Nonempty T›
    exact ⟨fun h => absurd (h (some t)) (Option.some_ne_none t), fun h => absurd rfl h⟩
  | some t => exact ⟨fun _ => Option.some_ne_none t, fun _ _ => rfl⟩

/-- p. 287: `M(2) = Δ₁`, the monoid whose applications are the reflexive graphs. -/
def equivDelta1 : MT (Fin 2) ≃* Delta1 where
  toFun
    | none => .one
    | some 0 => .d0
    | some 1 => .d1
  invFun
    | .one => none
    | .d0 => some 0
    | .d1 => some 1
  left_inv x := by rcases x with _ | ⟨_ | _ | _⟩ <;> first | rfl | omega
  right_inv x := by cases x <;> rfl
  map_mul' x y := by
    rcases x with _ | ⟨_ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _⟩ <;> first | rfl | omega

/-- p. 288: a subset is a right ideal, a subobject of the representable `I`, iff it is everything
or misses the identity. -/
theorem isRightIdeal_iff (S : Set (MT T)) : IsRightIdeal S ↔ S = Set.univ ∨ (1 : MT T) ∉ S := by
  constructor
  · intro h
    by_cases h1 : (1 : MT T) ∈ S
    · exact Or.inl (Set.eq_univ_of_forall fun m => by simpa using h 1 m h1)
    · exact Or.inr h1
  · rintro (rfl | h1) s m hs
    · trivial
    · cases s with
      | none => exact absurd hs h1
      | some t => exact hs

/-- p. 288: the right ideals are the subsets of `T` and the whole of `M(T)`. -/
noncomputable def rightIdealEquiv : {S : Set (MT T) // IsRightIdeal S} ≃ Option (Set T) := by
  classical
  exact {
    toFun := fun S => if (1 : MT T) ∈ S.1 then none else some (some ⁻¹' S.1)
    invFun := fun
      | none => ⟨Set.univ, (isRightIdeal_iff _).2 (Or.inl rfl)⟩
      | some A => ⟨some '' A, (isRightIdeal_iff _).2 (Or.inr fun ⟨_, _, e⟩ =>
          Option.some_ne_none _ e)⟩
    left_inv := fun ⟨S, hS⟩ => by
      by_cases h1 : (1 : MT T) ∈ S
      · simp only [h1, if_true]
        exact Subtype.ext ((((isRightIdeal_iff S).1 hS).resolve_right (not_not.2 h1))).symm
      · simp only [h1, if_false]
        refine Subtype.ext (Set.ext fun x => ?_)
        cases x with
        | none => exact ⟨fun ⟨_, _, e⟩ => absurd e (Option.some_ne_none _), fun h => absurd h h1⟩
        | some t => exact ⟨fun ⟨u, hu, e⟩ => Option.some_injective _ e ▸ hu, fun h => ⟨t, h, rfl⟩⟩
    right_inv := fun
      | none => by simp
      | some A => by
        have : (1 : MT T) ∉ some '' A := fun ⟨_, _, e⟩ => Option.some_ne_none _ e
        exact (if_neg this).trans
          (congrArg some (Set.preimage_image_eq A (Option.some_injective T))) }

/-- p. 288: the generic figure `I` of `S^{M(T)}` has `2^T + 1` subobjects, its truth values. -/
theorem card_rightIdeals [Finite T] :
    Nat.card {S : Set (MT T) // IsRightIdeal S} = 2 ^ Nat.card T + 1 := by
  have := Fintype.ofFinite T
  rw [Nat.card_congr rightIdealEquiv, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_set, Nat.card_eq_fintype_card]

/-- The negation of a right ideal in the Heyting algebra of right ideals: the largest right ideal
disjoint from it. -/
def neg (A : Set (MT T)) : Set (MT T) := {x | ∀ m, x * m ∉ A}

/-- p. 288: the Heyting algebra of truth values is as near Boolean as can be: `¬¬A = A` fails for
exactly one right ideal, `A = T`. -/
theorem neg_neg_iff [Nonempty T] (A : Set (MT T)) (hA : IsRightIdeal A) :
    neg (neg A) = A ↔ A ≠ Set.range some := by
  have hn : ∀ B : Set (MT T), (none : MT T) ∈ neg B ↔ ∀ m, m ∉ B := fun B => Iff.rfl
  have hs : ∀ (B : Set (MT T)) t, (some t : MT T) ∈ neg B ↔ (some t : MT T) ∉ B :=
    fun B t => ⟨fun h => h 1, fun h _ => h⟩
  have key : neg (neg A) = A ↔ ((∀ m, m ∉ neg A) ↔ (none : MT T) ∈ A) := by
    constructor
    · intro h; rw [← hn, h]
    · intro h; ext x
      cases x with
      | none => exact (hn _).trans h
      | some t => exact (hs _ t).trans ((not_congr (hs A t)).trans not_not)
  rw [key]
  obtain ⟨t0⟩ := ‹Nonempty T›
  rcases (isRightIdeal_iff A).1 hA with rfl | h1
  · have hu : ∀ m, m ∉ neg (Set.univ : Set (MT T)) := fun m h => h 1 trivial
    refine ⟨fun _ e => ?_, fun _ => ⟨fun _ => trivial, fun _ => hu⟩⟩
    obtain ⟨_, h⟩ : (none : MT T) ∈ Set.range some := e ▸ trivial
    exact Option.some_ne_none _ h
  · have e : (∀ m, m ∉ neg A) ↔ A = Set.range some := by
      constructor
      · intro h; ext x
        cases x with
        | none => exact ⟨fun hx => absurd hx h1, fun ⟨_, e⟩ => absurd e (Option.some_ne_none _)⟩
        | some t => exact ⟨fun _ => ⟨t, rfl⟩, fun _ => by
            by_contra ht; exact h _ ((hs A t).2 ht)⟩
      · rintro rfl m hm
        cases m with
        | none => exact (hn _).1 hm (some t0) ⟨t0, rfl⟩
        | some t => exact (hs _ t).1 hm ⟨t, rfl⟩
    rw [e]
    exact ⟨fun h e' => h1 (h.1 e'), fun h => ⟨fun e' => absurd e' h, fun h' => absurd h' h1⟩⟩

end MT

/-! ### Nodal categories, p. 295 -/

section Nodal

variable {C : Type u} [Category.{v} C]

/-- p. 295: `C` is nodal with respect to a class `P` of objects when (1) any two maps into an object
of `P` are equal, (2) every map into an object of `P` has a section, and (3) every map without a
section factors through `P`. -/
structure IsNodal (P : ObjectProperty C) : Prop where
  eq_of_mem : ∀ {X Y : C} (f g : X ⟶ Y), P Y → f = g
  split : ∀ {X Y : C} (f : X ⟶ Y), P Y → ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y
  factor : ∀ {X Y : C} (f : X ⟶ Y), (¬∃ s : Y ⟶ X, s ≫ f = 𝟙 Y) →
    ∃ (Z : C) (g : X ⟶ Z) (h : Z ⟶ Y), P Z ∧ g ≫ h = f

/-- A `P`-constant map, one that factors through an object of `P`. -/
def IsPConstant (P : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (g : X ⟶ Z) (h : Z ⟶ Y), P Z ∧ g ≫ h = f

/-- Proposition, p. 295: in a nodal category every map is an isomorphism or `P`-constant. -/
theorem IsNodal.isIso_or {P : ObjectProperty C} (hP : IsNodal P) {X Y : C} (f : X ⟶ Y) :
    IsIso f ∨ IsPConstant P f := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hiso, hc⟩ := hne
  obtain ⟨s, hs⟩ : ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
    by_contra h
    exact hc (hP.factor f h)
  by_cases hs' : ∃ u : X ⟶ Y, u ≫ s = 𝟙 X
  · obtain ⟨u, hu⟩ := hs'
    have hfu : f = u := by
      calc f = (u ≫ s) ≫ f := by rw [hu, Category.id_comp]
        _ = u := by rw [Category.assoc, hs, Category.comp_id]
    exact hiso ⟨⟨s, by rw [hfu, hu], hs⟩⟩
  · obtain ⟨Z, g, h, hZ, e⟩ := hP.factor s hs'
    have hgk : g ≫ h ≫ f = 𝟙 Y := by rw [← Category.assoc, e, hs]
    exact hc ⟨Z, f ≫ g, h ≫ f, hZ, by rw [Category.assoc, hgk, Category.comp_id]⟩

/-- A section of the underlying map of a map of elements is a section in the category of
elements. -/
theorem exists_section_of_left {B : Cᵒᵖ ⥤ Type v} {A A' : CostructuredArrow yoneda B} (f : A ⟶ A')
    {s : A'.left ⟶ A.left} (hs : s ≫ f.left = 𝟙 _) : ∃ s' : A' ⟶ A, s' ≫ f = 𝟙 A' :=
  ⟨CostructuredArrow.homMk s (by
      rw [← CostructuredArrow.w f, ← Category.assoc, ← yoneda.map_comp, hs, yoneda.map_id,
        Category.id_comp]),
    CostructuredArrow.hom_ext _ _ (by simpa using hs)⟩

/-- Proposition, p. 296: if `C` is nodal, so is its category of elements `C/B` of any presheaf `B`,
with respect to the elements whose sort is in `P`. -/
theorem IsNodal.elements {P : ObjectProperty C} (hP : IsNodal P) (B : Cᵒᵖ ⥤ Type v) :
    IsNodal (C := CostructuredArrow yoneda B) fun A => P A.left where
  eq_of_mem f g h := CostructuredArrow.hom_ext f g (hP.eq_of_mem _ _ h)
  split f h := let ⟨_, hs⟩ := hP.split f.left h; exists_section_of_left f hs
  factor {A A'} f hf := by
    have : ¬∃ s, s ≫ f.left = 𝟙 _ := fun ⟨s, hs⟩ => hf (exists_section_of_left f hs)
    obtain ⟨Z, g, h, hZ, e⟩ := hP.factor f.left this
    let Z' : CostructuredArrow yoneda B := CostructuredArrow.mk (yoneda.map h ≫ A'.hom)
    have w : yoneda.map g ≫ Z'.hom = A.hom := by
      change yoneda.map g ≫ yoneda.map h ≫ A'.hom = A.hom
      rw [← Category.assoc, ← yoneda.map_comp, e, CostructuredArrow.w f]
    exact ⟨Z', CostructuredArrow.homMk (f := A) (f' := Z') g w,
      CostructuredArrow.homMk (f := Z') (f' := A') h rfl, hZ,
      CostructuredArrow.hom_ext _ _ (by simpa using e)⟩

/-- p. 294: the congruence that collapses every idempotent to an identity. -/
inductive IdemRel : HomRel C
  | mk {X : C} (e : X ⟶ X) (he : e ≫ e = e) : IdemRel e (𝟙 X)

/-- p. 294: the reduction `Ĉ` of `C`, which identifies each idempotent of `C` with its identity. -/
abbrev Reduction (C : Type u) [Category.{v} C] := CategoryTheory.Quotient (IdemRel (C := C))

/-- Theorem, p. 296: if `C` is nodal, every morphism of its reduction is a monomorphism. -/
theorem IsNodal.mono_reduction {P : ObjectProperty C} (hP : IsNodal P) {X Y : Reduction C}
    (f : X ⟶ Y) : Mono f := by
  let F := CategoryTheory.Quotient.functor (IdemRel (C := C))
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨f, rfl⟩ := F.map_surjective f
  rcases hP.isIso_or f with h | ⟨Z, g, h, hZ, rfl⟩
  · infer_instance
  · obtain ⟨t, ht⟩ := hP.split g hZ
    have hgt : F.map g ≫ F.map t = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_id]
      exact CategoryTheory.Quotient.sound _ (IdemRel.mk _ (by
        rw [Category.assoc, ← Category.assoc t, ht, Category.id_comp]))
    have : IsIso (F.map g) := ⟨⟨F.map t, hgt, by rw [← F.map_comp, ht, F.map_id]⟩⟩
    have : Mono (F.map h) := ⟨fun {W} a b _ => by
      obtain ⟨W⟩ := W
      obtain ⟨a, rfl⟩ := F.map_surjective a
      obtain ⟨b, rfl⟩ := F.map_surjective b
      rw [hP.eq_of_mem a b hZ]⟩
    rw [F.map_comp]
    infer_instance

end Nodal

end DisCoLean.Lawvere.Qualitative
