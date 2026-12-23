import DisCoLean.Lawvere.Graphic

/-! # Graphic monoids, reflexive graphs and the Hegelian taco

The main statements of Lawvere, *Display of graphics and their applications, as exemplified by
2-categories and the Hegelian "taco"* (1989). -/

open CategoryTheory DisCoLean.Lawvere.Graphic

open scoped RightActions

namespace DisCoLean.Statements.Lawvere.Graphic

/-- §II: in a graphic monoid, `xyx = xy`, every element is idempotent. -/
theorem idempotent {M : Type*} [Monoid M] [IsGraphic M] (x : M) : x * x = x := mul_self x

/-- §II, Proposition 3: every left ideal of a graphic monoid is a right ideal. -/
theorem left_ideal_right {M : Type*} [Monoid M] [IsGraphic M] (S : Set M) (hS : IsLeftIdeal S) :
    IsRightIdeal S := hS.isRightIdeal

/-- §I: the free graphic monoid on `n` letters, the words without repetition, has
`∑ₖ n!/(n-k)! = n! ∑ᵢ 1/i!` elements. -/
theorem free_card (n : ℕ) :
    Fintype.card (FreeGraphic (Fin n)) = ∑ k ∈ Finset.range (n + 1), n.descFactorial k :=
  FreeGraphic.card n

/-- §I: it is free: every map of the letters to a graphic monoid extends to exactly one
homomorphism. -/
theorem free {α : Type*} [DecidableEq α] {N : Type*} [Monoid N] [IsGraphic N] (f : α → N) :
    ∃! g : FreeGraphic α →* N, ∀ a, g (FreeGraphic.of a) = f a :=
  ⟨FreeGraphic.lift f, FreeGraphic.lift_of f, fun _ h =>
    FreeGraphic.hom_ext fun a => (h a).trans (FreeGraphic.lift_of f a).symm⟩

/-- §I (Schützenberger): a finitely generated graphic monoid is finite. -/
theorem finite {M : Type*} [Monoid M] [IsGraphic M] (S : Finset M)
    (hS : Submonoid.closure (S : Set M) = ⊤) : Finite M :=
  finite_of_fg S hS

/-- §I: `Δ₁`, three elements with two constants, is graphic; an application gives a reflexive
graph with the same action, and a reflexive graph gives an action whose points are its
vertices. The equivalence of categories is `Statements.Lawvere.ReflGraphs.reflGraph_equivalence`.
-/
theorem delta1 :
    Fintype.card Delta1 = 3 ∧ IsConstant Delta1.d0 ∧ IsConstant Delta1.d1 ∧
    (∀ (X : Type) [MulAction Delta1ᵐᵒᵖ X] (x : X) (a : Delta1),
      (ReflGraph.ofAction X).act x a = x <• a) ∧
    (∀ G : ReflGraph.{0}, ∀ e a b, G.act e (a * b) = G.act (G.act e a) b) ∧
    ∀ G : ReflGraph.{0}, ∃ φ : G.V ≃ {e : G.E // G.act e .d0 = e},
      (∀ v, (φ v).1 = G.refl v) ∧ (∀ e, (φ (G.src e)).1 = G.act e .d0) ∧
        ∀ e, (φ (G.tgt e)).1 = G.act e .d1 :=
  ⟨Delta1.card, Delta1.d0_isConstant, Delta1.d1_isConstant, ReflGraph.act_ofAction,
    ReflGraph.act_mul, ReflGraph.points_act⟩

/-- §III: `Δ₁ × Δ₁` is a nine-element graphic monoid. -/
theorem delta1_sq : Fintype.card (Delta1 × Delta1) = 9 ∧ IsGraphic (Delta1 × Delta1) :=
  ⟨Delta1.card_sq, inferInstance⟩

/-- Proposition 19: the taco is an eight-element graphic monoid with five left ideals. -/
theorem taco : Fintype.card Taco = 8 ∧ IsGraphic Taco ∧
    ∀ S : Taco → Bool, (∀ m s, S s → S (m * s)) ↔ S = (fun _ => false) ∨
      S = (fun x => x = Taco.bot ∨ x = Taco.top) ∨
      S = (fun x => x ≠ Taco.L ∧ x ≠ Taco.R ∧ x ≠ Taco.id) ∨
      S = (fun x => x ≠ Taco.id) ∨ S = (fun _ => true) :=
  ⟨Taco.card, inferInstance, Taco.leftIdeals⟩

/-- §I: the retracts of a graphic, i.e. its idempotents split, and its categories of elements are
graphics. -/
theorem closure {C : Type*} [Category C] (h : IsGraphicCat C) :
    IsGraphicCat (Idempotents.Karoubi C) ∧
      ∀ X : Cᵒᵖ ⥤ Type _, IsGraphicCat (CostructuredArrow yoneda X) :=
  ⟨h.karoubi, h.elements⟩

/-- Proposition 14 (Schanuel): to any object there is at most one split epimorphism from an object
with graphic endomorphisms. -/
theorem schanuel {C : Type*} [Category C] {A B : C} (hA : ∀ f g : A ⟶ A, f ≫ g ≫ f = g ≫ f)
    (p q : A ⟶ B) [IsSplitEpi p] [IsSplitEpi q] : p = q :=
  split_epi_unique hA p q

end DisCoLean.Statements.Lawvere.Graphic
