import DisCoLean.Lawvere.Graphic
import DisCoLean.Lawvere.GraphicIdeals

/-! # Graphic monoids, reflexive graphs and the Hegelian taco

The main statements of Lawvere, *Display of graphics and their applications, as exemplified by
2-categories and the Hegelian "taco"* (1989). -/

open CategoryTheory DisCoLean.Lawvere DisCoLean.Lawvere.Graphic

universe v u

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
vertices. -/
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

/-- Proposition 16: the UIOs with domain the right actions of a small category `C`, i.e. its
essential localizations, are its idempotent ideals, in the same order, and the empty ideal gives
the UIO to `1`, whose sheaves have one element at each object. -/
theorem uio {C : Type v} [SmallCategory C] :
    (∀ B : ObjectProperty (Cᵒᵖ ⥤ Type v), Localizations.IsEssentialLocalization B →
      ∃! I : Localizations.Ideal C, I.Idempotent ∧ B = fun X => I.IsSheaf X) ∧
    (∀ I : Localizations.Ideal C, I.Idempotent →
      Localizations.IsEssentialLocalization (fun X : Cᵒᵖ ⥤ Type v => I.IsSheaf X)) ∧
    (∀ I J : Localizations.Ideal C, I.Idempotent → J.Idempotent →
      (I ≤ J ↔ ∀ X : Cᵒᵖ ⥤ Type v, I.IsSheaf X → J.IsSheaf X)) ∧
    (GraphicIdeals.bot C).Idempotent ∧
    ∀ X : Cᵒᵖ ⥤ Type v, (GraphicIdeals.bot C).IsSheaf X ↔
      ∀ A : C, Nonempty (X.obj (Opposite.op A)) ∧ Subsingleton (X.obj (Opposite.op A)) :=
  ⟨Localizations.IsEssentialLocalization.exists_unique_ideal,
    Localizations.Ideal.isEssentialLocalization,
    Localizations.Ideal.le_iff_sheaves_le, GraphicIdeals.bot_idempotent C,
    GraphicIdeals.bot_isSheaf_iff⟩

/-- Proposition 16, corollary: the ideals of a graphic monoid `M`, a one-object category, are its
left ideals, all idempotent, in the same order, with intersections as infima and unions as
suprema, and the sheaves of the ideal of `S` are the applications `X` for which every map
`S ⟶ X` is `s ↦ x s` for a unique `x`. -/
theorem left_ideals {M : Type u} [Monoid M] [IsGraphic M] :
    (∀ (S : Set M) (hS : IsLeftIdeal S), (GraphicIdeals.ideal S hS).Idempotent) ∧
    (∀ I : Localizations.Ideal (SingleObj M),
      ∃ (S : Set M) (hS : IsLeftIdeal S), I = GraphicIdeals.ideal S hS) ∧
    (∀ (S T : Set M) (hS : IsLeftIdeal S) (hT : IsLeftIdeal T),
      GraphicIdeals.ideal S hS ≤ GraphicIdeals.ideal T hT ↔ S ⊆ T) ∧
    (∀ (S T : Set M) (hS : IsLeftIdeal S) (hT : IsLeftIdeal T) J,
      J ≤ GraphicIdeals.ideal (S ∩ T) (GraphicIdeals.inter_isLeftIdeal hS hT) ↔
        J ≤ GraphicIdeals.ideal S hS ∧ J ≤ GraphicIdeals.ideal T hT) ∧
    (∀ (S T : Set M) (hS : IsLeftIdeal S) (hT : IsLeftIdeal T) J,
      GraphicIdeals.ideal (S ∪ T) (GraphicIdeals.union_isLeftIdeal hS hT) ≤ J ↔
        GraphicIdeals.ideal S hS ≤ J ∧ GraphicIdeals.ideal T hT ≤ J) ∧
    ∀ (S : Set M) (hS : IsLeftIdeal S) (X : Type u) [MulAction Mᵐᵒᵖ X],
      (GraphicIdeals.ideal S hS).IsSheaf (GraphicIdeals.presheaf X) ↔
        GraphicToposes.IsSheaf S X :=
  ⟨GraphicIdeals.ideal_idempotent, GraphicIdeals.eq_ideal, fun _ _ => GraphicIdeals.ideal_le_iff,
    fun _ _ => GraphicIdeals.le_ideal_inter_iff, fun _ _ => GraphicIdeals.ideal_union_le_iff,
    fun S hS X _ => GraphicIdeals.isSheaf_iff S hS X⟩

end DisCoLean.Statements.Lawvere.Graphic
