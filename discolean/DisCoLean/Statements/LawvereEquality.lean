import DisCoLean.LawvereEquality
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Elements

/-! # Equality in hyperdoctrines and comprehension schema as an adjoint functor

The statements of F. William Lawvere, *Equality in hyperdoctrines and comprehension schema as an
adjoint functor* (1970), by page of the scan, the paper having no numbers. The definitions are in
`DisCoLean.LawvereEquality`.

Where the paper says "a canonical natural isomorphism", the statements here say only that an
isomorphism exists, which is weaker. Not formalised: the expected equation
`Δ_{Y^X} = ((π₁ε) δ (π₂ε))Π` of page 5, which the paper does not investigate; the hyperdoctrine of
upward-closed sets of objects (page 4); the remarks on sheaves (page 5), on profunctors as graphs
(pages 11 and 12) and on fibrations (page 3). -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open DisCoLean.LawvereEquality
open DisCoLean.Hyperdoctrine (categories families subsets)

universe w₁ w₂ v u

namespace DisCoLean.Statements.LawvereEquality

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]
  (D : ExistentialDoctrine.{w₁, w₂} T)

/-! ## Section 1: equality -/

/-- Page 5: equality is reflexive, there is a canonical proof `1_X ⟶ (Xδ) · δ_X`. -/
theorem refl (X : T) : Nonempty (𝟙_ _ ⟶ (D.subst (lift (𝟙 X) (𝟙 X))).obj (eq D X)) :=
  ⟨(D.existsAdj _).unit.app _⟩

/-- Page 6, substitutivity of equality: if substitution preserves implication, then
`δ_X ⟶ π₁ · ϕ ⇒ π₂ · ϕ` over `X × X` for every attribute `ϕ` of type `X`. -/
theorem substitutivity (h : PreservesImplication D) {X : T} (φ : D.Attr X) :
    Nonempty (eq D X ⟶ (ihom ((D.subst (fst X X)).obj φ)).obj ((D.subst (snd X X)).obj φ)) := by
  have := h (lift (𝟙 X) (𝟙 X)) ((D.subst (fst X X)).obj φ) ((D.subst (snd X X)).obj φ)
  let e₁ := substSection D (fst X X) (lift_fst (𝟙 X) (𝟙 X)) φ
  let e₂ := substSection D (snd X X) (lift_snd (𝟙 X) (𝟙 X)) φ
  exact ⟨((D.existsAdj _).homEquiv _ _).symm (MonoidalClosed.curry (fst φ (𝟙_ _)) ≫
    (ihom φ).map e₂.inv ≫ (MonoidalClosed.pre e₁.hom).app _ ≫
    inv (implComparison D (lift (𝟙 X) (𝟙 X)) _ _))⟩

/-- Page 6, Definition-Theorem: Frobenius reciprocity, condition (3), holds exactly when
substitution preserves implication, condition (2). -/
theorem frobenius_iff : FrobeniusReciprocity D ↔ PreservesImplication D := by
  constructor
  · intro h X Y f α ψ
    have : ∀ φ, IsIso ((frobeniusMorphism (D.subst f) (D.existsAdj f) α).app φ) := h f α
    have : IsIso (frobeniusMorphism (D.subst f) (D.existsAdj f) α) :=
      NatIso.isIso_of_isIso_app _
    have := expComparison_iso_of_frobeniusMorphism_iso (D.subst f) (D.existsAdj f) α
    exact inferInstanceAs (IsIso ((expComparison (D.subst f) α).app ψ))
  · intro h X Y f α φ
    have : ∀ ψ, IsIso ((expComparison (D.subst f) α).app ψ) := h f α
    have : IsIso (expComparison (D.subst f) α) := NatIso.isIso_of_isIso_app _
    have := frobeniusMorphism_iso_of_expComparison_iso (D.subst f) (D.existsAdj f) α
    exact inferInstanceAs (IsIso ((frobeniusMorphism (D.subst f) (D.existsAdj f) α).app φ))

/-- Page 7: Frobenius reciprocity holds in the hyperdoctrine of subsets. -/
theorem frobenius_subsets :
    FrobeniusReciprocity Hyperdoctrine.subsets.{u}.toExistentialDoctrine := by
  intro X Y f (α : Set Y) (φ : Set X)
  have hle : α ∩ f '' φ ⊆ f '' (f ⁻¹' α ∩ φ) := by
    rintro _ ⟨ha, x, hx, rfl⟩
    exact ⟨x, ⟨ha, hx⟩, rfl⟩
  exact ⟨⟨(homOfLE hle : (α ∩ f '' φ : Set Y) ⟶ f '' (f ⁻¹' α ∩ φ)),
    (inferInstance : Quiver.IsThin (Set Y)) _ _ |>.elim _ _,
    (inferInstance : Quiver.IsThin (Set Y)) _ _ |>.elim _ _⟩⟩

/-- Page 7: Frobenius reciprocity holds in the hyperdoctrine of families of sets. -/
theorem frobenius_families :
    FrobeniusReciprocity Hyperdoctrine.families.{u}.toExistentialDoctrine := by
  intro X Y f α φ
  have : ∀ y, IsIso ((frobenius Hyperdoctrine.families.toExistentialDoctrine f α φ).app y) := by
    intro y
    rw [isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.2
      ⟨fun p => ⟨p.2.1, (α.map (Discrete.eqToHom p.2.1.2.symm) p.1, p.2.2)⟩, ?_, ?_⟩
    · rintro ⟨⟨x, h⟩, a, b⟩
      obtain rfl : (⟨f x⟩ : Discrete Y) = y := congrArg Discrete.mk h
      exact Sigma.ext rfl (heq_of_eq (Prod.ext
        ((Families.map_eqToHom_self α ⟨f x⟩ rfl (α.map (Discrete.eqToHom rfl) a)).trans
          (Families.map_eqToHom_self α ⟨f x⟩ rfl a)) rfl))
    · rintro ⟨a, ⟨x, h⟩, b⟩
      obtain rfl : (⟨f x⟩ : Discrete Y) = y := congrArg Discrete.mk h
      exact Prod.ext ((Families.map_eqToHom_self α ⟨f x⟩ rfl
        (α.map (Discrete.eqToHom rfl) a)).trans (Families.map_eqToHom_self α ⟨f x⟩ rfl a)) rfl
  exact NatIso.isIso_of_isIso_app _

/-- In the arrow category `2 = {0 ⟶ 1}` there is no arrow `1 ⟶ 0`. -/
theorem fin_one_zero (a : (1 : Fin 2) ⟶ 0) : False := absurd (leOfHom a) (by decide)

/-- The arrow `0 ⟶ 1` of `2`. -/
def finZeroOne : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- Page 7, counterexample, on the paper's witnesses `α = (A ⟶ B)`, `ψ = (U ⟶ V)`. The paper's
labels conflict: it writes `f · ψ` as the value `U` and `(f · α ⇒ f · ψ)_1 = V^B`, yet it uses
`H¹ = 1₂`, which makes its object `1` initial in `2`. This takes that reading: `f : 1 ⟶ 2` picks
the initial object `0` of `2 = {0 ⟶ 1}`, where `(α ⇒ ψ)` is the set of natural transformations
`α ⟶ ψ`. With `α = (∅ ⟶ 1)`, the functor represented by `1`, and `ψ = (∅ ⟶ ∅)`, that set is
empty, since `1 ⟶ ∅` is, while `f · α ⇒ f · ψ = ∅^∅` is a point. At the terminal object the
comparison is `∅^1 ⟶ ∅^1`, invertible. -/
theorem categories_implComparison_not_isIso :
    ¬IsIso (implComparison categories.{0}.toExistentialDoctrine
      (Functor.fromPUnit (0 : Fin 2)).toCatHom (Y := Cat.of (Fin 2))
      (coyoneda.obj (Opposite.op (1 : Fin 2))) ((Functor.const _).obj PEmpty)) := by
  intro h
  let y : ((ihom ((categories.subst (Functor.fromPUnit (0 : Fin 2)).toCatHom).obj
      (coyoneda.obj (Opposite.op (1 : Fin 2))))).obj ((categories.subst
        (Functor.fromPUnit (0 : Fin 2)).toCatHom).obj ((Functor.const _).obj PEmpty))).obj
          ⟨⟨⟩⟩ :=
    { app := fun _ _ => TypeCat.ofHom fun a => (fin_one_zero a).elim
      naturality := fun _ _ => by ext a; exact (fin_one_zero a).elim }
  have x := (inv (implComparison categories.{0}.toExistentialDoctrine
      (Functor.fromPUnit (0 : Fin 2)).toCatHom (Y := Cat.of (Fin 2))
      (coyoneda.obj (Opposite.op (1 : Fin 2))) ((Functor.const _).obj PEmpty))).app ⟨⟨⟩⟩ y
  exact ((x.app (1 : Fin 2) finZeroOne) (𝟙 (1 : Fin 2))).elim

/-- Page 7, counterexample: substitution along the functor `1 ⟶ 2` picking `0` does not preserve
implication in the hyperdoctrine of small categories and set-valued functors, so Frobenius
reciprocity fails there. The paper's witnesses are `α = (A ⟶ B)`, `ψ = (U ⟶ V)`;
`categories_implComparison_not_isIso` states the failure on them. -/
theorem categories_not_preservesImplication :
    ¬PreservesImplication Hyperdoctrine.categories.{0}.toExistentialDoctrine := fun h =>
  categories_implComparison_not_isIso (h _ _ _)

/-- The implication comparison of the hyperdoctrine of categories, on sections: `θ` goes to
`u ↦ θ (f u)`. -/
theorem implComparison_app_app {B C : Cat.{u, u}} (f : B ⟶ C) (α ψ : categories.Attr C)
    (b b' : B) (u : b ⟶ b')
    (θ : ((categories.subst f).obj ((ihom α).obj ψ)).obj b) :
    ((implComparison categories.toExistentialDoctrine f α ψ).app b θ).app b' u =
      θ.app (f.toFunctor.obj b') (f.toFunctor.map u ≫ 𝟙 _) := by
  have hp : ∀ β γ : categories.Attr C,
      CartesianMonoidalCategory.prodComparison (categories.subst f) β γ = 𝟙 _ := by
    intro β γ; ext <;> simp <;> rfl
  ext a
  have hm : (ihom ((categories.subst f).obj α)).map
      (CartesianMonoidalCategory.prodComparison (categories.subst f) α ((ihom α).obj ψ)) =
        𝟙 _ := by
    rw [hp]; exact (ihom _).map_id _
  have hi : inv ((ihom ((categories.subst f).obj α)).map
      (CartesianMonoidalCategory.prodComparison (categories.subst f) α ((ihom α).obj ψ))) =
        𝟙 _ := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [hm]; exact Category.id_comp _
  simp only [implComparison, expComparison, mateEquiv]
  conv_lhs => simp
  rw [hi]
  rfl

/-- On a groupoid, a section of the internal hom `F ⇒ H` at `d` is fixed by its function
`F d ⟶ H d` at the identity: the proof of page 7. -/
theorem ev_bijective {G : Type u} [Category.{u} G] [IsGroupoid G] (F H : G ⥤ Type u) (d : G) :
    Function.Bijective (fun x : (F.functorHom H).obj d => x.app d (𝟙 d)) := by
  constructor
  · intro x y h
    simp only at h
    apply Functor.functorHom_ext
    intro e u
    have hx : F.map u ≫ x.app e (𝟙 d ≫ u) = x.app d (𝟙 d) ≫ H.map u := x.naturality u (𝟙 d)
    have hy : F.map u ≫ y.app e (𝟙 d ≫ u) = y.app d (𝟙 d) ≫ H.map u := y.naturality u (𝟙 d)
    rw [Category.id_comp] at hx hy
    rw [← cancel_epi (F.map u), hx, hy, h]
  · intro g
    refine ⟨⟨fun e u => F.map (inv u) ≫ g ≫ H.map u, fun {e e'} v u => ?_⟩, by simp⟩
    simp [Functor.map_inv]

/-- Page 7: in the hyperdoctrine of groupoids and permutation representations, substitution
preserves implication. Stated in the hyperdoctrine of all small categories, for a functor between
groupoids. -/
theorem groupoids_preservesImplication {B C : Cat.{u, u}} [IsGroupoid B] [IsGroupoid C]
    (f : B ⟶ C) (α ψ : Hyperdoctrine.categories.Attr C) :
    IsIso (implComparison Hyperdoctrine.categories.toExistentialDoctrine f α ψ) := by
  have : ∀ b, IsIso ((implComparison categories.toExistentialDoctrine f α ψ).app b) := by
    intro b
    rw [isIso_iff_bijective]
    have e := ev_bijective (f.toFunctor ⋙ α) (f.toFunctor ⋙ ψ) b
    refine (Function.Bijective.of_comp_iff' e
      (fun θ => (implComparison categories.toExistentialDoctrine f α ψ).app b θ)).1 ?_
    have key : (fun x : ((f.toFunctor ⋙ α).functorHom (f.toFunctor ⋙ ψ)).obj b => x.app b (𝟙 b)) ∘
        (fun θ => (implComparison categories.toExistentialDoctrine f α ψ).app b θ) =
        fun x : (α.functorHom ψ).obj (f.toFunctor.obj b) => x.app _ (𝟙 _) := by
      funext θ
      show ((implComparison categories.toExistentialDoctrine f α ψ).app b θ).app b (𝟙 b) =
        θ.app _ (𝟙 _)
      rw [implComparison_app_app]
      exact congrArg (θ.app (f.toFunctor.obj b)) (show f.toFunctor.map (𝟙 b) ≫ 𝟙 _ = 𝟙 _ by simp)
    rw [key]
    exact @ev_bijective (↑C) _ ‹IsGroupoid C› α ψ (f.toFunctor.obj b)
  exact NatIso.isIso_of_isIso_app _

/-- Page 8, the meet diagram (a): `⟨X, f⟩`, `f`, `f × Y` and the diagonal of `Y`. -/
theorem isPullback_a {X Y : T} (f : X ⟶ Y) :
    IsPullback (lift (𝟙 X) f) f (f ▷ Y) (lift (𝟙 Y) (𝟙 Y)) := by
  refine IsPullback.of_isLimit' ⟨squareA f⟩ (PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ fst X Y) (fun s => ?_) (fun s => ?_) (fun s m h₁ _ => ?_))
  · have h := congrArg (· ≫ snd Y Y) s.condition
    have h' := congrArg (· ≫ fst Y Y) s.condition
    simp only [Category.assoc, whiskerRight_snd, lift_snd, Category.comp_id, whiskerRight_fst,
      lift_fst] at h h'
    ext
    · simp
    · simp [h, h']
  · have h := congrArg (· ≫ snd Y Y) s.condition
    have h' := congrArg (· ≫ fst Y Y) s.condition
    simp only [Category.assoc, whiskerRight_snd, lift_snd, Category.comp_id, whiskerRight_fst,
      lift_fst] at h h'
    simpa using h'
  · rw [← h₁]
    simp

/-- Page 9, the meet diagram (c): `X₁ × f₂`, `f₁ × X₂`, `f₁ × Y₂` and `Y₁ × f₂`. -/
theorem isPullback_c {X₁ X₂ Y₁ Y₂ : T} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    IsPullback (X₁ ◁ f₂) (f₁ ▷ X₂) (f₁ ▷ Y₂) (Y₁ ◁ f₂) := by
  refine IsPullback.of_isLimit' ⟨whisker_exchange f₁ f₂⟩ (PullbackCone.IsLimit.mk _
    (fun s => lift (s.fst ≫ fst _ _) (s.snd ≫ snd _ _)) (fun s => ?_) (fun s => ?_)
    (fun s m h₁ h₂ => ?_))
  · have h := congrArg (· ≫ snd _ _) s.condition
    simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd] at h
    ext
    · simp
    · simp [h]
  · have h := congrArg (· ≫ fst _ _) s.condition
    simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst] at h
    ext
    · simp [h]
    · simp
  · ext
    · rw [← h₁]; simp
    · rw [← h₂]; simp

/-- Page 9, the meet diagram (b), the case `f₁ = A ⟶ 1` of (c): `A × f`, the projections and
`f`. -/
theorem isPullback_b (A : T) {X Y : T} (f : X ⟶ Y) :
    IsPullback (A ◁ f) (snd A X) (snd A Y) f := by
  refine IsPullback.of_isLimit' ⟨squareB A f⟩ (PullbackCone.IsLimit.mk _
    (fun s => lift (s.fst ≫ fst _ _) s.snd) (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_))
  · ext
    · simp
    · simp [s.condition]
  · simp
  · ext
    · rw [← h₁]; simp
    · simpa using h₂

/-- Page 9, in the proof: with Beck (a), the graph `1_X Σ⟨X, f⟩` is `π_X f ⊜ π_Y`. Weaker than the
paper: an isomorphism, not the canonical one. -/
theorem graph_eq (hB : BeckA D) {X Y : T} (f : X ⟶ Y) :
    Nonempty ((D.exists (lift (𝟙 X) f)).obj (𝟙_ _) ≅ eqOf D (fst X Y ≫ f) (snd X Y)) := by
  have hT : IsTerminal ((D.subst f).obj (𝟙_ (D.Attr Y))) :=
    isTerminalTensorUnit.isTerminalObj (D.subst f)
  have := hB f (𝟙_ _)
  have hw : f ▷ Y = lift (fst X Y ≫ f) (snd X Y) := by ext <;> simp
  exact ⟨(D.exists _).mapIso (isTerminalTensorUnit.uniqueUpToIso hT) ≪≫
    asIso (beck D (squareA f) (𝟙_ _)) ≪≫ eqToIso (by rw [hw]; rfl)⟩

/-- Page 8, Theorem: with Frobenius reciprocity and Beck (a), quantification along any term is
quantification along a projection, `ϕΣf ≅ (π_X · ϕ ∧ (π_X f ⊜ π_Y))Σπ_Y`. Weaker than the paper: an
isomorphism for each `ϕ`, neither canonical nor natural. -/
theorem exists_eq_exists_snd (hF : FrobeniusReciprocity D) (hB : BeckA D) {X Y : T}
    (f : X ⟶ Y) (φ : D.Attr X) :
    Nonempty ((D.exists f).obj φ ≅ (D.exists (snd X Y)).obj
      ((D.subst (fst X Y)).obj φ ⊗ eqOf D (fst X Y ≫ f) (snd X Y))) := by
  obtain ⟨g⟩ := graph_eq D hB f
  have := hF (lift (𝟙 X) f) ((D.subst (fst X Y)).obj φ) (𝟙_ _)
  exact ⟨eqToIso (by rw [lift_snd]) ≪≫ (D.existsComp (lift (𝟙 X) f) (snd X Y)).app φ ≪≫
    (D.exists (snd X Y)).mapIso ((D.exists _).mapIso ((ρ_ φ).symm ≪≫
      whiskerRightIso (substSection D (fst X Y) (lift_fst (𝟙 X) f) φ).symm _) ≪≫
      asIso (frobenius D _ _ _) ≪≫ whiskerLeftIso _ g)⟩

/-- Page 10, Theorem: with Frobenius reciprocity and Beck (b), quantifying independent variables
commutes with conjunction, `(α ⊠ ϕ)Σ(A × f) ≅ α ⊠ (ϕΣf)`. Weaker than the paper, which asks for a
canonical natural isomorphism: this is one isomorphism for each `α` and `ϕ`. -/
theorem exists_boxtimes (hF : FrobeniusReciprocity D) (hB : BeckB D) {A X Y : T} (f : X ⟶ Y)
    (α : D.Attr A) (φ : D.Attr X) :
    Nonempty ((D.exists (A ◁ f)).obj (boxtimes D α φ) ≅ boxtimes D α ((D.exists f).obj φ)) := by
  have := hB A f φ
  have := hF (A ◁ f) ((D.subst (fst A Y)).obj α) ((D.subst (snd A X)).obj φ)
  exact ⟨(D.exists _).mapIso (whiskerRightIso ((D.substComp (A ◁ f) (fst A Y)).symm.app α ≪≫
      eqToIso (by rw [whiskerLeft_fst])).symm _) ≪≫ asIso (frobenius D _ _ _) ≪≫
    whiskerLeftIso _ (asIso (beck D _ _))⟩

/-- Page 10, for the corollary: quantifying along the swap swaps the factors of `α ⊠ ϕ`. -/
theorem exists_swap_boxtimes {A X : T} (α : D.Attr A) (φ : D.Attr X) :
    Nonempty ((D.exists (swapIso A X).hom).obj (boxtimes D α φ) ≅ boxtimes D φ α) :=
  ⟨(existsIso D (swapIso A X)).app _ ≪≫ prodComparisonIso (D.subst (swapIso A X).inv) _ _ ≪≫
    tensorIso ((D.substComp _ _).symm.app α ≪≫ eqToIso (by simp [swapIso]))
      ((D.substComp _ _).symm.app φ ≪≫ eqToIso (by simp [swapIso])) ≪≫ swapIso _ _⟩

/-- Page 10, for the corollary: the theorem with the independent variable on the right,
`(β ⊠ ϕ)Σ(g × X) ≅ (βΣg) ⊠ ϕ`, through the swap. -/
theorem exists_boxtimes_left (hF : FrobeniusReciprocity D) (hB : BeckB D) {A B X : T}
    (g : B ⟶ A) (β : D.Attr B) (φ : D.Attr X) :
    Nonempty ((D.exists (g ▷ X)).obj (boxtimes D β φ) ≅ boxtimes D ((D.exists g).obj β) φ) := by
  obtain ⟨s₁⟩ := exists_swap_boxtimes D β φ
  obtain ⟨b⟩ := exists_boxtimes D hF hB g φ β
  obtain ⟨s₂⟩ := exists_swap_boxtimes D φ ((D.exists g).obj β)
  have hw : g ▷ X = ((swapIso B X).hom ≫ X ◁ g) ≫ (swapIso X A).hom := by ext <;> simp [swapIso]
  exact ⟨eqToIso (by rw [hw]) ≪≫ (D.existsComp _ _).app _ ≪≫
    (D.exists _).mapIso ((D.existsComp _ _).app _ ≪≫ (D.exists _).mapIso s₁ ≪≫ b) ≪≫ s₂⟩

/-- Page 10, Corollary: `(β ⊠ ϕ)Σ(g × f) ≅ (βΣg) ⊠ (ϕΣf)`. Weaker than the paper, which asks for a
canonical natural isomorphism: this is one isomorphism for each `β` and `ϕ`. -/
theorem exists_tensorHom (hF : FrobeniusReciprocity D) (hB : BeckB D) {A B X Y : T}
    (g : B ⟶ A) (f : X ⟶ Y) (β : D.Attr B) (φ : D.Attr X) :
    Nonempty ((D.exists (g ⊗ₘ f)).obj (boxtimes D β φ) ≅
      boxtimes D ((D.exists g).obj β) ((D.exists f).obj φ)) := by
  obtain ⟨l⟩ := exists_boxtimes_left D hF hB g β φ
  obtain ⟨r⟩ := exists_boxtimes D hF hB f ((D.exists g).obj β) φ
  exact ⟨eqToIso (by rw [tensorHom_def]) ≪≫ (D.existsComp _ _).app _ ≪≫
    (D.exists _).mapIso l ≪≫ r⟩

/-- Page 10, Corollary: two pairs are equal when their first components are equal and their second
components are equal, `δ_{X₁ × X₂} ≅ θ · (δ_{X₁} ⊠ δ_{X₂})`. Weaker than the paper: an isomorphism,
not the canonical one. -/
theorem eq_prod (hF : FrobeniusReciprocity D) (hB : BeckB D) (X₁ X₂ : T) :
    Nonempty (eq D (X₁ ⊗ X₂) ≅
      (D.subst (middleFour X₁ X₂)).obj (boxtimes D (eq D X₁) (eq D X₂))) := by
  let e := middleFourIso X₁ X₂
  obtain ⟨t⟩ := exists_tensorHom D hF hB (lift (𝟙 X₁) (𝟙 X₁)) (lift (𝟙 X₂) (𝟙 X₂)) (𝟙_ _) (𝟙_ _)
  have hw : lift (𝟙 (X₁ ⊗ X₂)) (𝟙 (X₁ ⊗ X₂)) ≫ e.hom =
      lift (𝟙 X₁) (𝟙 X₁) ⊗ₘ lift (𝟙 X₂) (𝟙 X₂) := by
    ext <;> simp [e, middleFourIso, middleFour]
  let one : ∀ {Y Z : T} (f : Y ⟶ Z), 𝟙_ (D.Attr Y) ≅ (D.subst f).obj (𝟙_ _) := fun f =>
    isTerminalTensorUnit.uniqueUpToIso (isTerminalTensorUnit.isTerminalObj (D.subst f))
  exact ⟨(substEquivalence D e).unitIso.app _ ≪≫ (D.subst e.hom).mapIso
    (((existsIso D e).app _).symm ≪≫ ((D.existsComp _ _).app _).symm ≪≫ eqToIso (by rw [hw]) ≪≫
      (D.exists _).mapIso ((λ_ _).symm ≪≫ tensorIso (one _) (one _)) ≪≫ t)⟩

/-- The empty category. -/
abbrev emptyCat : Cat.{0, 0} := Cat.of (Discrete PEmpty)
/-- The groupoid `G` with two isomorphic objects. -/
abbrev twoIsoCat : Cat.{0, 0} := Cat.of (Codiscrete Bool)

/-- The functor from the empty category to `G`. -/
def emptyToTwoIso : emptyCat ⟶ twoIsoCat := (Functor.empty _).toCatHom
/-- The constant endofunctor `G ⟶ G` at one of the two objects. -/
def constTwoIso (i : Bool) : twoIsoCat ⟶ twoIsoCat := ((Functor.const _).obj ⟨i⟩).toCatHom

/-- The square of page 11: the empty category over the two constant endofunctors of `G`. -/
theorem twoIsoSquare :
    emptyToTwoIso ≫ constTwoIso false = emptyToTwoIso ≫ constTwoIso true :=
  Cat.Hom.ext (CategoryTheory.Functor.ext (fun e => e.as.elim) (fun e => e.as.elim))

/-- Page 11: the empty category is the pullback of the two constant endofunctors of `G`, since
they never agree on an object. -/
theorem isPullback_twoIsoSquare :
    IsPullback emptyToTwoIso emptyToTwoIso (constTwoIso false) (constTwoIso true) := by
  have hz : ∀ (s : PullbackCone (constTwoIso false) (constTwoIso true)) (z : s.pt), False :=
    fun s z => Bool.false_ne_true (congrArg (fun F => (F.toFunctor.obj z).as) s.condition)
  let lift : ∀ s : PullbackCone (constTwoIso false) (constTwoIso true), s.pt ⟶ emptyCat :=
    fun s => Functor.toCatHom
      { obj := fun z => (hz s z).elim
        map := fun {z} => (hz s z).elim
        map_id := fun z => (hz s z).elim
        map_comp := fun {z} => (hz s z).elim }
  refine IsPullback.of_isLimit' ⟨twoIsoSquare⟩ (PullbackCone.IsLimit.mk _ lift (fun s => ?_)
    (fun s => ?_) (fun s m _ _ => ?_)) <;>
  exact Cat.Hom.ext (CategoryTheory.Functor.ext (fun z => (hz s z).elim) (fun z => (hz s z).elim))

/-- Page 11, counterexample, on the paper's square: Beck fails there at every nonempty attribute
`φ`: at any object `g` where `φ` is nonempty, the component at `g` of the deduction is not
invertible.
Quantifying along the empty category gives the empty functor, while `a · (φΣb)` contains the
image of `φ g` along the isomorphism `b ≅ a`. -/
theorem categories_beck_fails (φ : categories.{0}.Attr twoIsoCat) (g : Codiscrete Bool)
    (hφ : Nonempty (φ.obj g)) :
    ¬IsIso ((beck categories.{0}.toExistentialDoctrine twoIsoSquare φ).app g) := by
  intro h
  let u := ((categories.{0}.existsAdj (constTwoIso true)).unit.app φ).app g hφ.some
  let r := (((categories.{0}.exists (constTwoIso true)).obj φ).map
    (X := (⟨true⟩ : Codiscrete Bool)) (Y := (⟨false⟩ : Codiscrete Bool)) PUnit.unit) u
  let l := inv ((beck categories.{0}.toExistentialDoctrine twoIsoSquare φ).app g) r
  let c : (categories.{0}.exists emptyToTwoIso).obj ((categories.{0}.subst emptyToTwoIso).obj φ) ⟶
      (Functor.const _).obj PEmpty :=
    ((categories.{0}.existsAdj emptyToTwoIso).homEquiv _ _).symm
      { app := fun e => e.as.elim, naturality := fun e => e.as.elim }
  exact (c.app g l).elim

/-- Page 11, counterexample: the Beck condition fails in the hyperdoctrine of small categories,
on the square of the empty category over the two constant endofunctors of the groupoid with two
isomorphic objects. `categories_beck_fails` states the failure there at every nonempty
attribute. -/
theorem categories_not_beck :
    ¬BeckCondition Hyperdoctrine.categories.{0}.toExistentialDoctrine := by
  intro h
  let φ : categories.{0}.Attr twoIsoCat := (Functor.const _).obj PUnit
  have hb : IsIso (beck categories.{0}.toExistentialDoctrine twoIsoSquare φ) :=
    h isPullback_twoIsoSquare φ
  exact categories_beck_fails φ ⟨false⟩ ⟨PUnit.unit⟩
    ⟨⟨(@inv _ _ _ _ _ hb).app ⟨false⟩, NatTrans.congr_app (@IsIso.hom_inv_id _ _ _ _ _ hb) _,
      NatTrans.congr_app (@IsIso.inv_hom_id _ _ _ _ _ hb) _⟩⟩

/-! ## Section 2: the comprehension schema -/

/-- Page 12: `extent` is a functor on identities. -/
theorem extentMap_id {B : T} (p : Over B) : extentMap D (𝟙 p) = 𝟙 _ := by
  apply ((D.existsAdj p.hom).homEquiv _ _).injective
  rw [extentMap, Equiv.apply_symm_apply]
  exact (extentMap_id_aux D p.hom _ rfl _).trans (Adjunction.homEquiv_id _ _).symm

/-- Page 12: `extent` is a functor on composites. -/
theorem extentMap_comp {B : T} {p q r : Over B} (h : p ⟶ q) (k : q ⟶ r) :
    extentMap D (h ≫ k) = extentMap D h ≫ extentMap D k :=
  extentMap_comp_aux D h.left k.left r.hom q.hom p.hom (Over.w k) (Over.w h) _ _ _

/-- Page 13, Theorem: if equality statements have at most one proof, and a proof of `h₁ ⊜ h₂`
makes `h₁ = h₂`, then the extension of `f₁ ⊜ f₂` is the equaliser of `f₁` and `f₂`. -/
theorem equalizer (C : Comprehension D)
    (one : ∀ {E Y : T} (h₁ h₂ : E ⟶ Y), Subsingleton (𝟙_ _ ⟶ eqOf D h₁ h₂))
    (eq_of_proof : ∀ {E Y : T} (h₁ h₂ : E ⟶ Y), Nonempty (𝟙_ _ ⟶ eqOf D h₁ h₂) → h₁ = h₂)
    {X Y : T} (f₁ f₂ : X ⟶ Y) :
    ∃ w : (C.ext (eqOf D f₁ f₂)).hom ≫ f₁ = (C.ext (eqOf D f₁ f₂)).hom ≫ f₂,
      Nonempty (IsLimit (Fork.ofι _ w)) := by
  let e : ∀ {E : T} (p : E ⟶ X), (D.subst p).obj (eqOf D f₁ f₂) ≅ eqOf D (p ≫ f₁) (p ≫ f₂) :=
    fun p => (D.substComp p (lift f₁ f₂)).symm.app _ ≪≫ eqToIso (by simp only [eqOf, comp_lift])
  have sub : ∀ p : Over X, Subsingleton (extent D p ⟶ eqOf D f₁ f₂) := fun p =>
    ⟨fun a b => ((D.existsAdj p.hom).homEquiv _ _).injective ((cancel_mono (e p.hom).hom).1
      ((one (p.hom ≫ f₁) (p.hom ≫ f₂)).elim _ _))⟩
  let refl : ∀ {W : T} (h : W ⟶ Y), 𝟙_ _ ⟶ eqOf D h h := fun h =>
    (D.existsAdj h).homEquiv _ _ (toUnit _) ≫
      (D.subst h).map ((D.existsAdj (lift (𝟙 Y) (𝟙 Y))).unit.app (𝟙_ _)) ≫
      (D.substComp h _).inv.app _ ≫ eqToHom (by simp only [eqOf, eq, comp_lift, Category.comp_id])
  let c := C.ext (eqOf D f₁ f₂)
  have w : c.hom ≫ f₁ = c.hom ≫ f₂ :=
    eq_of_proof _ _ ⟨(D.existsAdj c.hom).homEquiv _ _ (C.counit _) ≫ (e c.hom).hom⟩
  let d : ∀ s : Fork f₁ f₂, extent D (Over.mk s.ι) ⟶ eqOf D f₁ f₂ := fun s =>
    ((D.existsAdj s.ι).homEquiv _ _).symm
      (refl (s.ι ≫ f₁) ≫ eqToHom (by rw [s.condition]) ≫ (e s.ι).inv)
  refine ⟨w, ⟨Fork.IsLimit.mk _ (fun s => (C.universal _ (Over.mk s.ι) (d s)).choose.left)
    (fun s => Over.w (C.universal _ (Over.mk s.ι) (d s)).choose) (fun s m hm => ?_)⟩⟩
  have := (C.universal _ (Over.mk s.ι) (d s)).choose_spec.2 (Over.homMk m hm)
    ((sub _).elim _ _)
  exact congrArg CommaMorphism.left this

/-- Page 13: the hyperdoctrine of subsets satisfies the comprehension schema, the extension of a
subset being its inclusion. -/
theorem comprehension_subsets : ∃ C : Comprehension Hyperdoctrine.subsets.{u}.toExistentialDoctrine,
    ∀ (B : Type u) (ψ : Set B), C.ext ψ = Over.mk (TypeCat.ofHom (Subtype.val : ψ → B)) := by
  refine ⟨⟨fun {B} (ψ : Set B) => Over.mk (TypeCat.ofHom (Subtype.val : ψ → B)),
    fun {B} (ψ : Set B) => homOfLE (X := Set B) (show Subtype.val '' Set.univ ⊆ ψ by
      rintro _ ⟨x, -, rfl⟩; exact x.2),
    fun {B} (ψ : Set B) p d => ?_⟩, fun _ _ => rfl⟩
  have hd : p.hom '' Set.univ ⊆ ψ := leOfHom (X := Set B) d
  refine ⟨Over.homMk (TypeCat.ofHom fun e => ⟨p.hom e, hd ⟨e, trivial, rfl⟩⟩) rfl,
    (inferInstance : Quiver.IsThin (Set B)) _ _ |>.elim _ _, fun h _ => ?_⟩
  ext e
  apply Subtype.ext
  exact congrArg (fun g => g.hom e) (Over.w h)

/-- The extension of a family `ψ` of sets indexed by `B`, the projection `Σ b, ψ b ⟶ B`
(page 13). -/
def familiesExt {B : Type u} (ψ : families.Attr B) : Over B :=
  Over.mk (TypeCat.ofHom (Sigma.fst : (Σ b : B, ψ.obj ⟨b⟩) → B))

/-- The counit `1 Σp_ψ ⟶ ψ` of families: an element over `b` of the sum is an element of `ψ`. -/
def familiesCounit {B : Type u} (ψ : families.Attr B) :
    extent families.toExistentialDoctrine (familiesExt ψ) ⟶ ψ :=
  Discrete.natTrans fun _ => TypeCat.ofHom fun p => ψ.map (Discrete.eqToHom p.1.2) p.1.1.2

/-- A term over `B` into the extension of `ψ` lands in the fibre of its base. -/
theorem families_fst_eq {B : Type u} {ψ : families.Attr B} {p : Over B}
    (h : p ⟶ familiesExt ψ) (e : p.left) :
    (h.left e).1 = p.hom e := congrArg (fun g => g.hom e) (Over.w h)

/-- The deduction `1 ⟶ p · ψ` adjoint to `extentMap h` then the counit picks, at `x`, the
element `h x` of `ψ`, transported to the fibre of `p x`. -/
theorem families_extent_counit_app {B : Type u} (ψ : families.Attr B) (p : Over B)
    (h : p ⟶ familiesExt ψ) (x : Discrete p.left) (u) :
    ((families.toExistentialDoctrine.existsAdj p.hom).homEquiv _ _
      (extentMap families.toExistentialDoctrine h ≫ familiesCounit ψ)).app x u =
      ψ.map (Discrete.eqToHom (families_fst_eq h x.as)) (h.left x.as).2 := by
  erw [Adjunction.homEquiv_naturality_right, extentMap, Equiv.apply_symm_apply]
  obtain ⟨E, ⟨⟨⟩⟩, f⟩ := p
  obtain ⟨g, r, w⟩ := h
  dsimp only at g r w x u ⊢
  obtain rfl : f = g ≫ (familiesExt ψ).hom := by simpa using w.symm
  rfl

/-- Transport along an equality of indices is heterogeneously the identity. -/
theorem families_map_heq {B : Type u} (ψ : families.Attr B) {a b : B} (hy : a = b)
    (y : ψ.obj ⟨a⟩) :
    HEq (ψ.map (Discrete.eqToHom hy) y) y := by
  subst hy
  exact heq_of_eq (Families.map_eqToHom_self ψ _ rfl y)

/-- Page 13: the hyperdoctrine of families of sets satisfies the comprehension schema, the
extension of a family being the projection from its disjoint sum, so that here comprehension is
replacement. -/
theorem comprehension_families :
    ∃ C : Comprehension Hyperdoctrine.families.{u}.toExistentialDoctrine,
    ∀ (B : Type u) (ψ : Hyperdoctrine.families.Attr B),
      C.ext ψ = Over.mk (TypeCat.ofHom (Sigma.fst : (Σ b : B, ψ.obj ⟨b⟩) → B)) := by
  refine ⟨⟨fun ψ => familiesExt ψ, fun ψ => familiesCounit ψ, fun {B} ψ p d => ?_⟩, fun _ _ => rfl⟩
  let g : p.left ⟶ (familiesExt ψ).left :=
    TypeCat.ofHom fun e => ⟨p.hom e, d.app ⟨p.hom e⟩ ⟨⟨e, rfl⟩, PUnit.unit⟩⟩
  refine ⟨Over.homMk g rfl, ?_, fun h' hh' => ?_⟩
  · apply ((families.toExistentialDoctrine.existsAdj p.hom).homEquiv _ _).injective
    refine NatTrans.ext (funext fun x => ?_)
    ext u
    refine (families_extent_counit_app ψ p (Over.homMk g rfl) x u).trans ?_
    exact Families.map_eqToHom_self ψ _ _ _
  · apply Over.OverMorphism.ext
    ext e
    have key : ψ.map (Discrete.eqToHom (families_fst_eq h' e)) (h'.left e).2 =
        d.app ⟨p.hom e⟩ ⟨⟨e, rfl⟩, PUnit.unit⟩ :=
      (families_extent_counit_app ψ p h' ⟨e⟩ PUnit.unit).symm.trans (by subst hh'; rfl)
    exact Sigma.ext (families_fst_eq h' e) ((families_map_heq ψ _ _).symm.trans (heq_of_eq key))

/-- The extension of `ψ : B ⥤ Set`, the projection from its category of elements (page 14). -/
def categoriesExt {B : Cat.{u, u}} (ψ : B ⥤ Type u) : Over B :=
  Over.mk (Functor.Elements.π ψ).toCatHom

/-- The canonical section `1 ⟶ π · ψ`, picking `x` at an element `(b, x)`. -/
noncomputable def categoriesSection {B : Cat.{u, u}} (ψ : B ⥤ Type u) :
    𝟙_ (categories.toExistentialDoctrine.Attr (categoriesExt ψ).left) ⟶
      (categories.toExistentialDoctrine.subst (categoriesExt ψ).hom).obj ψ where
  app x := TypeCat.ofHom fun _ => x.val
  naturality x y f := by ext; exact f.map_val.symm

/-- The counit `1 Σπ ⟶ ψ`, adjoint to the canonical section. -/
noncomputable def categoriesCounit {B : Cat.{u, u}} (ψ : B ⥤ Type u) :
    extent categories.toExistentialDoctrine (categoriesExt ψ) ⟶ ψ :=
  ((categories.toExistentialDoctrine.existsAdj (categoriesExt ψ).hom).homEquiv _ _).symm
    (categoriesSection ψ)

/-- A functor over `B` into the elements of `ψ` lands over its base. -/
theorem categories_fst_eq {B : Cat.{u, u}} {ψ : B ⥤ Type u} {p : Over B}
    (h : p ⟶ categoriesExt ψ) (x : p.left) :
    (h.left.toFunctor.obj x).obj = p.hom.toFunctor.obj x :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w h)) x

/-- The deduction `1 ⟶ p · ψ` adjoint to `extentMap h` then the counit picks, at `x`, the
element of `h x`, transported to `p x`. -/
theorem categories_extent_counit_app {B : Cat.{u, u}} (ψ : B ⥤ Type u) (p : Over B)
    (h : p ⟶ categoriesExt ψ)
    (x : p.left) (u) :
    ((categories.toExistentialDoctrine.existsAdj p.hom).homEquiv _ _
      (extentMap categories.toExistentialDoctrine h ≫ categoriesCounit ψ)).app x u =
      ψ.map (eqToHom (categories_fst_eq h x)) (h.left.toFunctor.obj x).val := by
  have H := homEquiv_extentMap_comp categories.toExistentialDoctrine h (categoriesCounit ψ)
  rw [categoriesCounit, Equiv.apply_symm_apply] at H
  erw [H, eqToHom_map]
  clear H
  obtain ⟨E, ⟨⟨⟩⟩, f⟩ := p
  obtain ⟨g, r, w⟩ := h
  dsimp only at g r w x u ⊢
  obtain rfl : f = g ≫ (categoriesExt ψ).hom := by simpa using w.symm
  rfl

/-- A transport in the category of elements is a transport of the underlying objects. -/
theorem elements_eqToHom_hom {B : Cat.{u, u}} {ψ : B ⥤ Type u} {x y : ψ.Elements}
    (h : x = y) : (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h
  rfl

/-- Transport along an equality of an object with itself is the identity. -/
theorem categories_map_eqToHom_self {B : Cat.{u, u}} (ψ : B ⥤ Type u) {a : B} (h : a = a)
    (y : ψ.obj a) :
    ψ.map (eqToHom h) y = y := by
  simp

/-- Page 14, Theorem: the hyperdoctrine of small categories satisfies the comprehension schema,
the extension of `ψ : B ⥤ Set` being the op-fibration with discrete fibres of `ψ`, its category of
elements. -/
theorem comprehension_categories :
    ∃ C : Comprehension Hyperdoctrine.categories.{u}.toExistentialDoctrine,
    ∀ (B : Cat.{u, u}) (ψ : B ⥤ Type u),
      C.ext (B := B) ψ = Over.mk (Functor.Elements.π ψ).toCatHom := by
  refine ⟨⟨fun ψ => categoriesExt ψ, fun ψ => categoriesCounit ψ, fun {B} ψ p d => ?_⟩,
    fun _ _ => rfl⟩
  let d' := (categories.toExistentialDoctrine.existsAdj p.hom).homEquiv _ _ d
  let G : p.left ⥤ (categoriesExt ψ).left :=
    { obj e := ⟨d'.app e PUnit.unit⟩
      map {e e'} f := ⟨p.hom.toFunctor.map f,
        (ConcreteCategory.congr_hom (d'.naturality f) PUnit.unit).symm⟩
      map_id e := Functor.Elements.hom_ext (p.hom.toFunctor.map_id e)
      map_comp f g := Functor.Elements.hom_ext (p.hom.toFunctor.map_comp f g) }
  refine ⟨Over.homMk G.toCatHom rfl, ?_, fun h' hh' => ?_⟩
  · apply ((categories.toExistentialDoctrine.existsAdj p.hom).homEquiv _ _).injective
    refine NatTrans.ext (funext fun x => ?_)
    ext u
    exact (categories_extent_counit_app ψ p (Over.homMk G.toCatHom rfl) x u).trans
      (categories_map_eqToHom_self ψ _ _)
  · have key : ∀ e, ψ.map (eqToHom (categories_fst_eq h' e)) (h'.left.toFunctor.obj e).val =
        d'.app e PUnit.unit := fun e =>
      (categories_extent_counit_app ψ p h' e PUnit.unit).symm.trans (by subst hh'; rfl)
    have hobj : ∀ e, h'.left.toFunctor.obj e = G.obj e := fun e =>
      Functor.Elements.ext _ _ (categories_fst_eq h' e) (key e)
    apply Over.OverMorphism.ext
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext hobj fun e e' f => Functor.Elements.hom_ext ?_
    erw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, elements_eqToHom_hom,
      elements_eqToHom_hom]
    exact Functor.congr_hom (congrArg Cat.Hom.toFunctor (Over.w h')) f

/-- Page 14, Corollary: the category of elements of a functor on a groupoid is a groupoid, the
covering groupoid of a permutation representation. Weaker than the paper: the corollary also says
the groupoid hyperdoctrine satisfies comprehension, and only this step is stated, Mathlib having no
cartesian closed category of groupoids. -/
theorem elements_isGroupoid {B : Type u} [Category.{u} B] [IsGroupoid B] (ψ : B ⥤ Type u) :
    IsGroupoid ψ.Elements := by
  refine ⟨fun {p q} g => ⟨⟨⟨inv g.hom, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [← g.map_val, ← types_comp_apply (ψ.map g.hom) (ψ.map (inv g.hom)), ← ψ.map_comp,
      IsIso.hom_inv_id, ψ.map_id, types_id_apply]
  · exact Functor.Elements.hom_ext (IsIso.hom_inv_id g.hom)
  · exact Functor.Elements.hom_ext (IsIso.inv_hom_id g.hom)

end DisCoLean.Statements.LawvereEquality
