import DisCoLean.Lawvere.GraphicToposes

/-! # Aufhebung and dimension of graphic monoids

Lawvere, *Display of graphics and their applications* (1989), pp. 67–69, for the applications of
a graphic monoid `M` and its left ideals `S`, whose sheaves and skeleta are those of
`DisCoLean.Lawvere.GraphicToposes`. The paper's applications are finite; here they are all the
right actions of `M` on a type:

* `S ≪ T`, `T` resolves the opposites of `S`, when every `S`-skeletal application is a `T`-sheaf;
  the Aufhebung `S'` of `S` is the smallest left ideal `T ⊇ S` with `S ≪ T`;
* `(-∞)' = 0`: the Aufhebung of the empty ideal is the ideal `T₀` of constants;
* Proposition 17, `0' = 1`: `T₀ ≪ T` iff `T` is connected, so `T₁ = T₀'` is the smallest connected
  left ideal; a left ideal containing a connected one is connected. The paper assumes at least two
  constants; one is enough here, but then `T₀'` can be `T₀`, as in the free graphic monoid on one
  letter. The description of `T₀ ≪ T` through the components functor `π₀` is not stated;
* the dimension of `M`: the number of steps of `Tₙ₊₁ = Tₙ'` from `T₀` up to `M`, counted to the
  first step that reaches `M`. The Aufhebung is unique when it exists; that it always exists is
  not proved;
* Proposition 18: the free graphic monoid on `k ≥ 2` generators has dimension `1`.

Proposition 16, that the left ideals are the idempotent ideals and so, by Theorem 4.4 of Kelly and
Lawvere, the essential localizations, is `Localizations.isLeftIdeal_iff_idempotent_ideal`. The
levels of `DisCoLean.Level` these ideals give are not built. -/

open scoped RightActions

universe u

namespace DisCoLean.Lawvere.Dimension

open Graphic GraphicToposes

variable {M : Type u} [Monoid M] [IsGraphic M]

/-- An application is `S`-skeletal when it is its own `S`-skeleton, `X = X · S`. -/
def IsSkeletal (S : Set M) (X : Type*) [MulAction Mᵐᵒᵖ X] : Prop := ∀ x : X, ∃ s ∈ S, x <• s = x

/-- `S ≪ T`: `T` resolves the opposites of `S`, every `S`-skeletal application is a `T`-sheaf. -/
def Resolves (S T : Set M) : Prop :=
  ∀ (X : Type u) [MulAction Mᵐᵒᵖ X], IsSkeletal S X → IsSheaf T X

/-- `T` is the Aufhebung `S'` of `S`: the smallest left ideal containing `S` that resolves its
opposites. -/
def IsAufhebungOf (S T : Set M) : Prop :=
  IsLeftIdeal T ∧ S ⊆ T ∧ Resolves S T ∧
    ∀ T', IsLeftIdeal T' → S ⊆ T' → Resolves S T' → T ⊆ T'

/-- An Aufhebung is unique. -/
theorem IsAufhebungOf.unique {S T T' : Set M} (h : IsAufhebungOf S T) (h' : IsAufhebungOf S T') :
    T = T' :=
  le_antisymm (h.2.2.2 T' h'.1 h'.2.1 h'.2.2.1) (h'.2.2.2 T h.1 h.2.1 h.2.2.1)

/-- The trivial action, of a discrete application. -/
abbrev trivialAction (M : Type u) [Monoid M] (X : Type*) : MulAction Mᵐᵒᵖ X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `T₀`, the constants, the codiscrete level, i.e. dimension `0`. -/
def constants (M : Type u) [Monoid M] : Set M := {c | IsConstant c}

theorem constants_isLeftIdeal : IsLeftIdeal (constants M) := fun a _ hc => hc.mul_left a

/-- `(-∞)' = 0`: `∅ ≪ T` iff `T` is non-empty, so the Aufhebung of non-being versus pure being is
the ideal of constants, when there is one. -/
theorem resolves_empty_iff (T : Set M) : Resolves ∅ T ↔ T.Nonempty := by
  constructor
  · intro h
    by_contra hT
    rw [Set.not_nonempty_iff_eq_empty] at hT
    subst hT
    letI := trivialAction M (ULift.{u} PEmpty)
    obtain ⟨z, -⟩ := h (ULift.{u} PEmpty) (fun x => x.down.elim) (fun _ ht => ht.elim)
      fun _ ht => ht.elim
    exact z.down.elim
  · rintro ⟨t, ht⟩ X _ hX f -
    exact absurd (hX (f t ht)) (by simp)

theorem isAufhebungOf_empty (hc : (constants M).Nonempty) : IsAufhebungOf ∅ (constants M) :=
  ⟨constants_isLeftIdeal, Set.empty_subset _, (resolves_empty_iff _).2 hc,
    fun _ hT' _ h' c hc' => IsConstant.mem hc' hT' ((resolves_empty_iff _).1 h')⟩

/-- An element of a `T₀`-skeletal application, fixed by some constant, is fixed by everything:
`T₀`-skeletal means discrete. -/
theorem fixed_of_constant {X : Type*} [MulAction Mᵐᵒᵖ X] {x : X} {c : M} (hc : IsConstant c)
    (hx : x <• c = x) (m : M) : x <• m = x := by
  rw [← hx, ← act_mul, hc]

/-- Proposition 17, `0' = 1`: when `M` has a constant, `T₀ ≪ T` iff the left ideal `T` is
connected as a right application of `M`. -/
theorem resolves_constants_iff (hc : (constants M).Nonempty) {T : Set M} (hT : IsLeftIdeal T) :
    Resolves (constants M) T ↔ IsConnected T := by
  have hTr := hT.isRightIdeal
  constructor
  · intro h
    letI := trivialAction M (ULift.{u} Prop)
    obtain ⟨c, hc⟩ := hc
    have hsk : IsSkeletal (constants M) (ULift.{u} Prop) := fun x => ⟨c, hc, rfl⟩
    have hne : T.Nonempty := by
      by_contra hT0
      rw [Set.not_nonempty_iff_eq_empty] at hT0
      subst hT0
      obtain ⟨z, -, hz⟩ := h _ hsk (fun _ ht => ht.elim) fun _ ht => ht.elim
      have h₁ := hz ⟨True⟩ fun _ ht => ht.elim
      have h₂ := hz ⟨False⟩ fun _ ht => ht.elim
      exact (show True = False from congrArg ULift.down (h₁.trans h₂.symm)) ▸ trivial
    refine ⟨hne, fun x hx y hy => ?_⟩
    let R := fun u v : M => u ∈ T ∧ v ∈ T ∧ ∃ m, v = u * m
    obtain ⟨z, hz, -⟩ := h _ hsk (fun t _ => ⟨Relation.EqvGen R x t⟩) fun t ht m htm => by
      show (⟨Relation.EqvGen R x (t * m)⟩ : ULift Prop) = ⟨Relation.EqvGen R x t⟩
      congr 1
      exact propext ⟨fun h' => h'.trans _ _ _ (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨ht, htm, m, rfl⟩)),
        fun h' => h'.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨ht, htm, m, rfl⟩)⟩
    have ex := congrArg ULift.down (hz x hx)
    have ey := congrArg ULift.down (hz y hy)
    exact (ey.trans ex.symm).mpr (Relation.EqvGen.refl x)
  · rintro ⟨⟨t₀, ht₀⟩, hconn⟩ X _ hX f hf
    have hfix : ∀ (x : X) (m : M), x <• m = x := fun x m => by
      obtain ⟨c, hc, hxc⟩ := hX x
      exact fixed_of_constant hc hxc m
    have hconst : ∀ t (ht : t ∈ T), f t ht = f t₀ ht₀ := by
      intro t ht
      have key : ∀ u v, Relation.EqvGen (fun u v => u ∈ T ∧ v ∈ T ∧ ∃ m, v = u * m) u v →
          (u ∈ T ↔ v ∈ T) ∧ ∀ (hu : u ∈ T) (hv : v ∈ T), f u hu = f v hv := by
        intro u v huv
        induction huv with
        | rel u v h =>
          obtain ⟨hu, hv, m, rfl⟩ := h
          exact ⟨iff_of_true hu hv, fun _ _ => ((hf u hu m hv).trans (hfix _ m)).symm⟩
        | refl => exact ⟨Iff.rfl, fun _ _ => rfl⟩
        | symm _ _ _ ih => exact ⟨ih.1.symm, fun hu hv => (ih.2 hv hu).symm⟩
        | trans u v w _ _ ih₁ ih₂ =>
          exact ⟨ih₁.1.trans ih₂.1, fun hu hw => (ih₁.2 hu (ih₁.1.1 hu)).trans
            (ih₂.2 (ih₁.1.1 hu) hw)⟩
      exact (key t t₀ (hconn t ht t₀ ht₀)).2 ht ht₀
    refine ⟨f t₀ ht₀, fun t ht => (hconst t ht).trans (hfix _ t).symm, fun z hz => ?_⟩
    rw [hz t₀ ht₀, hfix]

/-- p. 69: a left ideal which contains a connected left ideal is itself connected. -/
theorem IsConnected.mono {T T' : Set M} (hT : IsConnected T) (hTl : IsLeftIdeal T)
    (h : T ⊆ T') : IsConnected T' := by
  obtain ⟨⟨t₀, ht₀⟩, hconn⟩ := hT
  refine ⟨⟨t₀, h ht₀⟩, fun x hx y hy => ?_⟩
  let R' := fun u v : M => u ∈ T' ∧ v ∈ T' ∧ ∃ m, v = u * m
  have lift : ∀ u v, Relation.EqvGen (fun u v => u ∈ T ∧ v ∈ T ∧ ∃ m, v = u * m) u v →
      Relation.EqvGen R' u v :=
    fun u v huv => Relation.EqvGen.mono (fun a b (hab : a ∈ T ∧ b ∈ T ∧ ∃ m, b = a * m) =>
      (⟨h hab.1, h hab.2.1, hab.2.2⟩ : R' a b)) u v huv
  have step : ∀ z ∈ T', Relation.EqvGen R' z (z * t₀) := fun z hz =>
    Relation.EqvGen.rel _ _ ⟨hz, h (hTl z t₀ ht₀), t₀, rfl⟩
  exact ((step x hx).trans _ _ _ (lift _ _ (hconn _ (hTl x t₀ ht₀) _ (hTl y t₀ ht₀)))).trans _ _ _
    (Relation.EqvGen.symm _ _ (step y hy))

/-- Proposition 17: `T₁ = T₀'` is characterised as the smallest left ideal of `M` which is
connected as a right application of `M`. -/
theorem isAufhebungOf_constants_iff (hc : (constants M).Nonempty) (T : Set M) :
    IsAufhebungOf (constants M) T ↔
      IsLeftIdeal T ∧ IsConnected T ∧ ∀ T', IsLeftIdeal T' → IsConnected T' → T ⊆ T' := by
  constructor
  · rintro ⟨hT, -, hres, hmin⟩
    refine ⟨hT, (resolves_constants_iff hc hT).1 hres, fun T' hT' hconn => hmin T' hT' ?_ ?_⟩
    · exact fun c hc' => IsConstant.mem hc' hT' hconn.1
    · exact (resolves_constants_iff hc hT').2 hconn
  · rintro ⟨hT, hconn, hmin⟩
    refine ⟨hT, fun c hc' => IsConstant.mem hc' hT hconn.1,
      (resolves_constants_iff hc hT).2 hconn, fun T' hT' _ hres => ?_⟩
    exact hmin T' hT' ((resolves_constants_iff hc hT').1 hres)

/-- The dimension of `M` is `n` when the Aufhebungen `T₀` (the constants), `Tᵢ₊₁ = Tᵢ'` reach the
whole of `M` first at the `n`-th step (p. 69). -/
def HasDimension (M : Type u) [Monoid M] [IsGraphic M] (n : ℕ) : Prop :=
  ∃ T : ℕ → Set M, T 0 = constants M ∧ (∀ i < n, IsAufhebungOf (T i) (T (i + 1))) ∧
    T n = Set.univ ∧ ∀ i < n, T i ≠ Set.univ

/-- The dimension is well defined. -/
theorem HasDimension.unique {n m : ℕ} (hn : HasDimension M n) (hm : HasDimension M m) : n = m := by
  obtain ⟨T, h₀, hs, hu, hne⟩ := hn
  obtain ⟨T', h₀', hs', hu', hne'⟩ := hm
  have agree : ∀ i, i ≤ n → i ≤ m → T i = T' i := by
    intro i
    induction i with
    | zero => exact fun _ _ => h₀.trans h₀'.symm
    | succ i ih =>
      intro hi hi'
      have := ih (by omega) (by omega)
      exact (hs i (by omega)).unique (this ▸ hs' i (by omega))
  by_contra hnm
  rcases Nat.lt_or_gt_of_ne hnm with h | h
  · exact hne' n h ((agree n le_rfl h.le).symm.trans hu)
  · exact hne m h ((agree m h.le le_rfl).trans hu')

/-- In a graphic monoid, `M ∖ {1}` is a left ideal: `m x = 1` forces `m = x = 1`. -/
theorem isLeftIdeal_ne_one : IsLeftIdeal {x : M | x ≠ 1} := by
  intro m x hx hmx
  apply hx
  have hm : m = 1 := by
    calc m = m * x * m := by rw [hmx, one_mul]
      _ = 1 := by rw [mul_mul_self, hmx]
  rw [hm, one_mul] at hmx
  exact hmx

/-- Corollary of Proposition 17: if `M ∖ {1}` is not connected, `M` is one-dimensional (when it has
a constant and `1` is not one). -/
theorem hasDimension_one (hc : (constants M).Nonempty) (h1 : ¬ IsConstant (1 : M))
    (h : ¬ IsConnected {x : M | x ≠ 1}) : HasDimension M 1 := by
  refine ⟨fun i => if i = 0 then constants M else Set.univ, rfl, fun i hi => ?_, rfl,
    fun i hi => ?_⟩
  · obtain rfl : i = 0 := by omega
    simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [isAufhebungOf_constants_iff hc]
    refine ⟨fun _ _ _ => trivial, ⟨⟨1, trivial⟩, fun x _ y _ => ?_⟩, fun T' hT' hconn => ?_⟩
    · have r : ∀ z, Relation.EqvGen (fun u v : M => u ∈ Set.univ ∧ v ∈ Set.univ ∧ ∃ m, v = u * m)
          1 z := fun z => Relation.EqvGen.rel _ _ ⟨trivial, trivial, z, (one_mul z).symm⟩
      exact (Relation.EqvGen.symm _ _ (r x)).trans _ _ _ (r y)
    · by_contra hsub
      have h1T : (1 : M) ∉ T' := fun h1' =>
        hsub fun m _ => by simpa using hT' m 1 h1'
      exact h (IsConnected.mono hconn hT' fun x hx hx1 => h1T (hx1 ▸ hx))
  · obtain rfl : i = 0 := by omega
    intro hu
    have : (1 : M) ∈ constants M := by
      have hu' : constants M = Set.univ := by simpa using hu
      rw [hu']; trivial
    exact h1 this

/-- Proposition 18: the free graphic monoid on `k ≥ 2` generators has dimension `1`. -/
theorem freeGraphic_hasDimension_one {α : Type u} [Fintype α] [DecidableEq α] {a b : α}
    (hab : a ≠ b) : HasDimension (FreeGraphic α) 1 := by
  refine hasDimension_one (exists_isConstant (M := FreeGraphic α)) (fun h1 => ?_)
    (FreeGraphic.not_isConnected a b hab)
  have := congrArg FreeGraphic.val (h1 (FreeGraphic.of a))
  simp [FreeGraphic.of] at this

end DisCoLean.Lawvere.Dimension
