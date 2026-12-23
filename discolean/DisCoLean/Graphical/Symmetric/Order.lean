import DisCoLean.Graphical.Symmetric.Term

/-!
# Running the boxes of a diagram one after the other

With no trace, the boxes of a diagram can be put in an order that its wires allow,
and the diagram names a morphism by running them in this order. `Run A ν l B μ m`
says that `m` starts from the wires of `A`, runs the boxes `l` in turn and ends
with the wires of `B`, each wire having a name that `ν` and `μ` give. Names say which
wire a box takes, so no permutation has to be recorded.

The main result, `Run.unique`, is that the order does not matter: two boxes in a row
with no wire between them can be exchanged (`Run.swap`), so any box whose inputs are
there at the start can run first (`Run.front`).
-/

namespace DisCoLean.Graphical.Symmetric

open CategoryTheory MonoidalCategory

universe u v u' v'

/-! ### Structural terms given by some of their wires -/

section Structural

  variable {α : Type u} {K R R' : Obj α}

  /-- Some of the wires of an object term can be put first. -/
  theorem exists_front (i : K.Wire → R.Wire) (hi : Function.Injective i)
      (hl : ∀ w, R.label (i w) = K.label w) :
      ∃ (R' : Obj α) (t : Sym R (.tensor K R')), ∀ w, t.perm (i w) = .inl w := by
    classical
    obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin {r // r ∉ Set.range i}
    obtain ⟨R', e, he⟩ := Obj.exists_label n fun j => R.label (c.symm j)
    let p : R.Wire ≃ K.Wire ⊕ R'.Wire := (Equiv.Set.sumCompl (Set.range i)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective i hi).symm (c.trans e.symm))
    have hp : ∀ w, p (i w) = .inl w := by
      intro w
      change Sum.map _ _ ((Equiv.Set.sumCompl (Set.range i)).symm (i w)) = _
      rw [Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self w)]
      exact congrArg Sum.inl ((Equiv.ofInjective i hi).symm_apply_apply w)
    have hq : ∀ w, R.label (p.symm w) = (Obj.tensor K R').label w := by
      rintro (w | w)
      · change R.label (p.symm (.inl w)) = K.label w
        rw [← hp w, p.symm_apply_apply]; exact hl w
      · refine Eq.trans ?_ (he w).symm
        change R.label (Equiv.Set.sumCompl _ (.inr (c.symm (e w)))) = _
        rw [Equiv.Set.sumCompl_apply_inr]
    obtain ⟨t, ht⟩ := Sym.exists_perm (X := R) (Y := .tensor K R') p fun w =>
      (hq (p w)).symm.trans (congrArg R.label (p.symm_apply_apply w))
    exact ⟨R', t, fun w => (Equiv.congr_fun ht (i w)).trans (hp w)⟩

  theorem label_symm {X Y : Obj α} (s : Sym X Y) (w : Y.Wire) : X.label (s.perm.symm w) = Y.label w :=
    (s.label_perm _).symm.trans (congrArg Y.label (s.perm.apply_symm_apply w))

  /-- Names that a structural term keeps, backwards. -/
  theorem names_symm {E : Type} {X Y : Obj α} {ν : X.Wire → E} {μ : Y.Wire → E} {s : Sym X Y}
      (h : ∀ w, μ (s.perm w) = ν w) (w : Y.Wire) : ν (s.perm.symm w) = μ w :=
    (h _).symm.trans (congrArg μ (s.perm.apply_symm_apply w))

  theorem perm_inv_apply {X Y : Obj α} (s : Sym X Y) (w : Y.Wire) :
      s.inv.perm w = s.perm.symm w := by rw [s.perm_inv]

  /-- A structural term that keeps the first wires permutes the others. -/
  theorem exists_rest (z : Sym (.tensor K R) (.tensor K R')) (h : ∀ w, z.perm (.inl w) = .inl w) :
      ∃ z' : Sym R R', z.perm = (Sym.whiskerLeft K z').perm := by
    have h1 : ∀ w, ∃ w', z.perm (.inr w) = .inr w' := by
      intro w
      rcases hw : z.perm (.inr w) with v | w'
      · exact absurd (z.perm.injective (hw.trans (h v).symm)) Sum.inr_ne_inl
      · exact ⟨w', rfl⟩
    choose q hq using h1
    have bij : Function.Bijective q := by
      refine ⟨fun a b e => Sum.inr_injective (z.perm.injective
        ((hq a).trans ((congrArg Sum.inr e).trans (hq b).symm))), fun w' => ?_⟩
      rcases hw : z.perm.symm (.inr w') with v | w
      · exact absurd ((h v).symm.trans (z.perm.symm_apply_eq.1 hw).symm) Sum.inl_ne_inr
      · exact ⟨w, Sum.inr_injective ((hq w).symm.trans (z.perm.symm_apply_eq.1 hw).symm)⟩
    obtain ⟨z', hz⟩ := Sym.exists_perm (Equiv.ofBijective q bij) fun w =>
      (congrArg (Obj.tensor K R').label (hq w)).symm.trans (z.label_perm (.inr w))
    refine ⟨z', Equiv.ext ?_⟩
    rintro (w | w)
    · exact h w
    · refine (hq w).trans (congrArg Sum.inr ?_)
      rw [hz]; rfl

  /-- The swap of the first two of three object terms. -/
  def swapFirst (X Y Z : Obj α) : Sym (.tensor X (.tensor Y Z)) (.tensor Y (.tensor X Z)) :=
    .comp (.assocInv X Y Z) (.comp (.whiskerRight (.braid X Y) Z) (.assoc Y X Z))

end Structural

/-! ### Runs -/

section Plain

  variable {D : Type u'} [Category.{v'} D] {V W X Y Z : D}

  theorem comp_run (a : V ⟶ W) (b : W ⟶ X) (c : X ⟶ Y) (d : Y ⟶ Z) :
      (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by simp only [Category.assoc]

  theorem whisker_run [MonoidalCategory D] {R : D} (s : V ⟶ W ⊗ R) (g : W ⟶ X) (m : X ⊗ R ⟶ Y) (C : D) :
      (s ▷ C ≫ (α_ W R C).hom) ≫ g ▷ (R ⊗ C) ≫ (α_ X R C).inv ≫ m ▷ C = (s ≫ g ▷ R ≫ m) ▷ C := by
    simp only [comp_whiskerRight, Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc]

end Plain

/-- A box, with names for the wires at its inputs and at its outputs. -/
structure Event (S : Signature.{u, v}) (E : Type) where
  box : S.Box
  src : (S.dom box).Wire → E
  out : (S.cod box).Wire → E

variable {S : Signature.{u, v}} {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  [SymmetricCategory D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {E : Type}

/-- The morphism that starts from the wires `ν` of `A`, runs the boxes in turn, each on
the wires that it names, and ends with the wires `μ` of `B`. -/
inductive Run : (A : Obj S.Ob) → (A.Wire → E) → List (Event S E) → (B : Obj S.Ob) → (B.Wire → E) →
    (A.eval F ⟶ B.eval F) → Prop
  | nil {A B : Obj S.Ob} {ν : A.Wire → E} {μ : B.Wire → E} (s : Sym A B)
      (h : ∀ w, μ (s.perm w) = ν w) : Run A ν [] B μ (s.eval F)
  | cons {A B R : Obj S.Ob} {ν : A.Wire → E} {μ : B.Wire → E} {l : List (Event S E)} (e : Event S E)
      (ρ : R.Wire → E) (s : Sym A (.tensor (S.dom e.box) R))
      (h : ∀ w, Sum.elim e.src ρ (s.perm w) = ν w) {m : (Obj.tensor (S.cod e.box) R).eval F ⟶ B.eval F}
      (r : Run (.tensor (S.cod e.box) R) (Sum.elim e.out ρ) l B μ m) :
      Run A ν (e :: l) B μ (s.eval F ≫ G e.box ▷ R.eval F ≫ m)

namespace Run

  variable {F G} {A A' B B' C : Obj S.Ob} {ν : A.Wire → E} {ν' : A'.Wire → E} {μ : B.Wire → E}
    {μ' : B'.Wire → E} {κ γ : C.Wire → E} {l l' : List (Event S E)} {m m' : A.eval F ⟶ B.eval F}

  theorem cast (r : Run F G A ν l B μ m) (h : m = m') : Run F G A ν l B μ m' := h ▸ r

  /-- A structural term before a run. -/
  theorem pre (r : Run F G A ν l B μ m) (s : Sym A' A) (h : ∀ w, ν (s.perm w) = ν' w) :
      Run F G A' ν' l B μ (s.eval F ≫ m) := by
    cases r with
    | nil t ht => exact .nil (.comp s t) fun w => (ht _).trans (h w)
    | cons e ρ t ht r =>
      exact (Run.cons e ρ (.comp s t) (fun w => (ht _).trans (h w)) r).cast (Category.assoc _ _ _)

  /-- A structural term after a run. -/
  theorem post (r : Run F G A ν l B μ m) (s : Sym B B') (h : ∀ w, μ' (s.perm w) = μ w) :
      Run F G A ν l B' μ' (m ≫ s.eval F) := by
    induction r with
    | nil t ht => exact .nil (.comp t s) fun w => (h _).trans (ht w)
    | cons e ρ t ht r ih => exact (Run.cons e ρ t ht (ih s h)).cast (comp_run _ _ _ _).symm

  /-- One run after the other. -/
  theorem append {m' : B.eval F ⟶ C.eval F} (r : Run F G A ν l B μ m) (r' : Run F G B μ l' C κ m') :
      Run F G A ν (l ++ l') C κ (m ≫ m') := by
    induction r with
    | nil s h => exact r'.pre s h
    | cons e ρ s h r ih => exact (Run.cons e ρ s h (ih r')).cast (comp_run _ _ _ _).symm

  /-- A run beside wires that it leaves alone, on the right. -/
  theorem whiskerRight (r : Run F G A ν l B μ m) (γ : C.Wire → E) :
      Run F G (.tensor A C) (Sum.elim ν γ) l (.tensor B C) (Sum.elim μ γ) (m ▷ C.eval F) := by
    induction r with
    | nil s h => exact .nil (.whiskerRight s C) (by rintro (w | w); exacts [h w, rfl])
    | @cons A B R ν μ l e ρ s h m r ih =>
      refine (Run.cons e (R := .tensor R C) (Sum.elim ρ γ) (.comp (.whiskerRight s C) (.assoc _ R C)) ?_
        (ih.pre (.assocInv _ R C) ?_)).cast ?_
      · rintro (w | w)
        · refine Eq.trans ?_ (h w)
          change Sum.elim e.src (Sum.elim ρ γ) (Equiv.sumAssoc _ _ _ (.inl (s.perm w))) = _
          rcases s.perm w with _ | _ <;> rfl
        · rfl
      · rintro (w | w | w) <;> rfl
      · exact whisker_run _ _ _ _

  /-- A run beside wires that it leaves alone, on the left. -/
  theorem whiskerLeft (r : Run F G A ν l B μ m) (γ : C.Wire → E) :
      Run F G (.tensor C A) (Sum.elim γ ν) l (.tensor C B) (Sum.elim γ μ) (C.eval F ◁ m) := by
    refine (((r.whiskerRight γ).post (.braid B C) ?_).pre (.braid C A) ?_).cast ?_
    · rintro (w | w) <;> rfl
    · rintro (w | w) <;> rfl
    · change (β_ _ _).hom ≫ m ▷ C.eval F ≫ (β_ _ _).hom = _
      rw [BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc]

end Run

/-! ### The order of the boxes -/

section Swap

  variable {X X' Y Y' Z : D}

  /-- The swap of the first two of three objects. -/
  def swapObj (X Y Z : D) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

  theorem swapObj_natural (f : Y ⟶ Y') :
      swapObj X Y Z ≫ f ▷ (X ⊗ Z) = X ◁ (f ▷ Z) ≫ swapObj X Y' Z := by
    simp only [swapObj, Category.assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_right]
    monoidal

  theorem swapObj_swapObj : swapObj X Y Z ≫ swapObj Y X Z = 𝟙 _ := by
    simp only [swapObj, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry]
    monoidal

  /-- Two boxes on different wires can be exchanged. -/
  theorem swapObj_exchange (f : X ⟶ X') (g : Y ⟶ Y') :
      swapObj X Y Z ≫ g ▷ (X ⊗ Z) ≫ swapObj Y' X Z ≫ f ▷ (Y' ⊗ Z) =
        f ▷ (Y ⊗ Z) ≫ swapObj X' Y Z ≫ g ▷ (X' ⊗ Z) ≫ swapObj Y' X' Z := by
    rw [← Category.assoc, swapObj_natural, Category.assoc, reassoc_of% (swapObj_swapObj (X := X)),
      ← Category.assoc (swapObj X' Y Z), swapObj_natural, Category.assoc, swapObj_swapObj,
      Category.comp_id, whisker_exchange]

  theorem exchange_run {A R R₂ M : D} (s : A ⟶ X ⊗ R) (t : R ⟶ Y ⊗ Z) (f : X ⟶ X') (g : Y ⟶ Y')
      (z : X' ⊗ Z ⟶ R₂) (m : Y' ⊗ R₂ ⟶ M) :
      (s ≫ X ◁ t ≫ swapObj X Y Z) ≫ g ▷ (X ⊗ Z) ≫ swapObj Y' X Z ≫ f ▷ (Y' ⊗ Z) ≫
        (swapObj X' Y' Z ≫ Y' ◁ z) ≫ m =
      s ≫ f ▷ R ≫ (X' ◁ t ≫ swapObj X' Y Z ≫ Y ◁ z) ≫ g ▷ R₂ ≫ m := by
    simp only [Category.assoc]
    rw [reassoc_of% (swapObj_exchange (Z := Z) f g), reassoc_of% (swapObj_swapObj (X := Y')),
      whisker_exchange_assoc, whisker_exchange_assoc]

  omit [SymmetricCategory D] in
  theorem unique_run {A R R' M : D} (s : A ⟶ X ⊗ R) (f : X ⟶ X') (z : R ⟶ R') (m : X' ⊗ R' ⟶ M) :
      s ≫ f ▷ R ≫ X' ◁ z ≫ m = (s ≫ X ◁ z) ≫ f ▷ R' ≫ m := by
    rw [Category.assoc, whisker_exchange_assoc]

end Swap

/-- Two boxes that share no name. -/
def Apart (e e' : Event S E) : Prop :=
  (∀ v v', e.out v ≠ e'.out v') ∧ ∀ v v', e.src v ≠ e'.src v'

/-- The names are used as in a diagram: each is that of one wire. -/
def Good {A : Obj S.Ob} (ν : A.Wire → E) (l : List (Event S E)) : Prop :=
  Function.Injective ν ∧ (∀ e ∈ l, Function.Injective e.src ∧ Function.Injective e.out ∧
    ∀ w v, ν w ≠ e.out v) ∧ l.Pairwise Apart

theorem Good.step {A R : Obj S.Ob} {ν : A.Wire → E} {e : Event S E} {l : List (Event S E)}
    (h : Good ν (e :: l)) {ρ : R.Wire → E} (s : Sym A (.tensor (S.dom e.box) R))
    (hs : ∀ w, Sum.elim e.src ρ (s.perm w) = ν w) :
    Good (A := .tensor (S.cod e.box) R) (Sum.elim e.out ρ) l := by
  obtain ⟨hν, he, hl⟩ := h
  obtain ⟨hl, hl'⟩ := List.pairwise_cons.1 hl
  have hρ : ∀ w, ρ w = ν (s.perm.symm (.inr w)) := fun w => (names_symm hs (.inr w)).symm
  refine ⟨?_, fun e' h' => ⟨(he e' (.tail _ h')).1, (he e' (.tail _ h')).2.1, ?_⟩, hl'⟩
  · have hρi : Function.Injective ρ := fun a b hab => by
      rw [hρ, hρ] at hab
      exact Sum.inr_injective (s.perm.symm.injective (hν hab))
    refine (he e (.head _)).2.1.sumElim hρi fun v w => ?_
    rw [hρ]; exact ((he e (.head _)).2.2 _ _).symm
  · rintro (w | w) v
    · exact (hl e' h').1 w v
    · change ρ w ≠ _
      rw [hρ]; exact (he e' (.tail _ h')).2.2 _ v

namespace Run

  variable {F G} {A B : Obj S.Ob} {ν : A.Wire → E} {μ : B.Wire → E} {l l' : List (Event S E)}
    {e e' : Event S E} {m m' : A.eval F ⟶ B.eval F}

  /-- **Two boxes in a row with no wire between them can be exchanged.** -/
  theorem swap (r : Run F G A ν (e :: e' :: l) B μ m)
      (h : ∀ w v, e'.src w ≠ e.out v) : Run F G A ν (e' :: e :: l) B μ m := by
    cases r with
    | @cons _ _ R _ _ _ _ ρ s hs _ r =>
    cases r with
    | @cons _ _ R₂ _ _ _ _ ρ₂ s₂ hs₂ m₂ r =>
    have h1 : ∀ w, ∃ i, s₂.perm.symm (.inl w) = .inr i := by
      intro w
      rcases hw : s₂.perm.symm (.inl w) with v | i
      · exact absurd ((names_symm hs₂ (.inl w)).symm.trans (congrArg _ hw)) (h w v)
      · exact ⟨i, rfl⟩
    choose i hi' using h1
    obtain ⟨R₃, t, ht⟩ := exists_front i
      (fun a b hab => Sum.inl_injective (s₂.perm.symm.injective
        ((hi' a).trans ((congrArg Sum.inr hab).trans (hi' b).symm))))
      (fun w => (congrArg (Obj.tensor _ R).label (hi' w)).symm.trans (label_symm s₂ (.inl w)))
    have hti : ∀ w, t.perm.symm (.inl w) = i w := fun w => t.perm.symm_apply_eq.2 (ht w).symm
    let ρ₃ : R₃.Wire → E := fun w => ρ (t.perm.symm (.inr w))
    let z : Sym (.tensor (S.dom e'.box) (.tensor (S.cod e.box) R₃)) (.tensor (S.dom e'.box) R₂) :=
      .comp (swapFirst _ _ _) (.comp (.whiskerLeft _ t.inv) s₂)
    have hρ' : ∀ w, Sum.elim e'.src ρ₃ w = ρ (t.perm.symm w) := by
      rintro (w | w)
      · exact ((congrArg ρ (hti w)).trans ((congrArg (Sum.elim e.out ρ) (hi' w)).symm.trans
          (names_symm hs₂ (.inl w)))).symm
      · rfl
    have hρ : ∀ w, Sum.elim e'.src ρ₃ (t.perm w) = ρ w := fun w =>
      (hρ' _).trans (congrArg ρ (t.perm.symm_apply_apply w))
    have hz : ∀ w, z.perm (.inl w) = .inl w := fun w =>
      (congrArg (fun r => s₂.perm (.inr r)) ((perm_inv_apply t _).trans (hti w))).trans
        ((congrArg s₂.perm (hi' w)).symm.trans (s₂.perm.apply_symm_apply _))
    obtain ⟨z', hz'⟩ := exists_rest z hz
    have hs₂' : s₂.eval F = (S.cod e.box).eval F ◁ t.eval F ≫ swapObj _ _ _ ≫
        (S.dom e'.box).eval F ◁ z'.eval F := by
      refine Sym.eval_eq F s₂ (.comp (.whiskerLeft _ t) (.comp (swapFirst _ _ _)
        (.whiskerLeft _ z'))) (Equiv.ext fun w => ?_)
      refine Eq.trans ?_ (Equiv.congr_fun hz' _)
      rcases w with w | w
      · rfl
      · have h2 : ∀ q, s₂.perm (.inr (t.inv.perm q)) = z.perm ((swapFirst _ _ _).perm (.inr q)) := by
          rintro (_ | _) <;> rfl
        exact (congrArg (fun q => s₂.perm (.inr q)) ((perm_inv_apply t _).trans
          (t.perm.symm_apply_apply w))).symm.trans (h2 (t.perm w))
    have names : ∀ w, Sum.elim e'.out ρ₂ ((Sym.comp (swapFirst (S.cod e.box) (S.cod e'.box) R₃)
        (.whiskerLeft _ z')).perm w) = Sum.elim e.out (Sum.elim e'.out ρ₃) w := by
      have hz₂ : ∀ w, ρ₂ (z'.perm w) = Sum.elim e.out ρ₃ w := by
        intro w
        have h2 : s₂.perm (Sum.map id t.inv.perm ((swapFirst _ _ _).perm (.inr w))) =
            .inr (z'.perm w) := Equiv.congr_fun hz' (.inr w)
        refine (congrArg (Sum.elim e'.src ρ₂) h2).symm.trans ((hs₂ _).trans ?_)
        rcases w with w | w
        · rfl
        · exact congrArg ρ (perm_inv_apply t _)
      rintro (w | w | w)
      · exact hz₂ (.inl w)
      · rfl
      · exact hz₂ (.inr w)
    refine (Run.cons e' (R := .tensor (S.dom e.box) R₃) (Sum.elim e.src ρ₃)
      (.comp s (.comp (.whiskerLeft _ t) (swapFirst _ _ _))) ?_
      (Run.cons e (R := .tensor (S.cod e'.box) R₃) (Sum.elim e'.out ρ₃) (swapFirst _ _ _) ?_
        (r.pre (.comp (swapFirst _ _ _) (.whiskerLeft _ z')) names))).cast ?_
    · intro w
      refine Eq.trans ?_ (hs w)
      change Sum.elim e'.src (Sum.elim e.src ρ₃) ((swapFirst _ _ _).perm
        (Sum.map id t.perm (s.perm w))) = _
      rcases s.perm w with w | w
      · rfl
      · refine Eq.trans ?_ (hρ w)
        change Sum.elim e'.src (Sum.elim e.src ρ₃) ((swapFirst (S.dom e.box) _ _).perm
          (.inr (t.perm w))) = _
        rcases t.perm w with _ | _ <;> rfl
    · rintro (w | w | w) <;> rfl
    · refine Eq.trans ?_ (congrArg (fun q => s.eval F ≫ G e.box ▷ R.eval F ≫ q ≫
        G e'.box ▷ R₂.eval F ≫ m₂) hs₂').symm
      exact exchange_run _ _ _ _ _ _

  /-- **A box whose inputs are there at the start can run first.** -/
  theorem front : ∀ (k : List (Event S E)) {A : Obj S.Ob} {ν : A.Wire → E} {m : A.eval F ⟶ B.eval F},
      Run F G A ν (k ++ e :: l) B μ m → Good ν (k ++ e :: l) → (∀ w, ∃ v, ν v = e.src w) →
      Run F G A ν (e :: (k ++ l)) B μ m
    | [], _, _, _, r, _, _ => r
    | c :: k, A, ν, _, r, hg, he => by
      cases r with
      | @cons _ _ R _ _ _ _ ρ s hs _ r =>
      have hmem : e ∈ k ++ e :: l := List.mem_append_right _ (.head _)
      have hc := (List.pairwise_cons.1 hg.2.2).1 e hmem
      refine (Run.cons c ρ s hs (front k r (hg.step s hs) fun w => ?_)).swap fun w v => ?_
      · obtain ⟨v, hv⟩ := he w
        have hv := (hs v).trans hv
        rcases hx : s.perm v with x | x
        · exact absurd ((congrArg (Sum.elim c.src ρ) hx).symm.trans hv) (hc.2 x w)
        · exact ⟨.inr x, (congrArg (Sum.elim c.src ρ) hx).symm.trans hv⟩
      · obtain ⟨v', hv⟩ := he w
        rw [← hv]; exact (hg.2.1 c (.head _)).2.2 v' v

  /-- **The order of the boxes does not matter.** -/
  theorem unique : ∀ (l' : List (Event S E)) {l : List (Event S E)} {A : Obj S.Ob} {ν : A.Wire → E}
      {m m' : A.eval F ⟶ B.eval F}, l.Perm l' → Good ν l → Run F G A ν l B μ m →
      Run F G A ν l' B μ m' → m = m'
    | [], _, _, ν, _, _, hl, hg, r, r' => by
      obtain rfl := hl.eq_nil
      cases r with
      | nil s hs =>
      cases r' with
      | nil s' hs' =>
      refine Sym.eval_eq F s s' (Equiv.ext fun w => ?_)
      exact s.perm.symm.injective (hg.1 ((names_symm hs _).trans (((hs w).trans (hs' w).symm).trans
        (names_symm hs _).symm)))
    | e :: l', l, A, ν, _, _, hl, hg, r, r' => by
      obtain ⟨k, l, rfl⟩ := List.append_of_mem (hl.mem_iff.2 (.head _))
      have hl' : (k ++ l).Perm l' := (List.perm_middle.symm.trans hl).cons_inv
      have hg' : Good ν (e :: (k ++ l)) := ⟨hg.1, fun c hc => hg.2.1 c (List.perm_middle.mem_iff.2 hc),
        (List.perm_middle.pairwise_iff fun h => ⟨fun v v' => (h.1 v' v).symm,
          fun v v' => (h.2 v' v).symm⟩).1 hg.2.2⟩
      cases r' with
      | @cons _ _ R' _ _ _ _ ρ' s' hs' m' r' =>
      have r₁ := front k r hg fun w => ⟨s'.perm.symm (.inl w), names_symm hs' (.inl w)⟩
      cases r₁ with
      | @cons _ _ R _ _ _ _ ρ s hs m r₂ =>
      have hinj : Function.Injective (Sum.elim e.src ρ') := fun a b hab =>
        s'.perm.symm.injective (hg.1 ((names_symm hs' a).trans (hab.trans (names_symm hs' b).symm)))
      have hzn : ∀ w, Sum.elim e.src ρ' ((Sym.comp s.inv s').perm w) = Sum.elim e.src ρ w := fun w =>
        (hs' _).trans ((congrArg ν (perm_inv_apply s w)).trans (names_symm hs w))
      obtain ⟨z, hz⟩ := exists_rest (.comp s.inv s') fun w => hinj (hzn (.inl w))
      have := unique l' hl' (hg'.step s hs) r₂ (r'.pre (.whiskerLeft _ z) (by
        rintro (w | w)
        · rfl
        · exact (congrArg (Sum.elim e.src ρ') (Equiv.congr_fun hz (.inr w))).symm.trans
            (hzn (.inr w))))
      have hs₂ : s.eval F ≫ (S.dom e.box).eval F ◁ z.eval F = s'.eval F := by
        refine Sym.eval_eq F (.comp s (.whiskerLeft _ z)) s' (Equiv.ext fun w => ?_)
        exact (Equiv.congr_fun hz (s.perm w)).symm.trans (congrArg s'.perm
          ((perm_inv_apply s _).trans (s.perm.symm_apply_apply w)))
      rw [this, ← hs₂]
      exact unique_run _ _ _ _

end Run

end DisCoLean.Graphical.Symmetric
