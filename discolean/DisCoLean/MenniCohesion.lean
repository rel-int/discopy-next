import DisCoLean.Cohesion
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.CategoryTheory.Sites.Sieves.Basic

/-! # Presheaf toposes over sets: Menni, Sections 4 and 7

Corollary 4.6, Proposition 7.3 and Theorem 7.4 of M. Menni, *Continuous cohesion over sets* (2014,
[TAC 29(20)](http://www.tac.mta.ca/tac/volumes/29/20/29-20.pdf)), on the adjoint strings of
`DisCoLean.Cohesion`. -/

namespace DisCoLean.MenniCohesion

universe u v

section Quality

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Cohesion

variable {E S : Type u} [Category.{v} E] [Category.{v} S] (p : AdjointString E S)

/-- `θ` at a discrete object is the inverse of `p_! p^* ≅ 𝟭`, up to `p_* p^* ≅ 𝟭`. -/
theorem unit_θ_counit (W : S) :
    p.string.adj₂.unit.app W ≫ p.θ.app (p.disc.obj W) ≫ p.string.adj₁.counit.app W = 𝟙 W := by
  apply p.disc.map_injective
  simp [AdjointString.θ, Adjunction.Triple.map_rightToLeft_app]

variable [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]

/-- `θ` commutes with the product comparisons of `p_*` and `p_!`. -/
theorem θ_prodComparison [Limits.PreservesFiniteProducts p.pieces] (A B : E) :
    p.θ.app (A ⊗ B) ≫ prodComparison p.pieces A B =
      prodComparison p.points A B ≫ (p.θ.app A ⊗ₘ p.θ.app B) := by
  ext <;> simp [← NatTrans.naturality]

variable [MonoidalClosed E] [MonoidalClosed S]

/-- The easy half of Menni's Theorem 7.4: in a quality type, `p_! ≅ p_*` preserves powers, so
Continuity holds. -/
theorem continuity_of_quality [Limits.PreservesFiniteProducts p.pieces] (hq : p.IsQualityType)
    (X : E) (W : S) : IsIso (p.continuityMap X W) := by
  have := p.string.adj₂.rightAdjoint_preservesLimits
  have := p.string.adj₁.rightAdjoint_preservesLimits
  have : IsIso (p.string.adj₂.counit.app (p.disc.obj W)) := by
    have h := p.string.adj₂.left_triangle_components W
    exact IsIso.of_isIso_comp_left (p.disc.map (p.string.adj₂.unit.app W)) _
  have : IsIso (frobeniusMorphism p.points p.string.adj₂ (p.disc.obj W)) := by
    have : ∀ B, IsIso ((frobeniusMorphism p.points p.string.adj₂ (p.disc.obj W)).app B) :=
      fun B => by dsimp [frobeniusMorphism]; infer_instance
    exact NatIso.isIso_of_isIso_app _
  have := expComparison_iso_of_frobeniusMorphism_iso p.points p.string.adj₂ (p.disc.obj W)
  have : ∀ Y, IsIso (p.θ.app Y) := hq
  have he : p.θ.app _ ≫ p.continuityMap X W = (expComparison p.points (p.disc.obj W)).app X ≫
      (pre (p.string.adj₂.unit.app W)).app (p.points.obj X) ≫ (ihom W).map (p.θ.app X) := by
    apply uncurry_injective
    rw [← Category.assoc, uncurry_natural_left, AdjointString.continuityMap, uncurry_curry,
      uncurry_natural_right,
      uncurry_natural_left, uncurry_pre, whisker_exchange_assoc]
    simp only [Functor.comp_obj, Category.assoc]
    have ue : p.points.obj (p.disc.obj W) ◁ (expComparison p.points (p.disc.obj W)).app X ≫
        (ihom.ev _).app (p.points.obj X) ≫ p.θ.app X =
        uncurry ((expComparison p.points (p.disc.obj W)).app X) ≫ p.θ.app X := by
      rw [uncurry_eq, Category.assoc]
    rw [whisker_exchange_assoc, ue, uncurry_expComparison]
    have hinv : inv (p.string.adj₁.counit.app W) =
        p.string.adj₂.unit.app W ≫ p.θ.app (p.disc.obj W) :=
      (IsIso.eq_inv_of_inv_hom_id (by rw [Category.assoc, unit_θ_counit]; rfl)).symm
    have hpc : inv (prodComparison p.points (p.disc.obj W) (ihom (p.disc.obj W) |>.obj X)) ≫
        p.θ.app _ = (p.θ.app _ ⊗ₘ p.θ.app _) ≫ inv (prodComparison p.pieces _ _) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, θ_prodComparison]
    simp only [Category.assoc]
    have nat : p.points.map ((ihom.ev (p.disc.obj W)).app X) ≫ p.θ.app X =
        p.θ.app (p.disc.obj W ⊗ (ihom (p.disc.obj W)).obj X) ≫
          p.pieces.map ((ihom.ev (p.disc.obj W)).app X) :=
      p.θ.naturality _
    rw [nat, reassoc_of% hpc, hinv, comp_whiskerRight_assoc, tensorHom_def_assoc]
  have : IsIso (pre (p.string.adj₂.unit.app W)) :=
    ⟨⟨pre (inv (p.string.adj₂.unit.app W)), by rw [← pre_map, IsIso.inv_hom_id, pre_id],
      by rw [← pre_map, IsIso.hom_inv_id, pre_id]⟩⟩
  have : IsIso (p.θ.app _ ≫ p.continuityMap X W) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left (p.θ.app _) _

end Quality

section Presheaf

open CategoryTheory Limits Opposite Cohesion MonoidalCategory

variable {C : Type} [SmallCategory C]

/-- The half of Menni's Corollary 4.6 that holds for every adjoint string from presheaves to sets:
not both. It is Proposition 3, since sets have two distinct maps `1 ⟶ Bool`. -/
theorem not_quality_and_sufficient (p : AdjointString (Cᵒᵖ ⥤ Type) Type) :
    ¬(p.IsQualityType ∧ p.SufficientlyCohesive) := fun ⟨hq, hs⟩ => by
  have h := p.subterminal_of_sufficientlyCohesive hs hq (TypeCat.ofHom fun _ : PUnit => true)
    (TypeCat.ofHom fun _ => false)
  have := congrArg (fun f : PUnit ⟶ Bool => f PUnit.unit) h
  simp at this

/-- `p_!` is the colimit when `p^*` is the constant functor. -/
noncomputable def piecesIsoColim (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : p.disc ≅ Functor.const Cᵒᵖ) : p.pieces ≅ colim :=
  (p.string.adj₁.ofNatIsoRight hdisc).leftAdjointUniq colimConstAdj

/-- A representable presheaf is connected: its colimit is a point. -/
theorem subsingleton_colim_yoneda (c : C) : Subsingleton (colim.obj (yoneda.obj c)) := by
  have key : ∀ (j : Cᵒᵖ) (x : (yoneda.obj c).obj j),
      colimit.ι (yoneda.obj c) j x = colimit.ι (yoneda.obj c) (op c) (𝟙 c) :=
    fun j x => (Types.colimit_sound x.op (by simp)).symm
  refine ⟨fun a b => ?_⟩
  obtain ⟨j, x, rfl⟩ := Types.jointly_surjective' a
  obtain ⟨k, y, rfl⟩ := Types.jointly_surjective' b
  rw [key j x, key k y]

/-- If every representable presheaf has at most one point, a pre-cohesive presheaf topos is a
quality type: a global section is determined by its piece. -/
theorem quality_of_subsingleton (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : p.disc ≅ Functor.const Cᵒᵖ) (hp : p.Nullstellensatz)
    (h : ∀ c : C, Subsingleton (p.points.obj (yoneda.obj c))) : p.IsQualityType := by
  intro P
  have := hp P
  suffices Mono (p.θ.app P) from isIso_of_mono_of_epi _
  rw [mono_iff_injective]
  intro x y hxy
  let T := p.disc.obj PUnit
  let el : ∀ {Q}, (T ⟶ Q) → p.points.obj Q := fun f => p.string.adj₂.homEquiv _ _ f PUnit.unit
  let elInv : ∀ {Q}, p.points.obj Q → (T ⟶ Q) :=
    fun z => (p.string.adj₂.homEquiv _ _).symm (TypeCat.ofHom fun _ => z)
  have el_elInv : ∀ {Q} (z : p.points.obj Q), el (elInv z) = z := fun z => by
    simp [el, elInv]
  have el_inj : ∀ {Q} {f g : T ⟶ Q}, el f = el g → f = g := fun {Q f g} hfg => by
    apply (p.string.adj₂.homEquiv _ _).injective
    ext u
    exact hfg
  have el_comp : ∀ {Q R} (f : T ⟶ Q) (g : Q ⟶ R), el (f ≫ g) = p.points.map g (el f) :=
    fun f g => by simp [el, Adjunction.homEquiv_naturality_right]
  rw [← el_elInv x, ← el_elInv y] at hxy ⊢
  congr 1
  by_cases hC : Nonempty C
  swap
  · exact NatTrans.ext (funext fun j => (hC ⟨j.unop⟩).elim)
  obtain ⟨c0⟩ := hC
  have hT : IsTerminal T := by
    have := p.string.adj₁.rightAdjoint_preservesLimits
    exact IsTerminal.isTerminalObj p.disc PUnit Types.isTerminalPUnit
  have point : ∀ c : C, p.points.obj (yoneda.obj c) := fun c => by
    have hs := (epi_iff_surjective _).1 (hp (yoneda.obj c))
      ((piecesIsoColim p hdisc).inv.app _ (colimit.ι (yoneda.obj c) (op c) (𝟙 c)))
    exact hs.choose
  let pt : ∀ c : C, T ⟶ yoneda.obj c := fun c => elInv (point c)
  have pt_unique : ∀ {c : C} (f : T ⟶ yoneda.obj c), f = pt c :=
    fun f => el_inj ((h _).elim _ _)
  let s : (Σ j : Cᵒᵖ, P.obj j) → (T ⟶ P) := fun q => pt q.1.unop ≫ yonedaEquiv.symm q.2
  have s_rel : ∀ q q', P.ColimitTypeRel q q' → s q = s q' := by
    rintro ⟨j, z⟩ ⟨j', z'⟩ ⟨f, hf⟩
    change pt j.unop ≫ yonedaEquiv.symm z = pt j'.unop ≫ yonedaEquiv.symm z'
    rw [show z' = P.map f z from hf]
    have : yonedaEquiv.symm (P.map f z) = yoneda.map f.unop ≫ yonedaEquiv.symm z := by
      ext k g
      simp [yonedaEquiv]
    rw [this, ← Category.assoc, pt_unique (pt j'.unop ≫ yoneda.map f.unop)]
  have s_eqv : ∀ q q', Relation.EqvGen P.ColimitTypeRel q q' → s q = s q' := by
    intro q q' hq
    induction hq with
    | rel _ _ hr => exact s_rel _ _ hr
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have s_of : ∀ ξ : T ⟶ P, s ⟨op c0, yonedaEquiv (hT.from _ ≫ ξ)⟩ = ξ := fun ξ => by
    change pt c0 ≫ yonedaEquiv.symm (yonedaEquiv _) = ξ
    rw [Equiv.symm_apply_apply, ← Category.assoc, hT.hom_ext (pt c0 ≫ _) (𝟙 _), Category.id_comp]
  have x_of : ∀ ξ : T ⟶ P, el ξ = p.points.map (hT.from _ ≫ ξ) (point c0) := fun ξ => by
    rw [← el_elInv (point c0), ← el_comp, ← Category.assoc,
      hT.hom_ext (elInv (point c0) ≫ hT.from _) (𝟙 _), Category.id_comp]
  rw [x_of, x_of] at hxy
  let e := piecesIsoColim p hdisc
  have key : ∀ ξ : T ⟶ P, e.hom.app P (p.θ.app P (p.points.map (hT.from _ ≫ ξ) (point c0))) =
      colimit.ι P (op c0) (yonedaEquiv (hT.from _ ≫ ξ)) := fun ξ => by
    rw [NatTrans.naturality_apply p.θ, NatTrans.naturality_apply e.hom,
      (subsingleton_colim_yoneda c0).elim (e.hom.app _ _)
        (colimit.ι (yoneda.obj c0) (op c0) (𝟙 c0))]
    simp [yonedaEquiv]
  have hc := congrArg (e.hom.app P) hxy
  rw [key, key] at hc
  rw [← s_of (elInv x), ← s_of (elInv y)]
  exact s_eqv _ _ (Types.colimit_eq hc)

/-- Menni, Corollary 4.6, modulo the direction of Proposition 4.5(1) that he cites from [15]: a
pre-cohesive presheaf topos over sets is either a quality type or sufficiently cohesive, and not
both. The string is the canonical one: its `p^*` is the constant functor. The cited direction, that
an object with two distinct points makes the topos sufficiently cohesive, is the hypothesis
`sufficient`, read on the representables. That reading loses nothing: the representables of `C`
keep their points in the idempotent completion, and a retract with two distinct points gives two
distinct points of the representable it splits off, through its split mono. The hypothesis is
substantive: a topos with a representable with two points is not a quality type, since that
representable has two points and its colimit is a singleton.
The rest is proved: when every representable has at most one point, the topos is a quality type. -/
theorem quality_or_sufficient (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : Nonempty (p.disc ≅ Functor.const Cᵒᵖ)) (hp : p.IsPreCohesive)
    (sufficient : ∀ c : C, (∃ a b : p.points.obj (yoneda.obj c), a ≠ b) → p.SufficientlyCohesive) :
    p.IsQualityType ↔ ¬p.SufficientlyCohesive :=
  ⟨fun hq hs => not_quality_and_sufficient p ⟨hq, hs⟩, fun hns =>
    quality_of_subsingleton p hdisc.some hp.nullstellensatz fun c =>
      ⟨fun a b => by_contra fun hab => hns (sufficient c ⟨a, b, hab⟩)⟩⟩

variable (C) in
/-- The presheaf of sieves, `Ω` of the presheaf topos. -/
@[simps]
def sieves : Cᵒᵖ ⥤ Type where
  obj c := Sieve c.unop
  map f := TypeCat.ofHom fun S => S.pullback f.unop
  map_id _ := by ext S : 3; simp
  map_comp _ _ := by ext S : 3; simp [Sieve.pullback_comp]

open Classical in
/-- The figure `(n, S)` of the spear, with the cases of Lemma 7.1: `(n + 1, ∅)` when `S` is
maximal. -/
noncomputable def spearOf {c : C} (n : ℕ) (S : Sieve c) : ℕ × {S : Sieve c // S ≠ ⊤} :=
  if h : S = ⊤ then (n + 1, ⟨⊥, fun h => by simpa using congrArg (fun S => S (𝟙 c)) h⟩)
  else (n, ⟨S, h⟩)

theorem spearOf_ne {c : C} (n : ℕ) (S : Sieve c) (h : S ≠ ⊤) : spearOf n S = (n, ⟨S, h⟩) := by
  simp [spearOf, h]

theorem bot_ne_top' {c : C} : (⊥ : Sieve c) ≠ ⊤ :=
  fun h => by simpa using congrArg (fun S => S (𝟙 c)) h

theorem spearOf_top {c : C} (n : ℕ) : spearOf n (⊤ : Sieve c) = (n + 1, ⟨⊥, bot_ne_top'⟩) := by
  simp [spearOf]

variable (C) in
/-- The spear of the presheaf topos, as described by Menni's Lemma 7.1: its figures at `c` are the
pairs `(n, S)` of a number and a non-maximal sieve on `c`. -/
noncomputable def spear : Cᵒᵖ ⥤ Type where
  obj c := ℕ × {S : Sieve c.unop // S ≠ ⊤}
  map f := TypeCat.ofHom fun r => spearOf r.1 (r.2.1.pullback f.unop)
  map_id c := by ext ⟨n, S, h⟩ : 3; simp [spearOf_ne n S h]
  map_comp f g := by
    ext ⟨n, S, h⟩ : 3
    simp only [unop_comp, Sieve.pullback_comp]
    by_cases hf : S.pullback f.unop = ⊤
    · simp [spearOf, hf]
    · simp [spearOf_ne _ _ hf]

/-- The quotient `N × Ω ⟶ R` of Lemma 7.1 on the `n`-th copy of `Ω`. -/
noncomputable def spearQuot (n : ℕ) : sieves C ⟶ spear C where
  app c := TypeCat.ofHom fun S => spearOf n S
  naturality c d f := by
    ext (S : Sieve c.unop) : 3
    change spearOf n (S.pullback f.unop) =
      spearOf (spearOf n S).1 ((spearOf n S).2.1.pullback f.unop)
    by_cases hS : S = ⊤
    · subst hS
      simp [spearOf_top, Sieve.pullback_bot, spearOf_ne _ _ bot_ne_top']
    · simp [spearOf_ne _ _ hS]

theorem colim_map_apply {F G : Cᵒᵖ ⥤ Type} (α : F ⟶ G) (c : Cᵒᵖ) (x : F.obj c) :
    colim.map α (colimit.ι F c x) = colimit.ι G c (α.app c x) := by
  simp

/-- The spear is connected when `Ω` is: the first half of Menni's Lemma 6.2. -/
theorem subsingleton_colim_spear (h : Subsingleton (colim.obj (sieves C))) :
    Subsingleton (colim.obj (spear C)) := by
  let κ n c (S : Sieve c) := colimit.ι (spear C) (op c) (spearOf n S)
  have hκ : ∀ n c c' (S : Sieve c) (S' : Sieve c'), κ n c S = κ n c' S' := fun n c c' S S' => by
    have := congrArg (colim.map (spearQuot n)) (h.elim (colimit.ι (sieves C) (op c) S)
      (colimit.ι (sieves C) (op c') S'))
    exact (colim_map_apply (spearQuot n) _ S).symm.trans
      (this.trans (colim_map_apply (spearQuot n) (op c') S'))
  have base : ∀ c n, colimit.ι (spear C) (op c) (n, ⟨⊥, bot_ne_top'⟩) =
      colimit.ι (spear C) (op c) (0, ⟨⊥, bot_ne_top'⟩) := fun c n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      have := hκ n c c ⊤ ⊥
      simpa [κ, spearOf_top, spearOf_ne _ _ bot_ne_top'] using this
  have all : ∀ c (r : (spear C).obj c), colimit.ι (spear C) c r =
      colimit.ι (spear C) c (0, ⟨⊥, bot_ne_top'⟩) := fun c ⟨n, S, hS⟩ => by
    rw [← base c.unop n]
    have := hκ n c.unop c.unop S ⊥
    simpa [κ, spearOf_ne _ _ hS, spearOf_ne _ _ bot_ne_top'] using this
  refine ⟨fun a b => ?_⟩
  obtain ⟨c, x, rfl⟩ := Types.jointly_surjective' a
  obtain ⟨c', y, rfl⟩ := Types.jointly_surjective' b
  rw [all c x, all c' y]
  simpa [κ, spearOf_ne _ _ bot_ne_top'] using hκ 0 c.unop c'.unop ⊥ ⊥

theorem map_map_apply (Y : Cᵒᵖ ⥤ Type) {c d e : Cᵒᵖ} (f : c ⟶ d) (g : d ⟶ e) (y : Y.obj c) :
    Y.map g (Y.map f y) = Y.map (f ≫ g) y := by
  simp

/-- `Ω` is injective: a mono `m` out of it is split by the classifier of the image of `⊤`. -/
noncomputable def sievesRetraction {Y : Cᵒᵖ ⥤ Type} (m : sieves C ⟶ Y) : Y ⟶ sieves C where
  app d := TypeCat.ofHom fun y =>
    { arrows := fun e g => Y.map g.op y = m.app (op e) (⊤ : Sieve e)
      downward_closed := fun {e e'} {g} hg h => by
        rw [op_comp, ← map_map_apply, hg, ← NatTrans.naturality_apply m h.op (⊤ : Sieve e)]
        exact congrArg (m.app (op e')) Sieve.pullback_top }
  naturality d d' f := by
    ext y : 3
    apply Sieve.ext
    intro e g
    change Y.map g.op (Y.map f y) = _ ↔ Y.map (g ≫ f.unop).op y = _
    rw [map_map_apply]
    rfl

theorem sievesRetraction_retract {Y : Cᵒᵖ ⥤ Type} (m : sieves C ⟶ Y) [Mono m] :
    m ≫ sievesRetraction m = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ?_)
  ext (S : Sieve d.unop) : 3
  apply Sieve.ext
  intro e g
  have hm : Function.Injective (m.app (op e)) := by
    rw [← mono_iff_injective]; exact (NatTrans.mono_iff_mono_app m).1 inferInstance _
  change Y.map g.op (m.app d S) = m.app (op e) (⊤ : Sieve e) ↔ S g
  rw [← NatTrans.naturality_apply m g.op S]
  exact hm.eq_iff.trans (Sieve.mem_iff_pullback_eq_top g).symm

theorem subsingleton_of_isTerminal {X : Type} (h : IsTerminal X) : Subsingleton X :=
  ⟨fun a b => ConcreteCategory.congr_hom
    (h.hom_ext (TypeCat.ofHom fun _ : PUnit => a) (TypeCat.ofHom fun _ => b)) PUnit.unit⟩

theorem subsingleton_pieces {E : Type*} [Category E] (p : AdjointString E Type) {X : E}
    (h : p.Connected X) : Subsingleton (p.pieces.obj X) :=
  subsingleton_of_isTerminal h.some

/-- Half of Menni's Proposition 3.1: if every object embeds in a contractible one, then `Ω` is
connected, since it is a retract of the contractible object it embeds in. -/
theorem subsingleton_colim_sieves (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : p.disc ≅ Functor.const Cᵒᵖ) (hs : p.SufficientlyCohesive) :
    Subsingleton (colim.obj (sieves C)) := by
  obtain ⟨Y, m, hm, hY⟩ := hs (sieves C)
  have hY1 : p.Connected Y :=
    ⟨(hY (𝟙_ _)).some.ofIso (p.pieces.mapIso (MonoidalClosed.unitNatIso.app Y).symm)⟩
  have := subsingleton_pieces p hY1
  have hinj : Function.Injective (p.pieces.map m) := fun a b hab => by
    have h := congrArg (p.pieces.map (sievesRetraction m)) hab
    rwa [← types_comp_apply (p.pieces.map m), ← types_comp_apply (p.pieces.map m),
      ← Functor.map_comp,
      sievesRetraction_retract, CategoryTheory.Functor.map_id] at h
  have : Subsingleton (p.pieces.obj (sieves C)) := hinj.subsingleton
  exact ((piecesIsoColim p hdisc).app (sieves C)).toEquiv.symm.subsingleton

/-- Lemma 7.1: restriction raises the signature of a figure of the spear by at most one. -/
theorem spear_map_fst {c d : Cᵒᵖ} (g : c ⟶ d) (r : (spear C).obj c) :
    r.1 ≤ ((spear C).map g r).1 ∧ ((spear C).map g r).1 ≤ r.1 + 1 := by
  change r.1 ≤ (spearOf r.1 _).1 ∧ (spearOf r.1 _).1 ≤ r.1 + 1
  unfold spearOf; split <;> simp

theorem spear_map_bot {c d : Cᵒᵖ} (g : c ⟶ d) (n : ℕ) :
    (spear C).map g (n, ⟨⊥, bot_ne_top'⟩) = (n, ⟨⊥, bot_ne_top'⟩) := by
  change spearOf n ((⊥ : Sieve c.unop).pullback g.unop) = _
  rw [Sieve.pullback_bot, spearOf_ne _ _ bot_ne_top']

/-- The faithfulness of `p^*` forces `C` to be inhabited. -/
theorem nonempty_of_adjointString (p : AdjointString (Cᵒᵖ ⥤ Type) Type) : Nonempty C := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := p.disc.map_injective (X := PUnit) (Y := Bool)
    (a₁ := TypeCat.ofHom fun _ => true) (a₂ := TypeCat.ofHom fun _ => false)
    (NatTrans.ext (funext fun c => h.elim c.unop))
  have := congrArg (fun f : PUnit ⟶ Bool => f PUnit.unit) this
  simp at this

/-- `p_!` is faithful on maps between discrete objects, since `p_! p^* ≅ 𝟭`. -/
theorem pieces_map_injective {E S : Type*} [Category E] [Category S] (p : AdjointString E S)
    {A B : S} (f g : p.disc.obj A ⟶ p.disc.obj B) (h : p.pieces.map f = p.pieces.map g) :
    f = g := by
  obtain ⟨f', rfl⟩ := p.disc.map_surjective f
  obtain ⟨g', rfl⟩ := p.disc.map_surjective g
  congr 1
  rw [← cancel_epi (p.string.adj₁.counit.app A), ← p.string.adj₁.counit_naturality f',
    ← p.string.adj₁.counit_naturality g', h]

section Signature

variable (p : AdjointString (Cᵒᵖ ⥤ Type) Type) (hdisc : p.disc ≅ Functor.const Cᵒᵖ)

/-- The signature `Ξ^ℕ ρ` of a figure `ρ` of `R^ℕ`, read through the transpose
`p^* ℕ × y(c) ⟶ R` of `ρ`. -/
noncomputable def signature {c : Cᵒᵖ} (x : ((ihom (p.disc.obj ℕ)).obj (spear C)).obj c) (i : ℕ) :
    ℕ :=
  ((MonoidalClosed.uncurry (yonedaEquiv.symm x)).app c ((hdisc.inv.app ℕ).app c i, 𝟙 c.unop)).1

theorem signature_map {c d : Cᵒᵖ} (g : c ⟶ d) (x : ((ihom (p.disc.obj ℕ)).obj (spear C)).obj c)
    (i : ℕ) : signature p hdisc (((ihom (p.disc.obj ℕ)).obj (spear C)).map g x) i =
      ((spear C).map g ((MonoidalClosed.uncurry (yonedaEquiv.symm x)).app c
        ((hdisc.inv.app ℕ).app c i, 𝟙 c.unop))).1 := by
  rw [signature, yonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left]
  have e : (((hdisc.inv.app ℕ).app d i, 𝟙 d.unop ≫ g.unop) :
      ((p.disc.obj ℕ) ⊗ yoneda.obj c.unop).obj d) =
      ((p.disc.obj ℕ) ⊗ yoneda.obj c.unop).map g ((hdisc.inv.app ℕ).app c i, 𝟙 c.unop) :=
    Prod.ext (by
        change _ = (p.disc.obj ℕ).map g ((hdisc.inv.app ℕ).app c i)
        rw [← NatTrans.naturality_apply (hdisc.inv.app ℕ)]; rfl)
      (by change 𝟙 d.unop ≫ g.unop = g.unop ≫ 𝟙 c.unop; simp)
  change ((MonoidalClosed.uncurry (yonedaEquiv.symm x)).app d
    (((hdisc.inv.app ℕ).app d i, 𝟙 d.unop ≫ g.unop) :
      ((p.disc.obj ℕ) ⊗ yoneda.obj c.unop).obj d)).1 = _
  rw [e]
  exact congrArg Prod.fst (NatTrans.naturality_apply _ g _)

/-- Boundedness of the signature. -/
def Bounded {c : Cᵒᵖ} (x : ((ihom (p.disc.obj ℕ)).obj (spear C)).obj c) : Prop :=
  ∃ k, ∀ i, signature p hdisc x i ≤ k

/-- Lemma 7.2: boundedness is stable under restriction, both ways. -/
theorem bounded_map {c d : Cᵒᵖ} (g : c ⟶ d) (x : ((ihom (p.disc.obj ℕ)).obj (spear C)).obj c) :
    Bounded p hdisc (((ihom (p.disc.obj ℕ)).obj (spear C)).map g x) ↔ Bounded p hdisc x := by
  simp only [Bounded, signature_map]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, fun i => (spear_map_fst g _).1.trans (hk i)⟩,
    fun ⟨k, hk⟩ => ⟨k + 1, fun i => (spear_map_fst g _).2.trans (by simpa [signature] using hk i)⟩⟩

/-- Boundedness as a map `R^ℕ ⟶ p^* Prop`. -/
noncomputable def bounded : (ihom (p.disc.obj ℕ)).obj (spear C) ⟶ p.disc.obj Prop where
  app c := TypeCat.ofHom fun x => (hdisc.inv.app Prop).app c (Bounded p hdisc x)
  naturality c d g := by
    ext x : 3
    change (hdisc.inv.app Prop).app d
        (Bounded p hdisc (((ihom (p.disc.obj ℕ)).obj (spear C)).map g x)) =
      (p.disc.obj Prop).map g ((hdisc.inv.app Prop).app c (Bounded p hdisc x))
    rw [← NatTrans.naturality_apply (hdisc.inv.app Prop), bounded_map]
    rfl

/-- The point `(f 0, f 1, …)` of `R^ℕ`: `⃗0` for `f = 0` and `⃗∞` for `f = id`. -/
noncomputable def spearSeq (f : ℕ → ℕ) : p.disc.obj PUnit ⟶ (ihom (p.disc.obj ℕ)).obj (spear C) :=
  MonoidalClosed.curry
    { app c := TypeCat.ofHom fun w => (f ((hdisc.hom.app ℕ).app c w.1), ⟨⊥, bot_ne_top'⟩)
      naturality c d g := by
        ext ⟨a, t⟩ : 3
        change (f ((hdisc.hom.app ℕ).app d ((p.disc.obj ℕ).map g a)), _) =
          (spear C).map g (f ((hdisc.hom.app ℕ).app c a), _)
        rw [spear_map_bot, NatTrans.naturality_apply (hdisc.hom.app ℕ)]
        rfl }

theorem signature_spearSeq (f : ℕ → ℕ) {c : Cᵒᵖ} (t : (p.disc.obj PUnit).obj c) (i : ℕ) :
    signature p hdisc ((spearSeq p hdisc f).app c t) i = f i := by
  rw [signature, ← yonedaEquiv_symm_naturality_right, MonoidalClosed.uncurry_natural_left]
  simp only [spearSeq, MonoidalClosed.uncurry_curry]
  change f ((hdisc.hom.app ℕ).app c ((hdisc.inv.app ℕ).app c i)) = f i
  rw [← types_comp_apply ((hdisc.inv.app ℕ).app c), ← NatTrans.comp_app, Iso.inv_hom_id_app]
  rfl

end Signature

/-- Menni, Proposition 7.3: a sufficiently cohesive presheaf topos over sets does not satisfy
Continuity. Its spear `R` and `R^ℕ` would be connected, so `⃗0` and `⃗∞` would lie in one piece,
but boundedness, which restriction preserves, separates them. -/
theorem not_sufficient_and_continuity (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : p.disc ≅ Functor.const Cᵒᵖ) : ¬(p.SufficientlyCohesive ∧ p.Continuity) := by
  rintro ⟨hs, _, hiso⟩
  have := subsingleton_colim_spear (subsingleton_colim_sieves p hdisc hs)
  have : Subsingleton (p.pieces.obj (spear C)) :=
    ((piecesIsoColim p hdisc).app (spear C)).toEquiv.subsingleton
  have : ∀ f g : ℕ ⟶ p.pieces.obj (spear C), f = g := fun f g => by
    ext n; exact Subsingleton.elim _ _
  have : Subsingleton ((ihom ℕ).obj (p.pieces.obj (spear C))) := ⟨this⟩
  have : Subsingleton (p.pieces.obj ((ihom (p.disc.obj ℕ)).obj (spear C))) :=
    (asIso (p.continuityMap (spear C) ℕ)).toEquiv.subsingleton
  have hpieces : p.pieces.map (spearSeq p hdisc fun _ => 0) = p.pieces.map (spearSeq p hdisc id) :=
    (fun f g : _ ⟶ _ => by ext t; exact Subsingleton.elim _ _) _ _
  have heq := pieces_map_injective p _ _ (by
    rw [Functor.map_comp, Functor.map_comp, hpieces] :
      p.pieces.map (spearSeq p hdisc (fun _ => 0) ≫ bounded p hdisc) =
        p.pieces.map (spearSeq p hdisc id ≫ bounded p hdisc))
  obtain ⟨c⟩ := nonempty_of_adjointString p
  let t := (hdisc.inv.app PUnit).app (op c) PUnit.unit
  have h := ConcreteCategory.congr_hom (congr_app heq (op c)) t
  change (hdisc.inv.app Prop).app (op c) (Bounded p hdisc ((spearSeq p hdisc fun _ => 0).app _ t)) =
    (hdisc.inv.app Prop).app (op c) (Bounded p hdisc ((spearSeq p hdisc id).app _ t)) at h
  have h := (((hdisc.app Prop).app (op c)).symm.toEquiv.injective h)
  have h0 : Bounded p hdisc ((spearSeq p hdisc fun _ => 0).app _ t) :=
    ⟨0, fun i => by rw [signature_spearSeq]⟩
  rw [h] at h0
  obtain ⟨k, hk⟩ := h0
  have := hk (k + 1)
  rw [signature_spearSeq, id] at this
  omega

/-- Menni, Theorem 7.4, modulo the direction of Proposition 4.5(1) that he cites from [15], as in
`quality_or_sufficient`: a pre-cohesive presheaf topos over sets satisfies Continuity iff it is a
quality type. So sufficiently cohesive presheaf toposes are not continuous, as Lawvere conjectured.
One direction holds for every adjoint string (`continuity_of_quality`), the other is Corollary 4.6
with Proposition 7.3 (`not_sufficient_and_continuity`): only this direction uses `sufficient`. -/
theorem continuity_iff_quality (p : AdjointString (Cᵒᵖ ⥤ Type) Type)
    (hdisc : Nonempty (p.disc ≅ Functor.const Cᵒᵖ)) (hp : p.IsPreCohesive)
    (sufficient : ∀ c : C, (∃ a b : p.points.obj (yoneda.obj c), a ≠ b) → p.SufficientlyCohesive) :
    p.Continuity ↔ p.IsQualityType :=
  ⟨fun hc => by_contra fun hq => not_sufficient_and_continuity p hdisc.some
      ⟨by_contra fun hns => hq ((quality_or_sufficient p hdisc hp sufficient).2 hns), hc⟩,
    fun hq => ⟨hp.preservesFiniteProducts, fun X W =>
      @continuity_of_quality _ _ _ _ p _ _ _ _ hp.preservesFiniteProducts hq X W⟩⟩

end Presheaf

end DisCoLean.MenniCohesion
