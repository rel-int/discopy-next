import DisCoLean.LawvereBimodule
import Mathlib.Order.Filter.ENNReal

/-! # Bimodules, Kan quantification and free spaces

The statements of sections 3 to 5 of F. William Lawvere, *Metric spaces, generalized logic, and
closed categories* (1973), by the page numbers of 1973, for the closed category `R`. Left out: the
Cauchy completions of p. 164 for `V = Ab, S`, which the paper says "can be shown" without proof.
-/

open CategoryTheory MonoidalCategory DisCoLean.LawvereMetric Filter Topology
open scoped ENNReal NNReal

universe u v w

namespace DisCoLean.Statements.LawvereMetric

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

/-! ## 3. Bimodules, Kan quantification, Cauchy completeness -/

/-- p. 159: a bimodule `X ⇸ Y` is a distance on `Y + X` extending those of `Y` and `X`, with
`∞` from `X` to `Y`. -/
theorem bimod_iff_collage (X Y : Space.{u}) (φ : Y → X → ℝ≥0∞) :
    (∃ b : Bimod X Y, b.φ = φ) ↔
      (∀ p, Bimod.collage X Y φ p p = 0) ∧
        ∀ p q r, Bimod.collage X Y φ p r ≤ Bimod.collage X Y φ p q + Bimod.collage X Y φ q r := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨by rintro (y | x) <;> simp [Bimod.collage, X.d_self, Y.d_self], ?_⟩
    rintro (p | p) (q | q) (r | r) <;> simp only [Bimod.collage, le_top, top_add, add_top]
    · exact Y.triangle _ _ _
    · exact b.left _ _ _
    · exact b.right _ _ _
    · exact X.triangle _ _ _
  · rintro ⟨-, h⟩
    exact ⟨⟨φ, fun y' y x => h (.inl y') (.inl y) (.inr x),
      fun y x x' => h (.inl y) (.inr x) (.inr x')⟩, rfl⟩

/-- p. 160: composition of bimodules is associative, here on the nose. -/
theorem comp_assoc {W : Space.{u}} (χ : Bimod Z W) (ψ : Bimod Y Z) (φ : Bimod X Y) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext w x
  simp only [Bimod.comp, ENNReal.iInf_add, ENNReal.add_iInf, add_assoc]
  exact iInf_comm

/-- p. 160: `1_X` is the identity of composition. -/
theorem comp_id (φ : Bimod X Y) : (Bimod.id Y).comp φ = φ ∧ φ.comp (Bimod.id X) = φ := by
  constructor <;> ext y x <;> simp only [Bimod.comp, Bimod.id]
  · exact le_antisymm (iInf_le_of_le y (by rw [Y.d_self, zero_add]))
      (le_iInf fun y' => φ.left y y' x)
  · exact le_antisymm (iInf_le_of_le x (by rw [X.d_self, add_zero]))
      (le_iInf fun x' => φ.right y x' x)

/-- p. 159: `(g f)_* = g_* ∘ f_*`. -/
theorem star_comp (g : Hom Y Z) (f : Hom X Y) :
    Bimod.star (g.comp f) = (Bimod.star g).comp (Bimod.star f) := by
  ext z x
  simp only [Bimod.star, Bimod.comp, Hom.comp]
  exact le_antisymm (le_iInf fun y => (Z.triangle _ (g.1 y) _).trans (add_le_add le_rfl (g.2 _ _)))
    (iInf_le_of_le (f.1 x) (by rw [Y.d_self, add_zero]))

/-- p. 160: the endobimodules of the one-point space are the quantities, each determined by its
value, composed by `+`. -/
theorem endo_one :
    (∀ u : ℝ≥0∞, ∃ b : Bimod one.{u} one.{u}, b.φ ⟨⟩ ⟨⟩ = u) ∧
      (∀ β α : Bimod one.{u} one.{u}, β.φ ⟨⟩ ⟨⟩ = α.φ ⟨⟩ ⟨⟩ → β = α) ∧
      ∀ β α : Bimod one.{u} one.{u}, (β.comp α).φ ⟨⟩ ⟨⟩ = β.φ ⟨⟩ ⟨⟩ + α.φ ⟨⟩ ⟨⟩ :=
  ⟨fun u => ⟨⟨fun _ _ => u, fun _ _ _ => le_add_self, fun _ _ _ => le_self_add⟩, rfl⟩,
    fun β α h => Bimod.ext (funext fun ⟨⟩ => funext fun ⟨⟩ => h),
    fun β α => le_antisymm (iInf_le _ _) (le_iInf fun ⟨⟩ => le_rfl)⟩

/-- p. 160: `Hom^X (α, -)` is right adjoint to `- ∘ α`. -/
theorem homRight_adjunction (α : Bimod X Y) (φ : Bimod X Z) (β : Bimod Y Z) :
    β.Arr (Bimod.homRight α φ) ↔ (β.comp α).Arr φ := by
  constructor
  · intro h z x
    exact le_iInf fun y => tsub_le_iff_right.1 ((le_iSup (fun x => φ.φ z x - α.φ y x) x).trans
      (h z y))
  · intro h z y
    exact iSup_le fun x => tsub_le_iff_right.2 ((h z x).trans (iInf_le _ y))

/-- p. 160: `Hom_Z (β, -)` is right adjoint to `β ∘ -`. -/
theorem homLeft_adjunction (β : Bimod Y Z) (φ : Bimod X Z) (α : Bimod X Y) :
    α.Arr (Bimod.homLeft β φ) ↔ (β.comp α).Arr φ := by
  constructor
  · intro h z x
    exact le_iInf fun y => tsub_le_iff_left.1 ((le_iSup (fun z => φ.φ z x - β.φ z y) z).trans
      (h y x))
  · intro h y x
    exact iSup_le fun z => tsub_le_iff_left.2 ((h z x).trans (iInf_le _ y))

/-- p. 161, Lemma: `β ∘ f_* = Hom^Y (f^*, β)`. -/
theorem comp_star (f : Hom X Y) (β : Bimod Y Z) :
    β.comp (Bimod.star f) = Bimod.homRight (Bimod.upper f) β := by
  ext z x
  simp only [Bimod.comp, Bimod.star, Bimod.homRight, Bimod.upper]
  refine le_antisymm (iInf_le_of_le (f.1 x) ?_) (iSup_le fun y => ?_)
  · rw [Y.d_self, add_zero]
    exact le_iSup_of_le (f.1 x) (by rw [Y.d_self, tsub_zero])
  · refine tsub_le_iff_right.2 ?_
    refine (β.right z (f.1 x) y).trans (add_le_add ?_ le_rfl)
    exact le_iInf fun y' => β.right z y' (f.1 x)

/-- p. 161, Theorem: composing with `f^*` is left adjoint to composing with `f_*`. -/
theorem upper_adjunction (f : Hom X Y) (φ : Bimod X Z) (β : Bimod Y Z) :
    (φ.comp (Bimod.upper f)).Arr β ↔ φ.Arr (β.comp (Bimod.star f)) := by
  rw [comp_star]
  constructor
  · intro h z x
    refine iSup_le fun y => tsub_le_iff_right.2 ((h z y).trans ?_)
    exact iInf_le (fun x => φ.φ z x + Y.d (f.1 x) y) x
  · intro h z y
    refine le_iInf fun x => ?_
    have := (le_iSup (fun y => β.φ z y - Y.d (f.1 x) y) y).trans (h z x)
    exact tsub_le_iff_right.1 this

/-- p. 161, Corollary (Kan quantification): the left and right Kan quantifications of an
`R`-functor `φ : X → R` along `f` are `R`-functors `Y → R`, left and right adjoint to restriction
along `f` (a morphism `ψ ⟶ ψ'` of `R ^ Y` being `ψ ≥ ψ'`). -/
theorem kan (f : Hom X Y) (φ : Hom X R) :
    Nonexpansive Y R (lan f.1 φ.1) ∧ Nonexpansive Y R (ran f.1 φ.1) ∧
      (∀ ψ : Hom Y R, (∀ y, ψ.1 y ≤ lan f.1 φ.1 y) ↔ ∀ x, ψ.1 (f.1 x) ≤ φ.1 x) ∧
      ∀ ψ : Hom Y R, (∀ y, ran f.1 φ.1 y ≤ ψ.1 y) ↔ ∀ x, φ.1 x ≤ ψ.1 (f.1 x) := by
  refine ⟨fun y y' => ?_, fun y y' => ?_, fun ψ => ⟨fun h x => ?_, fun h y => ?_⟩,
    fun ψ => ⟨fun h x => ?_, fun h y => ?_⟩⟩
  · change lan f.1 φ.1 y' - lan f.1 φ.1 y ≤ Y.d y y'
    refine tsub_le_iff_left.2 ?_
    rw [lan, lan, ENNReal.iInf_add]
    exact iInf_mono fun x => (add_le_add le_rfl (Y.triangle _ _ _)).trans_eq (add_assoc _ _ _).symm
  · change ran f.1 φ.1 y' - ran f.1 φ.1 y ≤ Y.d y y'
    refine tsub_le_iff_left.2 (iSup_le fun x => tsub_le_iff_right.2 ?_)
    calc φ.1 x ≤ (φ.1 x - Y.d y (f.1 x)) + Y.d y (f.1 x) := le_tsub_add
      _ ≤ (φ.1 x - Y.d y (f.1 x)) + (Y.d y y' + Y.d y' (f.1 x)) :=
          add_le_add le_rfl (Y.triangle _ _ _)
      _ ≤ (ran f.1 φ.1 y + Y.d y y') + Y.d y' (f.1 x) := by
          rw [← add_assoc]
          exact add_le_add (add_le_add (le_iSup (fun x => φ.1 x - Y.d y (f.1 x)) x) le_rfl) le_rfl
      _ = _ := by rw [add_comm (ran f.1 φ.1 y)]
  · exact (h (f.1 x)).trans ((iInf_le _ x).trans_eq (by rw [Y.d_self, add_zero]))
  · refine le_iInf fun x => ?_
    exact (tsub_le_iff_left.1 (ψ.2 (f.1 x) y)).trans (add_le_add (h x) le_rfl)
  · exact (le_iSup_of_le x (by rw [Y.d_self, tsub_zero])).trans (h (f.1 x))
  · refine iSup_le fun x => tsub_le_iff_right.2 ((h x).trans ?_)
    exact tsub_le_iff_left.1 (ψ.2 y (f.1 x))

/-- p. 162: along an `R`-full-and-faithful `f`, i.e. an isometry, both Kan quantifications are
extensions. -/
theorem kan_extension (f : Hom X Y) (hf : ∀ a b, Y.d (f.1 a) (f.1 b) = X.d a b) (φ : Hom X R)
    (x : X) : lan f.1 φ.1 (f.1 x) = φ.1 x ∧ ran f.1 φ.1 (f.1 x) = φ.1 x := by
  constructor
  · refine le_antisymm ((iInf_le _ x).trans_eq (by rw [Y.d_self, add_zero])) (le_iInf fun x' => ?_)
    rw [hf]; exact tsub_le_iff_left.1 (φ.2 x' x)
  · refine le_antisymm (iSup_le fun x' => tsub_le_iff_right.2 ?_)
      (le_iSup_of_le x (by rw [Y.d_self, tsub_zero]))
    rw [hf]; exact tsub_le_iff_left.1 (φ.2 x x')

/-- p. 162, Corollary (McShane): along an isometric embedding `f`, a `c`-Lipschitz `φ : X → R`
extends to `Y` with the same constant; `inf_x [φ x + c Y (f x, y)]` is the largest extension and
`sup_x [φ x - c Y (y, f x)]` the smallest. The constant `c` ranges over `[0, ∞]`. -/
theorem mcshane (f : X → Y) (hf : ∀ a b, Y.d (f a) (f b) = X.d a b) (c : ℝ≥0∞)
    (φ : X → ℝ≥0∞) (hφ : LipschitzR X c φ) :
    let up := fun y => ⨅ x, φ x + c * Y.d (f x) y
    let lo := fun y => ⨆ x, (φ x - c * Y.d y (f x))
    LipschitzR Y c up ∧ LipschitzR Y c lo ∧ (∀ x, up (f x) = φ x ∧ lo (f x) = φ x) ∧
      ∀ ψ, LipschitzR Y c ψ → (∀ x, ψ (f x) = φ x) → ∀ y, lo y ≤ ψ y ∧ ψ y ≤ up y := by
  intro up lo
  refine ⟨fun y y' => ?_, fun y y' => ?_, fun x => ⟨?_, ?_⟩, fun ψ hψ hψφ y => ⟨?_, ?_⟩⟩
  · simp only [up, ENNReal.iInf_add]
    exact iInf_mono fun x => (add_le_add le_rfl ((mul_le_mul_right (Y.triangle _ y _) c).trans_eq
      (mul_add _ _ _))).trans_eq (add_assoc _ _ _).symm
  · refine iSup_le fun x => tsub_le_iff_right.2 ?_
    calc φ x ≤ (φ x - c * Y.d y (f x)) + c * Y.d y (f x) := le_tsub_add
      _ ≤ (φ x - c * Y.d y (f x)) + (c * Y.d y y' + c * Y.d y' (f x)) :=
          add_le_add le_rfl ((mul_le_mul_right (Y.triangle _ y' _) c).trans_eq (mul_add _ _ _))
      _ ≤ (lo y + c * Y.d y y') + c * Y.d y' (f x) := by
          rw [← add_assoc]
          exact add_le_add (add_le_add (le_iSup (fun x => φ x - c * Y.d y (f x)) x) le_rfl) le_rfl
  · refine le_antisymm ((iInf_le _ x).trans_eq (by rw [Y.d_self, mul_zero, add_zero]))
      (le_iInf fun x' => ?_)
    rw [hf]; exact hφ x' x
  · refine le_antisymm (iSup_le fun x' => tsub_le_iff_right.2 ?_)
      (le_iSup_of_le x (by rw [Y.d_self, mul_zero, tsub_zero]))
    rw [hf]; exact hφ x x'
  · refine iSup_le fun x => tsub_le_iff_right.2 ?_
    rw [← hψφ x]; exact hψ y (f x)
  · refine le_iInf fun x => ?_
    rw [← hψφ x]; exact hψ (f x) y

/-- p. 163: `f_* ⊣ f^*` for every distance-decreasing `f`. -/
theorem star_upper_adjoint (f : Hom X Y) : Bimod.IsAdjoint (Bimod.star f) (Bimod.upper f) := by
  refine ⟨fun x x' => ?_, fun y y' => le_iInf fun x => Y.triangle _ _ _⟩
  exact (iInf_le _ (f.1 x)).trans ((by rw [Y.d_self, zero_add]; exact f.2 x x' :
    Y.d (f.1 x) (f.1 x) + Y.d (f.1 x) (f.1 x') ≤ X.d x x'))

/-- p. 163, Proposition, weaker, with `Y` a symmetric pseudo-emetric space and `X` only in
`Space.{0}`: `Y` is complete in Mathlib's sense exactly when every adjoint pair of bimodules
`X ⇄ Y` is induced by a distance-decreasing map `X → Y`. `cauchy_general` is the Proposition for
every space `Y`, which the paper allows (p. 138). -/
theorem cauchy (Y : Type) [PseudoEMetricSpace Y] :
    CompleteSpace Y ↔
      ∀ (X : Space.{0}) (φ : Bimod X (ofEMetric Y)) (ψ : Bimod (ofEMetric Y) X),
        Bimod.IsAdjoint φ ψ → ∃ f : Hom X (ofEMetric Y), φ = Bimod.star f ∧ ψ = Bimod.upper f := by
  constructor
  · intro hc X φ ψ ⟨h₁, h₂⟩
    have pt : ∀ x : X, ∃ a : Y, (∀ y, φ.φ y x = edist y a) ∧ ∀ y, ψ.φ x y = edist a y := by
      intro x
      have hx : ⨅ y, ψ.φ x y + φ.φ y x ≤ 0 := (h₁ x x).trans_eq (X.d_self x)
      have : ∀ n : ℕ, ∃ y, ψ.φ x y + φ.φ y x < (n : ℝ≥0∞)⁻¹ := fun n =>
        iInf_lt_iff.1 (hx.trans_lt (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)))
      choose s hs using this
      set b := fun n => ψ.φ x (s n) + φ.φ (s n) x
      have hb : Tendsto b atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) fun n => (hs n).le
      have hd : ∀ m n, edist (s m) (s n) ≤ b m + b n := fun m n =>
        ((h₂ (s m) (s n)).trans (iInf_le _ x)).trans (by
          simp only [b]; exact add_le_add le_add_self le_self_add)
      have cs : CauchySeq s := by
        refine EMetric.cauchySeq_iff'.2 fun ε hε => ?_
        obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hb).2 (ε / 2)
          (ENNReal.half_pos hε.ne'))
        refine ⟨N, fun n hn => (hd n N).trans_lt ?_⟩
        calc b n + b N < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN n hn) (hN N le_rfl)
          _ = ε := ENNReal.add_halves ε
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete cs
      have hb₁ : ∀ n, φ.φ (s n) x ≤ b n := fun n => le_add_self
      have hb₂ : ∀ n, ψ.φ x (s n) ≤ b n := fun n => le_self_add
      refine ⟨a, fun y => le_antisymm ?_ ?_, fun y => le_antisymm ?_ ?_⟩
      · have t : Tendsto (fun n => edist y (s n) + b n) atTop (𝓝 (edist y a + 0)) :=
          (tendsto_const_nhds.edist ha).add hb
        rw [add_zero] at t
        exact ge_of_tendsto' t fun n => (φ.left y (s n) x).trans (add_le_add le_rfl (hb₁ n))
      · have t : Tendsto (fun n => φ.φ y x + b n) atTop (𝓝 (φ.φ y x + 0)) :=
          tendsto_const_nhds.add hb
        rw [add_zero] at t
        exact le_of_tendsto_of_tendsto (tendsto_const_nhds.edist ha) t
          (Eventually.of_forall fun n => ((h₂ y (s n)).trans (iInf_le _ x)).trans
            (add_le_add le_rfl (hb₂ n)))
      · have t : Tendsto (fun n => b n + edist (s n) y) atTop (𝓝 (0 + edist a y)) :=
          hb.add (ha.edist tendsto_const_nhds)
        rw [zero_add] at t
        exact ge_of_tendsto' t fun n => (ψ.right x (s n) y).trans (add_le_add (hb₂ n) le_rfl)
      · have t : Tendsto (fun n => b n + ψ.φ x y) atTop (𝓝 (0 + ψ.φ x y)) :=
          hb.add tendsto_const_nhds
        rw [zero_add] at t
        exact le_of_tendsto_of_tendsto (ha.edist tendsto_const_nhds) t
          (Eventually.of_forall fun n => ((h₂ (s n) y).trans (iInf_le _ x)).trans
            (add_le_add (hb₁ n) le_rfl))
    choose f hφ hψ using pt
    refine ⟨⟨f, fun x x' => ?_⟩, Bimod.ext (funext₂ fun y x => hφ x y),
      Bimod.ext (funext₂ fun x y => hψ x y)⟩
    change edist (f x) (f x') ≤ X.d x x'
    rw [← hφ x' (f x)]
    exact (φ.right (f x) x x').trans (by rw [hφ x (f x), edist_self, zero_add])
  · intro h
    refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    set L : Y → ℝ≥0∞ := fun y => ⨅ N, ⨆ n, ⨆ (_ : N ≤ n), edist y (u n)
    have Lle : ∀ y y', L y' ≤ edist y' y + L y := fun y y' => by
      simp only [L, ENNReal.add_iInf]
      refine iInf_mono fun N => iSup₂_le fun n hn => (edist_triangle _ y _).trans
        (add_le_add le_rfl (le_iSup₂_of_le n hn le_rfl))
    have small : ∀ ε > (0 : ℝ≥0∞), ∃ N, ∀ m ≥ N, L (u m) ≤ ε := fun ε hε => by
      obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm => (iInf_le _ N).trans (iSup₂_le fun n hn => (hN m hm n hn).le)⟩
    let φ : Bimod one.{0} (ofEMetric Y) :=
      ⟨fun y _ => L y, fun y' y _ => Lle y y', fun _ _ _ => le_self_add⟩
    let ψ : Bimod (ofEMetric Y) one.{0} :=
      ⟨fun _ y => L y, fun _ _ _ => le_add_self, fun _ y y' => (Lle y y').trans_eq (by
        rw [add_comm]; change L y + edist y' y = L y + edist y y'; rw [edist_comm])⟩
    have adj : Bimod.IsAdjoint φ ψ := by
      refine ⟨fun _ _ => ?_, fun y y' => ?_⟩
      · change ⨅ y, L y + L y ≤ (0 : ℝ≥0∞)
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        obtain ⟨N, hN⟩ := small (ε / 2) (ENNReal.half_pos (by exact_mod_cast hε.ne'))
        exact (iInf_le _ (u N)).trans ((add_le_add (hN N le_rfl) (hN N le_rfl)).trans_eq
          (by rw [ENNReal.add_halves, zero_add]))
      · change edist y y' ≤ ⨅ _ : PUnit, L y + L y'
        refine le_iInf fun _ => ?_
        change edist y y' ≤ (⨅ N, ⨆ n, ⨆ (_ : N ≤ n), edist y (u n)) +
          ⨅ N, ⨆ n, ⨆ (_ : N ≤ n), edist y' (u n)
        rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add
          (iSup₂_le fun n hn => le_iSup₂_of_le (f := fun n (_ : i ≤ n) => edist y (u n)) n
            ((le_max_left i j).trans hn) le_rfl)
          (iSup₂_le fun n hn => le_iSup₂_of_le (f := fun n (_ : j ≤ n) => edist y' (u n)) n
            ((le_max_right i j).trans hn) le_rfl)⟩]
        refine le_iInf fun N => (edist_triangle y (u N) y').trans (add_le_add
          (le_iSup₂_of_le N le_rfl le_rfl) (le_iSup₂_of_le N le_rfl (edist_comm _ _).le))
    obtain ⟨f, hf, -⟩ := h one φ ψ adj
    refine ⟨f.1 ⟨⟩, EMetric.tendsto_atTop.2 fun ε hε => ?_⟩
    have h0 : min ε 1 ≠ 0 := (lt_min hε one_pos).ne'
    have ht : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨N, hN⟩ := small (min ε 1 / 2) (ENNReal.half_pos h0)
    refine ⟨N, fun m hm => ?_⟩
    have := congrArg (fun b : Bimod one (ofEMetric Y) => b.φ (u m) ⟨⟩) hf
    change L (u m) = edist (u m) (f.1 ⟨⟩) at this
    rw [← this]
    exact ((hN m hm).trans_lt (ENNReal.half_lt_self h0 ht)).trans_le (min_le_left _ _)

/-- p. 163, Proposition, for every space: `Y` is Cauchy-complete (`CauchyComplete`, sequences
Cauchy in both orders converge from both sides) exactly when every adjoint pair of bimodules
`X ⇄ Y` is induced by a distance-decreasing map, for every space `X`. The paper does not define
Cauchy completeness for a non-symmetric space; its proof builds the same two-sided sequences. -/
theorem cauchy_general (Y : Space.{0}) :
    CauchyComplete Y ↔
      ∀ (X : Space.{0}) (φ : Bimod X Y) (ψ : Bimod Y X),
        Bimod.IsAdjoint φ ψ → ∃ f : Hom X Y, φ = Bimod.star f ∧ ψ = Bimod.upper f := by
  constructor
  · intro hc X φ ψ ⟨h₁, h₂⟩
    have pt : ∀ x : X, ∃ a : Y, (∀ y, φ.φ y x = Y.d y a) ∧ ∀ y, ψ.φ x y = Y.d a y := by
      intro x
      have hx : ⨅ y, ψ.φ x y + φ.φ y x ≤ 0 := (h₁ x x).trans_eq (X.d_self x)
      have : ∀ n : ℕ, ∃ y, ψ.φ x y + φ.φ y x < (n : ℝ≥0∞)⁻¹ := fun n =>
        iInf_lt_iff.1 (hx.trans_lt (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)))
      choose s hs using this
      set b := fun n => ψ.φ x (s n) + φ.φ (s n) x
      have hb : ∀ ε > (0 : ℝ≥0∞), ∃ N, ∀ n ≥ N, b n < ε := fun ε hε => by
        obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
        exact ⟨N, fun n hn => (hs n).trans_le ((ENNReal.inv_le_inv.2
          (by exact_mod_cast hn)).trans hN.le)⟩
      have hd : ∀ m n, Y.d (s m) (s n) ≤ b m + b n := fun m n =>
        ((h₂ (s m) (s n)).trans (iInf_le _ x)).trans (by
          simp only [b]; exact add_le_add le_add_self le_self_add)
      obtain ⟨a, ha⟩ := hc s fun ε hε => by
        obtain ⟨N, hN⟩ := hb (ε / 2) (ENNReal.half_pos hε.ne')
        exact ⟨N, fun m hm n hn => (hd m n).trans_lt
          ((ENNReal.add_lt_add (hN m hm) (hN n hn)).trans_eq (ENNReal.add_halves ε))⟩
      have near : ∀ ε : ℝ≥0, 0 < ε → ∃ n, b n ≤ ε / 2 ∧ Y.d (s n) a ≤ ε / 2 ∧
          Y.d a (s n) ≤ ε / 2 := fun ε hε => by
        have h2 : (ε : ℝ≥0∞) / 2 > 0 := ENNReal.half_pos (by exact_mod_cast hε.ne')
        obtain ⟨N₁, hN₁⟩ := hb _ h2
        obtain ⟨N₂, hN₂⟩ := ha _ h2
        obtain ⟨c₁, c₂⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
        exact ⟨max N₁ N₂, (hN₁ _ (le_max_left _ _)).le, c₁.le, c₂.le⟩
      have hb₁ : ∀ n, φ.φ (s n) x ≤ b n := fun n => le_add_self
      have hb₂ : ∀ n, ψ.φ x (s n) ≤ b n := fun n => le_self_add
      refine ⟨a, fun y => le_antisymm ?_ ?_, fun y => le_antisymm ?_ ?_⟩ <;>
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_ <;>
        obtain ⟨n, e₁, e₂, e₃⟩ := near ε hε
      · calc φ.φ y x ≤ Y.d y (s n) + φ.φ (s n) x := φ.left _ _ _
          _ ≤ (Y.d y a + Y.d a (s n)) + b n := add_le_add (Y.triangle _ _ _) (hb₁ n)
          _ ≤ (Y.d y a + ε / 2) + ε / 2 := add_le_add (add_le_add le_rfl e₃) e₁
          _ = Y.d y a + ε := by rw [add_assoc, ENNReal.add_halves]
      · calc Y.d y a ≤ Y.d y (s n) + Y.d (s n) a := Y.triangle _ _ _
          _ ≤ (φ.φ y x + ψ.φ x (s n)) + Y.d (s n) a :=
              add_le_add ((h₂ y (s n)).trans (iInf_le _ x)) le_rfl
          _ ≤ (φ.φ y x + ε / 2) + ε / 2 := add_le_add (add_le_add le_rfl ((hb₂ n).trans e₁)) e₂
          _ = φ.φ y x + ε := by rw [add_assoc, ENNReal.add_halves]
      · calc ψ.φ x y ≤ ψ.φ x (s n) + Y.d (s n) y := ψ.right _ _ _
          _ ≤ b n + (Y.d (s n) a + Y.d a y) := add_le_add (hb₂ n) (Y.triangle _ _ _)
          _ ≤ ε / 2 + (ε / 2 + Y.d a y) := add_le_add e₁ (add_le_add e₂ le_rfl)
          _ = Y.d a y + ε := by rw [← add_assoc, ENNReal.add_halves, add_comm]
      · calc Y.d a y ≤ Y.d a (s n) + Y.d (s n) y := Y.triangle _ _ _
          _ ≤ Y.d a (s n) + (φ.φ (s n) x + ψ.φ x y) :=
              add_le_add le_rfl ((h₂ (s n) y).trans (iInf_le _ x))
          _ ≤ ε / 2 + (ε / 2 + ψ.φ x y) := add_le_add e₃ (add_le_add ((hb₁ n).trans e₁) le_rfl)
          _ = ψ.φ x y + ε := by rw [← add_assoc, ENNReal.add_halves, add_comm]
    choose f hφ hψ using pt
    refine ⟨⟨f, fun x x' => ?_⟩, Bimod.ext (funext₂ fun y x => hφ x y),
      Bimod.ext (funext₂ fun x y => hψ x y)⟩
    rw [← hφ x' (f x)]
    exact (φ.right (f x) x x').trans (by rw [hφ x (f x), Y.d_self, zero_add])
  · intro h u hu
    set L : Y → ℝ≥0∞ := fun y => ⨅ N, ⨆ n, ⨆ (_ : N ≤ n), Y.d y (u n)
    set L' : Y → ℝ≥0∞ := fun y => ⨅ N, ⨆ n, ⨆ (_ : N ≤ n), Y.d (u n) y
    have smallL : ∀ ε > (0 : ℝ≥0∞), ∃ N, ∀ m ≥ N, L (u m) ≤ ε ∧ L' (u m) ≤ ε := fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm => ⟨(iInf_le _ N).trans (iSup₂_le fun n hn => (hN m hm n hn).le),
        (iInf_le _ N).trans (iSup₂_le fun n hn => (hN n hn m hm).le)⟩⟩
    let φ : Bimod one.{0} Y := ⟨fun y _ => L y, fun y' y _ => by
        simp only [L, ENNReal.add_iInf]
        exact iInf_mono fun N => iSup₂_le fun n hn => (Y.triangle _ y _).trans
          (add_le_add le_rfl (le_iSup₂_of_le n hn le_rfl)), fun _ _ _ => le_self_add⟩
    let ψ : Bimod Y one.{0} := ⟨fun _ y => L' y, fun _ _ _ => le_add_self, fun _ y y' => by
        simp only [L', ENNReal.iInf_add]
        exact iInf_mono fun N => iSup₂_le fun n hn => (Y.triangle _ y _).trans
          (add_le_add (le_iSup₂_of_le n hn le_rfl) le_rfl)⟩
    have adj : Bimod.IsAdjoint φ ψ := by
      refine ⟨fun _ _ => ?_, fun y y' => ?_⟩
      · change ⨅ y, L' y + L y ≤ (0 : ℝ≥0∞)
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        obtain ⟨N, hN⟩ := smallL (ε / 2) (ENNReal.half_pos (by exact_mod_cast hε.ne'))
        exact (iInf_le _ (u N)).trans ((add_le_add (hN N le_rfl).2 (hN N le_rfl).1).trans_eq
          (by rw [ENNReal.add_halves, zero_add]))
      · change Y.d y y' ≤ ⨅ _ : PUnit, L y + L' y'
        refine le_iInf fun _ => ?_
        change Y.d y y' ≤ (⨅ N, ⨆ n, ⨆ (_ : N ≤ n), Y.d y (u n)) +
          ⨅ N, ⨆ n, ⨆ (_ : N ≤ n), Y.d (u n) y'
        rw [ENNReal.iInf_add_iInf fun i j => ⟨max i j, add_le_add
          (iSup₂_le fun n hn => le_iSup₂_of_le (f := fun n (_ : i ≤ n) => Y.d y (u n)) n
            ((le_max_left i j).trans hn) le_rfl)
          (iSup₂_le fun n hn => le_iSup₂_of_le (f := fun n (_ : j ≤ n) => Y.d (u n) y') n
            ((le_max_right i j).trans hn) le_rfl)⟩]
        exact le_iInf fun N => (Y.triangle y (u N) y').trans (add_le_add
          (le_iSup₂_of_le N le_rfl le_rfl) (le_iSup₂_of_le N le_rfl le_rfl))
    obtain ⟨f, hf, hg⟩ := h one φ ψ adj
    refine ⟨f.1 ⟨⟩, fun ε hε => ?_⟩
    have h0 : min ε 1 ≠ 0 := (lt_min hε one_pos).ne'
    have ht : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨N, hN⟩ := smallL (min ε 1 / 2) (ENNReal.half_pos h0)
    refine ⟨N, fun m hm => ⟨?_, ?_⟩⟩
    · have := congrArg (fun b : Bimod one Y => b.φ (u m) ⟨⟩) hf
      change L (u m) = Y.d (u m) (f.1 ⟨⟩) at this
      rw [← this]
      exact (((hN m hm).1).trans_lt (ENNReal.half_lt_self h0 ht)).trans_le (min_le_left _ _)
    · have := congrArg (fun b : Bimod Y one => b.φ ⟨⟩ (u m)) hg
      change L' (u m) = Y.d (f.1 ⟨⟩) (u m) at this
      rw [← this]
      exact (((hN m hm).2).trans_lt (ENNReal.half_lt_self h0 ht)).trans_le (min_le_left _ _)

/-- On a symmetric space, `CauchyComplete` is Mathlib's completeness, by `cauchy` and
`cauchy_general`. -/
theorem cauchyComplete_iff (Y : Type) [PseudoEMetricSpace Y] :
    CauchyComplete (ofEMetric Y) ↔ CompleteSpace Y :=
  (cauchy_general _).trans (cauchy Y).symm

/-! ## 4. Free `R`-categories -/

/-- p. 165, as printed: the least-cost distance `inf_{x₁ ... xₙ} [γ (x, x₁) + ... + γ (xₙ, x')]`
need not vanish from a point to itself, so it is not the free space: the coproduct misses the
empty path, the identity of the free category. The graphs of the paper need not be reflexive: "an
`R`-graph is just an arbitrary assignment `γ` of quantities to pairs of points" (p. 165), a
`V`-graph being "any `X × X`-indexed family of objects of `V`" (p. 164). For `V = S` the same
coproduct misses the empty word of the free monoid. On a reflexive graph the printed distance is
the free one (`printedFree_eq_of_refl`). -/
theorem printedFree_not_space : ∃ (γ : Unit → Unit → ℝ≥0∞), printedFree γ () () ≠ 0 := by
  refine ⟨fun _ _ => ⊤, ?_⟩
  have : ∀ l, printedCost (fun _ _ => (⊤ : ℝ≥0∞)) () l () = ⊤ := by
    intro l; cases l <;> simp [printedCost]
  simp [printedFree, this]

theorem pathCost_concat {P : Type u} (γ : P → P → ℝ≥0∞) (x x' : P) (l : List P) :
    pathCost γ x (l ++ [x']) x' = printedCost γ x l x' := by
  induction l generalizing x with
  | nil => simp [pathCost, printedCost]
  | cons y l ih => simp only [List.cons_append, pathCost, printedCost, ih]

theorem printedFree_le_pathCost {P : Type u} (γ : P → P → ℝ≥0∞) (x x' y : P) (l : List P) :
    printedFree γ x x' ≤ pathCost γ x (y :: l) x' := by
  induction l generalizing x y with
  | nil =>
    by_cases h : y = x'
    · subst h; exact (iInf_le _ []).trans_eq (by simp [pathCost, printedCost])
    · simp [pathCost, h]
  | cons z l ih =>
    calc printedFree γ x x' ≤ γ x y + printedFree γ y x' := by
          rw [printedFree, printedFree, ENNReal.add_iInf]
          exact le_iInf fun m => iInf_le_of_le (y :: m) le_rfl
      _ ≤ _ := add_le_add le_rfl (ih y z)

/-- p. 165, corrected: the free distance is `0` on the diagonal and the printed one elsewhere. -/
theorem freeDist_eq {P : Type u} (γ : P → P → ℝ≥0∞) (x x' : P) :
    freeDist γ x x' = min (ofTruth (x = x')) (printedFree γ x x') := by
  refine le_antisymm (le_min ?_ (le_iInf fun l => (iInf_le _ (l ++ [x'])).trans_eq
    (pathCost_concat γ x x' l))) (le_iInf fun l => ?_)
  · by_cases h : x = x'
    · subst h; exact (iInf_le _ []).trans_eq (by simp [pathCost, ofTruth])
    · simp [ofTruth, h]
  · cases l with
    | nil => exact (min_le_left _ _).trans_eq (by simp [pathCost, ofTruth])
    | cons y l => exact (min_le_right _ _).trans (printedFree_le_pathCost γ x x' y l)

/-- p. 165: on a reflexive graph, `γ (x, x) = 0`, the printed least-cost distance is the free
one, since the one-step path from a point to itself costs nothing. -/
theorem printedFree_eq_of_refl {P : Type u} (γ : P → P → ℝ≥0∞) (h : ∀ x, γ x x = 0) (x x' : P) :
    printedFree γ x x' = freeDist γ x x' := by
  rw [freeDist_eq]
  by_cases hx : x = x'
  · subst hx
    have : printedFree γ x x = 0 := le_antisymm ((iInf_le _ []).trans_eq (h x)) bot_le
    simp [this, ofTruth]
  · simp [ofTruth, hx]

/-- p. 164: each edge of `γ` is a path, so the vertices form a graph morphism `γ → free γ`. -/
theorem free_le {P : Type u} (γ : P → P → ℝ≥0∞) (x x' : P) : (free γ).d x x' ≤ γ x x' :=
  (iInf_le _ [x']).trans_eq (by simp [pathCost])

/-- p. 164, the free space is left adjoint to the forgetful functor: a map from the vertices
decreases distances from `free γ` exactly when it is a graph morphism from `γ`. -/
theorem free_universal {P : Type u} (γ : P → P → ℝ≥0∞) (g : P → Y) :
    Nonexpansive (free γ) Y g ↔ ∀ x x', Y.d (g x) (g x') ≤ γ x x' := by
  constructor
  · intro h x x'
    exact (h x x').trans (free_le γ x x')
  · intro h x x'
    refine le_iInf fun l => ?_
    induction l generalizing x with
    | nil =>
      by_cases hx : x = x'
      · subst hx; simp [Y.d_self]
      · simp only [pathCost]; split_ifs with h'; exacts [absurd h' hx, le_top]
    | cons y l ih =>
      exact (Y.triangle _ (g y) _).trans (add_le_add (h x y) (ih y))

/-! ## 5. Further remarks -/

/-- p. 166: the trace of `f_*` is `inf_a A (a, f a)`. This unfolds `Bimod.trace`, defined as the
infimum of `α (a, a)`, a reduction of the coequaliser of p. 165 in the poset `R`, where both
arrows are equal and the coequaliser is the coproduct. The reduction is not the paper's and is not
proved here. -/
theorem trace_star {A : Space.{u}} (f : Hom A A) :
    (Bimod.star f).trace = ⨅ a, A.d a (f.1 a) := rfl

/-- p. 166: "the vanishing of the trace is related to the existence of fixed points": a fixed
point makes it vanish. -/
theorem trace_eq_zero_of_fixed {A : Space.{u}} (f : Hom A A) (a : A) (h : f.1 a = a) :
    (Bimod.star f).trace = 0 :=
  le_antisymm ((iInf_le _ a).trans_eq (by simp [Bimod.star, h, A.d_self])) bot_le

end DisCoLean.Statements.LawvereMetric
