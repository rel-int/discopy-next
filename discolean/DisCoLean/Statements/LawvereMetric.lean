import DisCoLean.LawvereMetric
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Order.Filter.ENNReal

/-! # Metric spaces as enriched categories

The statements of F. William Lawvere, *Metric spaces, generalized logic, and closed categories*
(1973), sections 1 and 2 and the 2002 commentary, for the closed category `R` of quantities
`[0, ∞]`, by the page numbers of 1973; sections 3 to 5 are in
`DisCoLean.Statements.LawvereBimodule`. The paper numbers few of its statements; each docstring
names the page and says where the Lean differs. Left out: the normed categories and the
convex-set metric of p. 139 (an exercise and a sketch), and the cases `V = S, Ab, 2` of the
general constructions.
-/

open CategoryTheory MonoidalCategory DisCoLean.LawvereMetric Filter Topology
open scoped ENNReal NNReal

universe u v w

namespace DisCoLean.Statements.LawvereMetric

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

/-! ## 1. Closed categories, strong categories, closed functors -/

/-- p. 141: in `R` the hom–tensor adjointness is `b ≥ c - a ↔ a + b ≥ c`. It is Mathlib's
`MonoidalClosed` structure on `Cost`. -/
theorem hom_tensor (a b c : Cost) :
    Nonempty (b ⟶ (ihom a).obj c) ↔ Nonempty (a ⊗ b ⟶ c) :=
  ⟨fun ⟨f⟩ => ⟨((ihom.adjunction a).homEquiv b c).symm f⟩,
    fun ⟨g⟩ => ⟨(ihom.adjunction a).homEquiv b c g⟩⟩

/-- p. 145: the values of truncated subtraction at `∞`. -/
theorem sub_top (a v : ℝ≥0∞) (ha : a ≠ ⊤) :
    (⊤ : ℝ≥0∞) - ⊤ = 0 ∧ ⊤ - a = ⊤ ∧ v - ⊤ = 0 := by
  lift a to ℝ≥0 using ha
  exact ⟨tsub_self _, ENNReal.top_sub_coe, tsub_eq_zero_of_le le_top⟩

/-- p. 146: `a ≥ v ↔ 0 ≥ v - a`, the composition `(b - a) + (c - b) ≥ c - a` of `R` with itself,
and the double dualisation `u ≥ b - (b - u)`. -/
theorem sub_laws (a b c u v : ℝ≥0∞) :
    (v ≤ a ↔ v - a ≤ 0) ∧ c - a ≤ (b - a) + (c - b) ∧ b - (b - u) ≤ u :=
  ⟨by rw [nonpos_iff_eq_zero, tsub_eq_zero_iff_le], tsub_le_tsub_add_tsub.trans_eq (add_comm _ _),
    tsub_tsub_le⟩

/-- p. 145: the subsets of a set with `⊇` as morphisms, `∪` as tensor and difference as hom form
a closed category: `a ∪ u ⊇ v ↔ u ⊇ v - a`. -/
theorem sets_closed {α : Type u} (a u v : Set α) : v ⊆ a ∪ u ↔ v \ a ⊆ u :=
  Set.sdiff_subset_iff.symm

/-- p. 147: an `R`-category is an arbitrary generalised metric space. A distance is the hom of
a `Cost`-category exactly when `d a a = 0` and the triangle inequality hold, ... -/
theorem enriched_iff (P : Type u) (d : P → P → ℝ≥0∞) :
    (∃ E : EnrichedCategory Cost P, ∀ a b, (E.Hom a b).val = d a b) ↔
      (∀ a, d a a = 0) ∧ ∀ a b c, d a c ≤ d a b + d b c := by
  constructor
  · rintro ⟨E, h⟩
    refine ⟨fun a => ?_, fun a b c => ?_⟩
    · rw [← h]; exact (@ofEnriched P E).d_self a
    · rw [← h, ← h, ← h]; exact (@ofEnriched P E).triangle a b c
  · rintro ⟨h₁, h₂⟩
    exact ⟨toEnriched P d h₁ h₂, fun _ _ => rfl⟩

/-- ... and a `Cost`-category is determined by its distance: the associativity and unit axioms
"are automatic" (p. 138). -/
theorem enriched_ext {P : Type u} (E E' : EnrichedCategory Cost P)
    (h : ∀ a b, (E.Hom a b).val = (E'.Hom a b).val) : E = E' := by
  have hom : E.Hom = E'.Hom := funext₂ fun a b => Cost.ext (h a b)
  obtain ⟨H, i, c, _, _, _⟩ := E
  obtain ⟨H', i', c', _, _, _⟩ := E'
  cases hom
  have : i = i' := funext fun _ => Subsingleton.elim _ _
  have : c = c' := funext₃ fun _ _ _ => Subsingleton.elim _ _
  subst_vars
  rfl

/-- p. 149: an `R`-functor is a distance-decreasing map. -/
theorem enrichedFunctor_iff (f : X → Y) :
    (∃ F : EnrichedFunctor Cost X.pt Y.pt, F.obj = f) ↔ Nonexpansive X Y f := by
  constructor
  · rintro ⟨F, rfl⟩ a b
    exact (F.map a b).down
  · intro h
    exact ⟨⟨f, fun a b => ⟨h a b⟩, fun _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _⟩, rfl⟩

/-- p. 148: `sym (X)` is isomorphic to its opposite, here equal. -/
theorem sym_op (a b : X) : X.sym.op.d a b = X.sym.d a b := add_comm _ _

/-- p. 148: `R` is a space by its internal hom, `R (a, b) = Hom (a, b) = b - a`, ... -/
theorem R_d (a b : ℝ≥0∞) : R.d a b = ((ihom (⟨a⟩ : Cost)).obj ⟨b⟩).val := rfl

/-- p. 139: the other symmetrisation `max (X (a, b), X (b, a))` is symmetric and lies between `X`
and `sym (X)`. -/
theorem symMax_le_sym (a b : X) :
    X.symMax.d a b = X.symMax.d b a ∧ X.d a b ≤ X.symMax.d a b ∧ X.symMax.d a b ≤ X.sym.d a b :=
  ⟨max_comm _ _, le_max_left _ _, max_le le_self_add le_add_self⟩

/-- p. 139: the Hausdorff distance of two points is their distance. -/
theorem hausdorff_singleton (a b : X) :
    (hausdorff X).d ({a} : Set X) ({b} : Set X) = X.d a b := by
  simp [hausdorff]

/-- ... and `sym (R)` is the usual distance, here on the finite quantities. -/
theorem sym_R (a b : ℝ≥0) : R.sym.d (a : ℝ≥0∞) (b : ℝ≥0∞) = edist a b := by
  change ((b : ℝ≥0∞) - a) + ((a : ℝ≥0∞) - b) = edist a b
  rw [edist_nndist, NNReal.nndist_eq]
  rcases le_total a b with h | h
  · simp [tsub_eq_zero_of_le h, ← ENNReal.coe_sub]
  · simp [tsub_eq_zero_of_le h, ← ENNReal.coe_sub]

/-- p. 150: a closed functor `R → R` is a monotone map `λ` with `0 ≥ λ 0` and
`λ u + λ v ≥ λ (u + v)`; a functor `Cost ⥤ Cost` is a monotone map, and its lax monoidal
structures are exactly these two inequalities. -/
theorem laxMonoidal_iff (F : Cost ⥤ Cost) :
    Nonempty F.LaxMonoidal ↔
      (F.obj (𝟙_ Cost)).val = 0 ∧ ∀ u v, (F.obj (u ⊗ v)).val ≤ (F.obj u).val + (F.obj v).val := by
  constructor
  · rintro ⟨L⟩
    exact ⟨le_antisymm L.ε.down bot_le, fun u v => (L.μ u v).down⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨{ ε := ⟨h₁.le⟩
             μ := fun u v => ⟨h₂ u v⟩
             μ_natural_left := fun _ _ => Subsingleton.elim _ _
             μ_natural_right := fun _ _ => Subsingleton.elim _ _
             associativity := fun _ _ _ => Subsingleton.elim _ _
             left_unitality := fun _ => Subsingleton.elim _ _
             right_unitality := fun _ => Subsingleton.elim _ _ }⟩

/-- p. 150: an outer measure is a closed functor from a ring of sets, with `∪` as tensor, to `R`,
so that `measureSpace` is a space (p. 151). -/
theorem outerMeasure_closed {α : Type u} (μ : MeasureTheory.OuterMeasure α) :
    Monotone μ ∧ μ ∅ = 0 ∧ ∀ a b, μ (a ∪ b) ≤ μ a + μ b :=
  ⟨fun _ _ h => MeasureTheory.measure_mono h, MeasureTheory.measure_empty,
    fun _ _ => MeasureTheory.measure_union_le _ _⟩

/-- p. 151: multiplication by a constant is a closed functor, so that a `c`-Lipschitz map is an
`R`-functor `c X → Y`. -/
theorem mul_closed (c : ℝ≥0∞) :
    Monotone (c * ·) ∧ c * 0 = 0 ∧ ∀ u v, c * (u + v) ≤ c * u + c * v :=
  ⟨fun _ _ h => by simp only; gcongr, mul_zero c, fun u v => (mul_add c u v).le⟩

/-- p. 151: a `c`-Lipschitz map `X → Y` is an `R`-functor `c X → Y`. -/
theorem lipschitz_nonexpansive (c : ℝ≥0∞) (f : X → Y) :
    Nonexpansive (X.map (c * ·) (mul_closed c).1 (mul_closed c).2.1 (mul_closed c).2.2) Y f ↔
      ∀ a b, Y.d (f a) (f b) ≤ c * X.d a b :=
  Iff.rfl

/-- 2002 commentary, p. 3: "the square root, but not squaring, is monoidal". -/
theorem sqrt_closed :
    (Monotone fun u : ℝ≥0∞ => u ^ (1 / 2 : ℝ)) ∧ (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 ∧
      (∀ u v : ℝ≥0∞, (u + v) ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) + v ^ (1 / 2 : ℝ)) ∧
      ¬∀ u v : ℝ≥0∞, (u + v) ^ 2 ≤ u ^ 2 + v ^ 2 :=
  ⟨ENNReal.monotone_rpow_of_nonneg (by norm_num), ENNReal.zero_rpow_of_pos (by norm_num),
    fun u v => ENNReal.rpow_add_le_add_rpow u v (by norm_num) (by norm_num),
    fun h => by have := h 1 1; norm_num at this⟩

/-- p. 152: `R_max`, with `max` as tensor, is cartesian closed: `max` is the product of `R`
(`w ≥ max u v ↔ w ≥ u ∧ w ≥ v`) and `Hom (a, v) = v` if `v > a`, `0` otherwise. -/
theorem max_closed (a b c u v w : ℝ≥0∞) :
    (max u v ≤ w ↔ u ≤ w ∧ v ≤ w) ∧ (c ≤ max a b ↔ maxHom a c ≤ b) := by
  refine ⟨max_le_iff, ?_⟩
  unfold maxHom
  split_ifs with h
  · rw [le_max_iff]
    exact ⟨fun h' => h'.resolve_left (not_le.2 h), Or.inr⟩
  · exact ⟨fun _ => bot_le, fun _ => le_max_of_le_left (not_lt.1 h)⟩

/-- p. 152: the identity `R_max → R` is a closed functor, `u + v ≥ max (u, v)`, and induces the
inclusion of ultrametric spaces (`ultrametric`) into metric spaces. -/
theorem max_le_add (u v : ℝ≥0∞) : max u v ≤ u + v := max_le le_self_add le_add_self

/-- p. 152: the `max` distance on `A × X` is at most the sum distance of `A ⊗ X`, by
`max_le_add`. -/
theorem prod_le_tensor (A : Space.{u}) (X : Space.{v}) (p q : A × X) :
    (A.prod X).d p q ≤ (A.tensor X).d p q :=
  max_le_add _ _

/-! ## 2. Functor categories, Yoneda embedding, adequacy, comprehension -/

/-- p. 153: the bijection between `R`-functors `A ⊗ X → Y` and `X → Y ^ A`. -/
theorem curry (A : Space.{u}) (X : Space.{v}) (Y : Space.{w}) (f : A × X → Y) :
    Nonexpansive (A.tensor X) Y f ↔
      ∃ g : Hom X (A.fn Y), ∀ x a, (g.1 x).1 a = f (a, x) := by
  constructor
  · intro h
    refine ⟨⟨fun x => ⟨fun a => f (a, x), fun a a' => (h (a, x) (a', x)).trans_eq ?_⟩, ?_⟩,
      fun _ _ => rfl⟩
    · change A.d a a' + X.d x x = A.d a a'
      rw [X.d_self, add_zero]
    · intro x x'
      refine iSup_le fun a => (h (a, x) (a, x')).trans_eq ?_
      change A.d a a + X.d x x' = X.d x x'
      rw [A.d_self, zero_add]
  · rintro ⟨g, hg⟩ ⟨a, x⟩ ⟨a', x'⟩
    change Y.d (f (a, x)) (f (a', x')) ≤ A.d a a' + X.d x x'
    rw [← hg x a, ← hg x' a']
    refine (Y.triangle _ ((g.1 x).1 a') _).trans (add_le_add ((g.1 x).2 a a') ?_)
    exact (le_iSup (fun a => Y.d ((g.1 x).1 a) ((g.1 x').1 a)) a').trans (g.2 x x')

/-- p. 154, Yoneda's lemma: `a ↦ A (-, a)` is an isometric embedding of `A` into `R ^ Aᵒᵖ` with
the sup distance. -/
theorem yoneda_isometry (A : Space.{u}) (a b : A) :
    (A.op.fn R).d (yoneda A a) (yoneda A b) = A.d a b := by
  change ⨆ x, (A.d x b - A.d x a) = A.d a b
  exact le_antisymm (iSup_le fun x => tsub_le_iff_left.2 (A.triangle x a b))
    (le_iSup_of_le a (by rw [A.d_self, tsub_zero]))

/-- The Yoneda lemma proper, the "Cayley-Hausdorff-Yoneda lemma" of the 2002 commentary:
`R ^ Aᵒᵖ (A (-, a), φ) = φ a`. The 1973 paper states only the corollary above. -/
theorem yoneda_lemma (A : Space.{u}) (a : A) (φ : (A.op.fn R : Space)) :
    (A.op.fn R).d (yoneda A a) φ = φ.1 a := by
  change ⨆ x, (φ.1 x - A.d x a) = φ.1 a
  refine le_antisymm (iSup_le fun x => tsub_le_iff_right.2 ?_)
    (le_iSup_of_le a (by rw [A.d_self, tsub_zero]))
  exact tsub_le_iff_left.1 (φ.2 a x)

/-- p. 155, Proposition: a dense map is adequate. The paper asks `i` to be distance-decreasing
from a space `A`; the proof does not use it. -/
theorem dense_adequate {A : Type v} (i : A → X) (h : Dense X i) : Adequate X i := by
  intro x₁ x₂
  refine le_antisymm ?_ (iSup_le fun a => tsub_le_iff_left.2 (X.triangle _ x₁ x₂))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h₀ : ⨅ a, (X.d x₁ (i a) + X.d (i a) x₁) < ε := by
    rw [← h x₁ x₁, X.d_self]; exact_mod_cast hε
  obtain ⟨a, ha⟩ := iInf_lt_iff.1 h₀
  calc X.d x₁ x₂ ≤ X.d x₁ (i a) + X.d (i a) x₂ := X.triangle _ _ _
    _ ≤ X.d x₁ (i a) + ((X.d (i a) x₂ - X.d (i a) x₁) + X.d (i a) x₁) :=
        add_le_add le_rfl le_tsub_add
    _ = (X.d (i a) x₂ - X.d (i a) x₁) + (X.d x₁ (i a) + X.d (i a) x₁) := by ring
    _ ≤ (⨆ a, (X.d (i a) x₂ - X.d (i a) x₁)) + ε :=
        add_le_add (le_iSup (fun a => X.d (i a) x₂ - X.d (i a) x₁) a) ha.le

/-- p. 155: for the discrete space on `ℕ`, `R ^ Aᵒᵖ` is the space of all sequences of
quantities: every sequence decreases distances. -/
theorem discrete_presheaf (s : ℕ → ℝ≥0∞) : Nonexpansive (discrete ℕ).op R s := by
  intro x y
  simp only [Space.op, discrete]
  split_ifs with h
  · subst h; simp
  · exact le_top

/-- p. 155, Corollary: a separable space, one with a dense map from the discrete `ℕ`, maps into
the sequences with the (non-symmetric) sup distance by a distance-preserving map, injective only
when `X` is separated. -/
theorem separable_embedding (i : ℕ → X) (h : Dense X i) :
    ∃ e : X → ((discrete ℕ).op.fn R : Space),
      ∀ x y, ((discrete ℕ).op.fn R).d (e x) (e y) = X.d x y :=
  ⟨fun x => ⟨fun n => X.d (i n) x, discrete_presheaf _⟩, fun x y =>
    (dense_adequate i h x y).symm⟩

/-- p. 156: the distance from the image of `p`, `φ_p (b) = inf_e B (p e, b)`, is an `R`-functor
`B → R`. -/
theorem distFrom_nonexpansive {E : Type v} (B : Space.{u}) (p : E → B) :
    Nonexpansive B R (distFrom B p) := by
  intro b b'
  change distFrom B p b' - distFrom B p b ≤ B.d b b'
  refine tsub_le_iff_left.2 ?_
  rw [distFrom, distFrom, ENNReal.iInf_add]
  exact iInf_mono fun e => B.triangle _ _ _

/-- p. 157, the comprehension scheme, corrected: `p` factors through `{B | φ}` exactly when
`φ_p ⟶ φ`, i.e. `inf_e B (p e, b) ≥ φ b` for all `b`. The paper prints `≤`, refuted by
`comprehension_printed`; its case `V = 2` just above, `φ_p ⊢ φ`, has the right direction. -/
theorem comprehension_adjunction {E : Type v} (B : Space.{u}) (p : E → B) (φ : Hom B R) :
    (∀ e, p e ∈ comprehension φ.1) ↔ ∀ b, φ.1 b ≤ distFrom B p b := by
  constructor
  · intro h b
    refine le_iInf fun e => ?_
    have := tsub_le_iff_left.1 (φ.2 (p e) b)
    rwa [show φ.1 (p e) = 0 from h e, zero_add] at this
  · intro h e
    exact le_antisymm ((h (p e)).trans ((iInf_le _ e).trans_eq (B.d_self _))) bot_le

/-- p. 157, as printed: "`Im (p) ⊆ {B | φ}` iff `inf_e B (p e, b) ≤ φ (b)` for all `b`" is false,
for the identity of the point and the constant `1`. -/
theorem comprehension_printed :
    ¬∀ (B : Space.{0}) (E : Type) (p : E → B) (φ : Hom B R),
      (∀ e, p e ∈ comprehension φ.1) ↔ ∀ b, distFrom B p b ≤ φ.1 b := by
  intro h
  have := (h one PUnit (fun x => x) ⟨fun _ => 1, fun _ _ => by simp [one]⟩).2
    (fun _ => (iInf_le _ ⟨⟩).trans (by simp [one])) ⟨⟩
  exact one_ne_zero this

/-- p. 157, weaker: `{B | φ_p}` is the closure of the image of `p`, for a symmetric space, since
the paper names no topology. The paper's `p ≅ {B | φ_p}` is an isomorphism over `B`, which also
asks `p` to be an inclusion; this states only that the zero set of `φ_p` is the closure. For a
non-symmetric space the zero set of `φ_p` is the closure for the
backward balls `{x | d (x, b) < ε}`, and the forward balls can give another (`d (0, 1) = 0`,
`d (1, 0) = 1`, the subset `{0}`), so no general version is stated. -/
theorem comprehension_distFrom (B : Type u) [PseudoEMetricSpace B] {E : Type v} (p : E → B) :
    comprehension (distFrom (ofEMetric B) p) = closure (Set.range p) := by
  refine Set.ext fun (b : B) => (Iff.trans ?_ Metric.mem_closure_iff_infEDist_zero.symm)
  rw [Metric.infEDist, iInf_range]
  change (⨅ e, edist (p e) b) = 0 ↔ (⨅ e, edist b (p e)) = 0
  simp_rw [edist_comm]

/-- p. 158: there are `R`-functors `B → R` that are not distances from a set. -/
theorem exists_not_distFrom :
    ∃ (B : Space.{0}) (φ : Hom B R), ∀ (E : Type) (p : E → B), φ.1 ≠ distFrom B p := by
  refine ⟨one, ⟨fun _ => 1, fun _ _ => by simp [one]⟩, fun E p h => ?_⟩
  have h₁ := congrFun h ⟨⟩
  simp only [distFrom, one] at h₁
  rcases isEmpty_or_nonempty E with hE | hE
  · rw [iInf_of_empty] at h₁; exact ENNReal.one_ne_top h₁
  · rw [iInf_const] at h₁; exact one_ne_zero h₁

/-! ## The 2002 commentary -/

/-- p. 3: the inclusion of truth values in `R`, true as `0` and false as `∞`, has a left adjoint
`π₀` (finiteness) and a right adjoint (vanishing), a morphism `u ⟶ v` of `R` being `u ≥ v`. -/
theorem truth_adjoints (p : Prop) (u : ℝ≥0∞) :
    ((u < ⊤ → p) ↔ ofTruth p ≤ u) ∧ (u ≤ ofTruth p ↔ (p → u = 0)) := by
  unfold ofTruth
  by_cases hp : p <;> simp [hp, lt_top_iff_ne_top]

/-- p. 3: all three are monoidal. -/
theorem truth_monoidal (p q : Prop) (u v : ℝ≥0∞) :
    ofTruth (p ∧ q) = ofTruth p + ofTruth q ∧ ofTruth True = 0 ∧
      (u + v < ⊤ ↔ u < ⊤ ∧ v < ⊤) ∧ (u + v = 0 ↔ u = 0 ∧ v = 0) := by
  refine ⟨?_, by simp [ofTruth], ENNReal.add_lt_top, add_eq_zero⟩
  unfold ofTruth
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

end DisCoLean.Statements.LawvereMetric
