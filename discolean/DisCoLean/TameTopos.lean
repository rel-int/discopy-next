import DisCoLean.TamePolynomial
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Sites.Limits

/-! # From the partition predicate to the topos

Menni's proof of Proposition 10.6 (pages 565 to 566) reduces the total order of the interval in
the sheaf topos to local surjectivity of `P + Pᵒᵖ ⟶ I²` for the partition topology, where
`P ⊆ I × I` is the presheaf of pairs `α ≤ β`. This file builds the one-object site of a monoid of
endomaps of `I` that lies in `Uni` and is closed under rescaled restriction, its partition topology,
and the order `P ⊔ Pᵒᵖ ↪ I × I`, and proves that the sheafified comparison with `a(I) × a(I)` is an
epimorphism exactly when the partition predicate `TotallyOrdered` holds
(`IntervalMonoid.toposTotallyOrdered_iff`). This is the totality step of Proposition 10.6 only; the
geometric morphism to simplicial sets preserving pieces that the proposition also constructs is not
stated.

Applied twice, it answers Menni's question on page 566 for the usual order of `I`: yes for his
polynomial site `A` (and for `L` and the piecewise-polynomial maps), no for his site `C` of the
continuous maps for which partitions are stable, which Turcio's Proposition 2.3 identifies with the
unilateral maps `Uni`. That another order on `I` in the topos of `C` could be total is not
excluded. `totallyOrdered_of_ordConnected` covers every monoid in which the set where `α ≤ β` is a
finite union of points and intervals, e.g. the continuous definable maps of an o-minimal structure
on the reals.

The site is a one-object presentation: its maps are the restrictions to `I` of the maps of `M`, and
its covers contain the affine pieces of a partition. For `L`, `A` and `C` it is dense in Menni's
site of intervals (pp. 562 and 566), since each nondegenerate interval is affinely isomorphic to `I`
and a point is a retract of `I` by constants, and his topology restricts to these sieves; that
comparison is informal and specific to these examples, since a general `M` need not contain the
constants.

Prior work. Barton and Commelin, *Model categories for o-minimal geometry* (2021,
[arXiv:2108.11952](https://arxiv.org/abs/2108.11952)), Proposition 11.5, prove that the interval
is totally ordered in the topos of sheaves on all closed and bounded definable sets of an
o-minimal structure, of every dimension, for finite jointly surjective families of proper maps,
for Lawvere's reason: the closed triangle `x ≤ y` and its transpose cover the square. Their site
has objects of every dimension; the one here is a monoid of maps of the interval with partitions,
the setting of Lawvere's problem and of Menni's page 566. Their Section 13.3 also recalls the PL
topos of Marra and Menni, on polyhedra with piecewise-linear maps and finite closed covers. -/

open Set _root_.Polynomial CategoryTheory Limits

namespace DisCoLean.TameInterval

/-! ## Closure under rescaled restriction -/

theorem rescale_mapsTo {m : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hm : MapsTo m (Icc a b) (Icc c d)) :
    MapsTo (fun u => (m (a + (b - a) * u) - c) / (d - c)) I I := fun u hu => by
  have hφ : a + (b - a) * u ∈ Icc a b := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have := hm hφ
  have hdc : 0 < d - c := sub_pos.2 hcd
  exact ⟨div_nonneg (by linarith [this.1]) hdc.le, (div_le_one hdc).2 (by linarith [this.2])⟩

theorem rescale_poly (p : _root_.Polynomial ℝ) (a b c d : ℝ) (u : ℝ) :
    (p.eval (a + (b - a) * u) - c) / (d - c) =
      ((p.comp (C (b - a) * X + C a) - C c) * C (d - c)⁻¹).eval u := by
  simp only [eval_mul, eval_sub, eval_comp, eval_add, eval_C, eval_X]
  rw [add_comm ((b - a) * u) a, div_eq_mul_inv]

theorem Polynomial.restrictionClosed : RestrictionClosed Polynomial := by
  rintro m ⟨-, p, hp⟩ a b c d _ hab _ _ hcd _ hmaps
  exact ⟨rescale_mapsTo hab hcd hmaps, _, fun u => by
    simp only [hp]; exact rescale_poly p a b c d u⟩

theorem Linear.restrictionClosed : RestrictionClosed Linear := by
  rintro m ⟨-, s, t, hst⟩ a b c d _ hab _ _ hcd _ hmaps
  refine ⟨rescale_mapsTo hab hcd hmaps, s * (b - a) / (d - c), (s * a + t - c) / (d - c),
    fun u => ?_⟩
  simp only [hst]
  have : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  field_simp
  ring

/-- A step of at most `ε / (b - a)` is one of at most `ε` after scaling by `b - a`. -/
theorem mul_le_of_le_div {a b y ε : ℝ} (hba : 0 < b - a) (h : y ≤ ε / (b - a)) :
    (b - a) * y ≤ ε := by
  calc (b - a) * y ≤ (b - a) * (ε / (b - a)) := mul_le_mul_of_nonneg_left h hba.le
    _ = ε := by field_simp

theorem Uni.restrictionClosed : RestrictionClosed Uni := by
  rintro m ⟨⟨hcont, -⟩, huni⟩ a b c d ha hab hb hc hcd hd hmaps
  have hba : 0 < b - a := sub_pos.2 hab
  have hdc : 0 < d - c := sub_pos.2 hcd
  set φ : ℝ → ℝ := fun u => a + (b - a) * u
  have hφI : ∀ u ∈ I, φ u ∈ I := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hφab : ∀ u ∈ I, φ u ∈ Icc a b := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have mono : ∀ y z, m y ≤ m z → (m y - c) / (d - c) ≤ (m z - c) / (d - c) := fun y z h =>
    div_le_div_of_nonneg_right (by linarith) hdc.le
  refine ⟨⟨?_, rescale_mapsTo hab hcd hmaps⟩, fun t ht => ?_⟩
  · have hφc : ContinuousOn φ I := by fun_prop
    exact ((hcont.comp hφc fun u hu => hφI u hu).sub continuousOn_const).div_const _
  obtain ⟨ε, hε, hr, hl⟩ := huni (φ t) (hφI t ht)
  refine ⟨ε / (b - a), div_pos hε hba, ?_, ?_⟩
  · have hmem : ∀ x ∈ Icc t (t + ε / (b - a)) ∩ I, φ x ∈ Icc (φ t) (φ t + ε) ∩ I :=
      fun x ⟨⟨h1, h2⟩, hx⟩ => by
        refine ⟨⟨by simp only [φ]; nlinarith, ?_⟩, hφI x hx⟩
        have := mul_le_of_le_div hba (show x - t ≤ ε / (b - a) by linarith)
        simp only [φ]; linarith
    rcases hr with h | h
    · exact Or.inl fun x hx => mono _ _ (h _ (hmem x hx))
    · exact Or.inr fun x hx => mono _ _ (h _ (hmem x hx))
  · have hmem : ∀ x ∈ Icc (t - ε / (b - a)) t ∩ I, φ x ∈ Icc (φ t - ε) (φ t) ∩ I :=
      fun x ⟨⟨h1, h2⟩, hx⟩ => by
        refine ⟨⟨?_, by simp only [φ]; nlinarith⟩, hφI x hx⟩
        have := mul_le_of_le_div hba (show t - x ≤ ε / (b - a) by linarith)
        simp only [φ]; linarith
    rcases hl with h | h
    · exact Or.inl fun x hx => mono _ _ (h _ (hmem x hx))
    · exact Or.inr fun x hx => mono _ _ (h _ (hmem x hx))

theorem PP.restrictionClosed : RestrictionClosed PP := by
  classical
  rintro m ⟨⟨hcont, -⟩, r, hr⟩ a b c d ha hab hb hc hcd hd hmaps
  have hba : 0 < b - a := sub_pos.2 hab
  set φ : ℝ → ℝ := fun u => a + (b - a) * u
  have hφI : ∀ u ∈ I, φ u ∈ I := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  refine ⟨⟨?_, rescale_mapsTo hab hcd hmaps⟩, r.image fun e => (e - a) / (b - a),
    fun x y hxy => ?_⟩
  · have hφc : ContinuousOn φ I := by fun_prop
    exact ((hcont.comp hφc fun u hu => hφI u hu).sub continuousOn_const).div_const _
  obtain ⟨hx0, hxy', hy1, hno⟩ := hxy
  have piece : Piece r (φ x) (φ y) := by
    refine ⟨(hφI x ⟨hx0, by linarith⟩).1, by simp only [φ]; nlinarith,
      (hφI y ⟨by linarith, hy1⟩).2, fun e he hin => hno _ (Finset.mem_image_of_mem _ he) ?_⟩
    obtain ⟨h1, h2⟩ := hin
    simp only [φ] at h1 h2
    exact ⟨(lt_div_iff₀ hba).2 (by linarith), (div_lt_iff₀ hba).2 (by linarith)⟩
  obtain ⟨p, hp⟩ := hr _ _ piece
  refine ⟨(p.comp (C (b - a) * X + C a) - C c) * C (d - c)⁻¹, fun z hz => ?_⟩
  show (m (φ z) - c) / (d - c) = _
  rw [hp (φ z) ⟨by simp only [φ]; nlinarith [hz.1], by simp only [φ]; nlinarith [hz.2]⟩]
  exact rescale_poly p a b c d z

/-- The piecewise-polynomial maps, Menni's polynomial site made subcanonical (page 564), are a
tame interval at site level, since two of them differ by a piecewise-polynomial map with finitely
many sign changes. That is the analogue of the local-order step in Menni's Proposition 10.6
(pages 565 to 566) that he invites the reader to check (page 566). The order is carried to the
topos by `IntervalMonoid.toposTotallyOrdered_iff`
(`piecewisePolynomial_toposTotallyOrdered`); Lawvere's further questions (a cartesian closed tame
category whose function spaces have finitely many pieces) are not stated. -/
theorem piecewisePolynomial_tame : IsTameInterval (Piecewise Polynomial) := by
  rw [piecewise_eq_PP]
  refine ⟨fun f hf => hf.1, polynomial_subset_PP ⟨fun x hx => hx, X, fun x => by simp⟩,
    fun f hf g hg => PP.comp hf hg, polynomial_subset_PP,
    fun f hf g hg => PP.max hf hg, fun f hf => PP.stable hf, PP.restrictionClosed,
    PP.totallyOrdered⟩

/-! ## The site of a monoid of endomaps of `I` -/

theorem Partition.bounds (P : Partition) (i : Fin P.n) :
    0 ≤ P.p i.castSucc ∧ P.p i.castSucc < P.p i.succ ∧ P.p i.succ ≤ 1 := by
  have h0 := P.mono.monotone (Fin.zero_le i.castSucc)
  have h1 := P.mono.monotone (Fin.le_last i.succ)
  rw [P.zero] at h0
  rw [P.one] at h1
  exact ⟨h0, P.mono (Fin.castSucc_lt_succ (i := i)), h1⟩

/-- Every point of a piece of a partition is the image of a point of `I`. -/
theorem Partition.piece_surj (P : Partition) (i : Fin P.n) {z : ℝ}
    (hz : z ∈ Icc (P.p i.castSucc) (P.p i.succ)) : ∃ u ∈ I, P.piece i u = z := by
  obtain ⟨-, hlt, -⟩ := P.bounds i
  have hL : 0 < P.p i.succ - P.p i.castSucc := sub_pos.2 hlt
  refine ⟨(z - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc),
    ⟨div_nonneg (by linarith [hz.1]) hL.le, (div_le_one hL).2 (by linarith [hz.2])⟩, ?_⟩
  rw [Partition.piece]
  field_simp
  ring

/-- An interval `[x, y]` inside the `i`-th piece, pulled back along its parametrisation. -/
theorem Partition.unpiece (P : Partition) (i : Fin P.n) {x y : ℝ} (hx : P.p i.castSucc ≤ x)
    (hxy : x < y) (hy : y ≤ P.p i.succ) :
    0 ≤ (x - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc) ∧
      (x - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc) <
        (y - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc) ∧
      (y - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc) ≤ 1 ∧
      ∀ w, P.piece i ((x - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc) +
        ((y - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc) -
          (x - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc)) * w) = x + (y - x) * w := by
  obtain ⟨-, hlt, -⟩ := P.bounds i
  have hL : 0 < P.p i.succ - P.p i.castSucc := sub_pos.2 hlt
  refine ⟨div_nonneg (by linarith) hL.le, div_lt_div_of_pos_right (by linarith) hL,
    (div_le_one hL).2 (by linarith), fun w => ?_⟩
  rw [Partition.piece]
  field_simp
  ring

theorem Partition.piece_mem (P : Partition) (i : Fin P.n) {u : ℝ} (hu : u ∈ I) :
    P.piece i u ∈ Icc (P.p i.castSucc) (P.p i.succ) := by
  obtain ⟨-, hlt, -⟩ := P.bounds i
  simp only [Partition.piece]
  exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

/-- A monoid of continuous unilateral endomaps of `I` closed under rescaled restriction: the
hypotheses under which the partitions of `I` form a Grothendieck topology on it. By Turcio's
Proposition 2.3 the unilateral maps are those for which partitions are stable. -/
structure IntervalMonoid where
  /-- The maps, as functions `ℝ → ℝ` whose values on `I` matter. -/
  carrier : Set (ℝ → ℝ)
  id_mem : id ∈ carrier
  comp_mem : ∀ f ∈ carrier, ∀ g ∈ carrier, g ∘ f ∈ carrier
  subset_uni : carrier ⊆ Uni
  restrictionClosed : RestrictionClosed carrier

namespace IntervalMonoid

variable (M : IntervalMonoid)

/-- The maps `I ⟶ I` that are restrictions of maps of `M`. -/
abbrev Map : Type := {g : I → I // ∃ m ∈ M.carrier, ∀ x : I, (g x : ℝ) = m x}

/-- The one object of the site of `M`, the interval. -/
structure Site (M : IntervalMonoid) : Type where
  star ::

/-- The one-object category of `M`, composing as functions: `f ≫ g` is `g ∘ f`. -/
instance : SmallCategory M.Site where
  Hom _ _ := M.Map
  id _ := ⟨id, id, M.id_mem, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, by
    obtain ⟨m, hm, hfm⟩ := f.2
    obtain ⟨n, hn, hgn⟩ := g.2
    exact ⟨n ∘ m, M.comp_mem m hm n hn, fun x => by
      simp only [Function.comp]; rw [hgn, hfm]⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {M}

theorem hom_ext {X Y : M.Site} {f g : X ⟶ Y}
    (h : ∀ x : I, ((f : M.Map).1 x : ℝ) = (g : M.Map).1 x) :
    f = g :=
  Subtype.ext (funext fun x => Subtype.ext (h x))

@[simp] theorem comp_apply {X Y Z : M.Site} (f : X ⟶ Y) (g : Y ⟶ Z) (x : I) :
    ((f ≫ g : M.Map).1 x : ℝ) = (g : M.Map).1 ((f : M.Map).1 x) := rfl

/-- A map of `M` as a morphism of the site. -/
def ofMem {X Y : M.Site} {m : ℝ → ℝ} (hm : m ∈ M.carrier) : X ⟶ Y :=
  (⟨fun x => ⟨m x, (M.subset_uni hm).1.2 x.2⟩, m, hm, fun _ => rfl⟩ : M.Map)

@[simp] theorem ofMem_apply {X Y : M.Site} {m : ℝ → ℝ} (hm : m ∈ M.carrier) (x : I) :
    ((ofMem (X := X) (Y := Y) hm : M.Map).1 x : ℝ) = m x := rfl

theorem aff_mem {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (fun u => (id (x + (y - x) * u) - 0) / (1 - 0)) ∈ M.carrier :=
  M.restrictionClosed id M.id_mem x y 0 1 hx hxy hy le_rfl one_pos le_rfl
    fun _ hz => ⟨hx.trans hz.1, hz.2.trans hy⟩

/-- The affine map `u ↦ x + (y - x) u`, a map of `M` by closure under restriction. -/
noncomputable def affHom {X Y : M.Site} {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : X ⟶ Y :=
  ofMem (aff_mem hx hxy hy)

@[simp] theorem affHom_apply {X Y : M.Site} {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (u : I) : ((affHom (X := X) (Y := Y) hx hxy hy : M.Map).1 u : ℝ) = x + (y - x) * u := by
  simp [affHom]

/-- The inclusion of the `i`-th piece of a partition. -/
noncomputable def pieceHom {X Y : M.Site} (P : Partition) (i : Fin P.n) : X ⟶ Y :=
  affHom (P.bounds i).1 (P.bounds i).2.1 (P.bounds i).2.2

@[simp] theorem pieceHom_apply {X Y : M.Site} (P : Partition) (i : Fin P.n) (u : I) :
    ((pieceHom (X := X) (Y := Y) P i : M.Map).1 u : ℝ) = P.piece i u := by
  simp [pieceHom, Partition.piece]

/-- A sieve covers when it contains the pieces of some partition: Turcio's covers (p. 1089). -/
def Covers {X : M.Site} (S : Sieve X) : Prop :=
  ∃ P : Partition, ∀ i, S.arrows (pieceHom (X := X) P i)

theorem covers_pullback {X Y : M.Site} {S : Sieve X} (hS : Covers S) (f : Y ⟶ X) :
    Covers (S.pullback f) := by
  obtain ⟨Q, hQ⟩ := hS
  obtain ⟨m, hm, hfm⟩ := (f : M.Map).2
  obtain ⟨P, hP⟩ := partition_stable M.restrictionClosed M.subset_uni hm Q
  refine ⟨P, fun i => ?_⟩
  obtain ⟨j, k, hk, hkq⟩ := hP i
  have : pieceHom (X := Y) P i ≫ f = ofMem (X := Y) (Y := X) hk ≫ pieceHom Q j :=
    hom_ext fun u => by simp [hfm, hkq u u.2]
  show S.arrows (pieceHom P i ≫ f)
  rw [this]
  exact S.downward_closed (hQ j) _

theorem covers_transitive {X : M.Site} {S : Sieve X} (hS : Covers S) (R : Sieve X)
    (hR : ∀ ⦃Y⦄ ⦃f : Y ⟶ X⦄, S.arrows f → Covers (R.pullback f)) : Covers R := by
  classical
  obtain ⟨P, hP⟩ := hS
  choose Q hQ using fun i => hR (hP i)
  set r : Finset ℝ := Finset.univ.image P.p ∪
    Finset.univ.biUnion fun i => Finset.univ.image fun k => P.piece i ((Q i).p k) with hr
  obtain ⟨P', hP'⟩ := Partition.ofFinset r
  refine ⟨P', fun j => ?_⟩
  obtain ⟨-, hxy, -⟩ := P'.bounds j
  obtain ⟨i, hxi, hyi⟩ := Piece.subset_maximal P
    (fun l => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))) (hP' j)
  obtain ⟨h0', hlt', h1', hpi⟩ := P.unpiece i hxi hxy hyi
  obtain ⟨-, hlt, -⟩ := P.bounds i
  have hL : 0 < P.p i.succ - P.p i.castSucc := sub_pos.2 hlt
  have piece' : Piece (Finset.univ.image (Q i).p)
      ((P'.p j.castSucc - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc))
      ((P'.p j.succ - P.p i.castSucc) / (P.p i.succ - P.p i.castSucc)) := by
    refine ⟨h0', hlt'.le, h1', fun c hc hin => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hc
    refine (hP' j).2.2.2 (P.piece i ((Q i).p l)) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _
        (Finset.mem_univ l)⟩)) ?_
    have h1 := (div_lt_iff₀ hL).1 hin.1
    have h2 := (lt_div_iff₀ hL).1 hin.2
    simp only [Partition.piece]
    constructor <;> nlinarith
  obtain ⟨k, hxk, hyk⟩ := Piece.subset_maximal (Q i)
    (fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)) piece'
  obtain ⟨h0'', hlt'', h1'', hqk⟩ := (Q i).unpiece k hxk hlt' hyk
  have : (pieceHom P' j : X ⟶ X) = (affHom h0'' hlt'' h1'' : X ⟶ X) ≫
      (pieceHom (Q i) k : X ⟶ X) ≫ (pieceHom P i : X ⟶ X) := hom_ext fun u => by
    simp only [comp_apply, affHom_apply, pieceHom_apply]
    rw [hqk, hpi]
    rfl
  rw [this]
  exact R.downward_closed (hQ i k) _

variable (M)

/-- The partition topology on the site of `M`: a sieve covers when it contains the pieces of a
partition. Turcio's covers (p. 1089), made a Grothendieck topology by closure under rescaled
restriction (pullback refinement, `partition_stable`) and refinement of partitions
(transitivity). -/
def topology : GrothendieckTopology M.Site where
  sieves _ := {S | Covers S}
  top_mem' _ := ⟨(Partition.ofFinset ∅).choose, fun _ => trivial⟩
  pullback_stable' _ _ _ f hS := covers_pullback hS f
  transitive' _ _ hS R hR := covers_transitive hS R hR

/-- The interval, the representable presheaf of `M`. -/
abbrev interval : M.Siteᵒᵖ ⥤ Type := yoneda.obj Site.star

/-- The presheaf `I × I`. -/
abbrev square : M.Siteᵒᵖ ⥤ Type := FunctorToTypes.prod M.interval M.interval

/-- Menni's `P ⊆ I × I`: the pairs `(α, β)` with `α x ≤ β x` for every `x`. -/
def le : Subfunctor M.square where
  obj _ := {p | ∀ x : I, ((p.1 : M.Map).1 x : ℝ) ≤ (p.2 : M.Map).1 x}
  map _ _ hp := fun _ => hp _

/-- `Pᵒᵖ`: the pairs `(α, β)` with `β x ≤ α x` for every `x`. -/
def ge : Subfunctor M.square where
  obj _ := {p | ∀ x : I, ((p.2 : M.Map).1 x : ℝ) ≤ (p.1 : M.Map).1 x}
  map _ _ hp := fun _ => hp _

/-- Sheafification, `a`. -/
noncomputable abbrev sheafify : (M.Siteᵒᵖ ⥤ Type) ⥤ Sheaf M.topology Type :=
  presheafToSheaf M.topology Type

/-- The sheafification of `I × I` is the square of the sheaf `a(I)`: sheafification preserves
finite limits. -/
noncomputable def sheafSquareIso :
    M.sheafify.obj M.square ≅ M.sheafify.obj M.interval ⨯ M.sheafify.obj M.interval :=
  M.sheafify.mapIso (FunctorToTypes.binaryProductIso M.interval M.interval).symm ≪≫
    PreservesLimitPair.iso M.sheafify M.interval M.interval

/-- The usual order of `I` is total in the topos of sheaves on `M` for the partition topology:
`a(P ⊔ Pᵒᵖ) ⟶ a(I) × a(I)`, the sheafified inclusion followed by `sheafSquareIso`, is an
epimorphism. Sheafification preserves monomorphisms and images, so `a(P ⊔ Pᵒᵖ)` is the union of the
order `a(P) ↪ a(I) × a(I)` and its transpose, and the condition says that `x ≤ y ∨ y ≤ x` holds in
the internal logic for that order. This is the notion of Menni's proof of Proposition 10.6
(p. 565). -/
def ToposTotallyOrdered : Prop :=
  Epi (M.sheafify.map (M.le ⊔ M.ge).ι ≫ M.sheafSquareIso.hom)

variable {M}

/-- Menni's reduction, for this site: `P ⊔ Pᵒᵖ ↪ I × I` is locally surjective exactly when the
partition predicate holds. -/
theorem isLocallySurjective_iff :
    Presheaf.IsLocallySurjective M.topology (M.le ⊔ M.ge).ι ↔ TotallyOrdered M.carrier := by
  constructor
  · intro h α hα β hβ
    obtain ⟨P, hP⟩ := h.imageSieve_mem (U := Site.star)
      ((ofMem hα, ofMem hβ) : M.square.obj (Opposite.op Site.star))
    refine ⟨Finset.univ.image P.p, fun x y hxy => ?_⟩
    obtain ⟨i, hxi, hyi⟩ := Piece.subset_maximal P
      (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) hxy
    obtain ⟨t, ht⟩ := hP i
    have hmem : M.square.map (pieceHom (X := Site.star) P i).op
        ((ofMem hα, ofMem hβ) : M.square.obj (Opposite.op Site.star)) ∈
          (M.le ⊔ M.ge).obj _ := by
      rw [← ht]; exact t.2
    rcases hmem with h | h
    · refine Or.inl fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := P.piece_surj i ⟨hxi.trans hz.1, hz.2.trans hyi⟩
      have := h ⟨u, hu⟩
      change (((pieceHom (Y := Site.star) P i ≫ ofMem hα :
          Site.star ⟶ Site.star) : M.Map).1 ⟨u, hu⟩ : ℝ) ≤
        ((pieceHom (Y := Site.star) P i ≫ ofMem hβ :
          Site.star ⟶ Site.star) : M.Map).1 ⟨u, hu⟩ at this
      simpa using this
    · refine Or.inr fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := P.piece_surj i ⟨hxi.trans hz.1, hz.2.trans hyi⟩
      have := h ⟨u, hu⟩
      change (((pieceHom (Y := Site.star) P i ≫ ofMem hβ :
          Site.star ⟶ Site.star) : M.Map).1 ⟨u, hu⟩ : ℝ) ≤
        ((pieceHom (Y := Site.star) P i ≫ ofMem hα :
          Site.star ⟶ Site.star) : M.Map).1 ⟨u, hu⟩ at this
      simpa using this
  · intro h
    refine ⟨fun {U} s => ?_⟩
    obtain ⟨m, hm, hsm⟩ := (s.1 : M.Map).2
    obtain ⟨n, hn, hsn⟩ := (s.2 : M.Map).2
    obtain ⟨r, hr⟩ := h m hm n hn
    obtain ⟨P, hP⟩ := Partition.ofFinset r
    refine ⟨P, fun i => ⟨⟨_, ?_⟩, rfl⟩⟩
    rcases hr _ _ (hP i) with hle | hle
    · refine Or.inl fun u => ?_
      simpa [hsm, hsn] using hle _ (P.piece_mem i u.2)
    · refine Or.inr fun u => ?_
      simpa [hsm, hsn] using hle _ (P.piece_mem i u.2)

/-- The bridge: the interval is totally ordered in the topos of `M` exactly when the partition
predicate `TotallyOrdered` holds. -/
theorem toposTotallyOrdered_iff : M.ToposTotallyOrdered ↔ TotallyOrdered M.carrier := by
  rw [ToposTotallyOrdered, epi_comp_iff_of_isIso, ← Sheaf.isLocallySurjective_iff_epi,
    Presheaf.isLocallySurjective_presheafToSheaf_map_iff, isLocallySurjective_iff]

end IntervalMonoid

/-! ## Finitely many intervals of comparison -/

/-- An interval, or a point, with neither end inside `(x, y)` either misses `(x, y)` or contains
it. -/
theorem OrdConnected.mem_of_ends {J : Set ℝ} (hJ : J.OrdConnected) (ha : BddAbove J)
    (hb : BddBelow J) {x y : ℝ} (hinf : sInf J ∉ Ioo x y) (hsup : sSup J ∉ Ioo x y) {z w : ℝ}
    (hz : z ∈ J) (hzI : z ∈ Ioo x y) (hw : w ∈ Ioo x y) : w ∈ J := by
  by_contra hwJ
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hz hwJ) with hzw | hwz
  · have hall : ∀ j ∈ J, j ≤ w := fun j hj => by
      by_contra hle
      exact hwJ (hJ.out hz hj ⟨hzw.le, (not_le.1 hle).le⟩)
    exact hsup ⟨hzI.1.trans_le (le_csSup ha hz), (csSup_le ⟨z, hz⟩ hall).trans_lt hw.2⟩
  · have hall : ∀ j ∈ J, w ≤ j := fun j hj => by
      by_contra hle
      exact hwJ (hJ.out hj hz ⟨(not_le.1 hle).le, hwz.le⟩)
    exact hinf ⟨hw.1.trans_le (le_csInf ⟨z, hz⟩ hall), (csInf_le hb hz).trans_lt hzI.2⟩

/-- An inequality on `(x, y)` between maps continuous on `I` holds on `[x, y]`. -/
theorem le_on_Icc {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) (h : ∀ w ∈ Ioo x y, f w ≤ g w) :
    ∀ z ∈ Icc x y, f z ≤ g z := fun z hz => by
  have hcl : z ∈ closure (Ioo x y) := by rw [closure_Ioo hxy.ne]; exact hz
  have hsub : Ioo x y ⊆ I := fun w hw => ⟨hx.trans hw.1.le, hw.2.le.trans hy⟩
  have hzI : z ∈ I := ⟨hx.trans hz.1, hz.2.trans hy⟩
  exact ContinuousWithinAt.closure_le hcl ((hf z hzI).mono hsub) ((hg z hzI).mono hsub) h

/-- If, for any two maps of `M`, the set of points of `I` where `α ≤ β` is a finite union of
points and intervals, then `M` is totally ordered. The continuous definable endomaps of `I` for an
o-minimal expansion of the real ordered field, with parameters (so that every real affine
rescaling is definable), have this property, by o-minimality of the set where `α ≤ β`;
o-minimality is not in Mathlib and is not stated here. With `toposTotallyOrdered_of_ordConnected`
this gives the usual order of `I` total in the topos of every monoid of such maps that is closed
under rescaled restriction and lies in `Uni`. -/
theorem totallyOrdered_of_ordConnected {M : Set (ℝ → ℝ)} (hM : ∀ f ∈ M, ContinuousOn f I)
    (h : ∀ α ∈ M, ∀ β ∈ M, ∃ s : Finset (Set ℝ), (∀ J ∈ s, J.OrdConnected) ∧
      {z | z ∈ I ∧ α z ≤ β z} = ⋃ J ∈ s, J) : TotallyOrdered M := by
  classical
  intro α hα β hβ
  obtain ⟨s, hs, hA⟩ := h α hα β hβ
  have hsub : ∀ J ∈ s, J ⊆ I := fun J hJ z hz => by
    have : z ∈ ⋃ J ∈ s, J := Set.mem_biUnion hJ hz
    rw [← hA] at this
    exact this.1
  refine ⟨s.image sInf ∪ s.image sSup, fun x y hxy => ?_⟩
  obtain ⟨hx0, hxy', hy1, hno⟩ := hxy
  rcases hxy'.eq_or_lt with rfl | hlt
  · rcases le_total (α x) (β x) with hle | hle
    · exact Or.inl fun z hz => by rw [show z = x from le_antisymm hz.2 hz.1]; exact hle
    · exact Or.inr fun z hz => by rw [show z = x from le_antisymm hz.2 hz.1]; exact hle
  by_cases hmeet : ∃ J ∈ s, ∃ z ∈ J, z ∈ Ioo x y
  · obtain ⟨J, hJs, z, hzJ, hz⟩ := hmeet
    refine Or.inl (le_on_Icc (hM α hα) (hM β hβ) hx0 hlt hy1 fun w hw => ?_)
    have hwJ := OrdConnected.mem_of_ends (hs J hJs) ⟨1, fun _ hj => (hsub J hJs hj).2⟩
      ⟨0, fun _ hj => (hsub J hJs hj).1⟩
      (hno _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hJs)))
      (hno _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJs))) hzJ hz hw
    have : w ∈ ⋃ J ∈ s, J := Set.mem_biUnion hJs hwJ
    rw [← hA] at this
    exact this.2
  · refine Or.inr (le_on_Icc (hM β hβ) (hM α hα) hx0 hlt hy1 fun w hw => ?_)
    by_contra hlt'
    have : w ∈ {z | z ∈ I ∧ α z ≤ β z} :=
      ⟨⟨hx0.trans hw.1.le, hw.2.le.trans hy1⟩, (not_le.1 hlt').le⟩
    rw [hA, Set.mem_iUnion₂] at this
    obtain ⟨J, hJs, hwJ⟩ := this
    exact hmeet ⟨J, hJs, w, hwJ, hw⟩

/-- The bridge for such monoids: the usual order of `I` is total in their topos. -/
theorem IntervalMonoid.toposTotallyOrdered_of_ordConnected (M : IntervalMonoid)
    (h : ∀ α ∈ M.carrier, ∀ β ∈ M.carrier, ∃ s : Finset (Set ℝ), (∀ J ∈ s, J.OrdConnected) ∧
      {z | z ∈ I ∧ α z ≤ β z} = ⋃ J ∈ s, J) : M.ToposTotallyOrdered :=
  IntervalMonoid.toposTotallyOrdered_iff.2
    (totallyOrdered_of_ordConnected (fun _ hf => (M.subset_uni hf).1.1) h)

/-! ## Applications: Menni's question on page 566 -/

theorem TotallyOrdered.mono {M N : Set (ℝ → ℝ)} (hN : TotallyOrdered N) (h : M ⊆ N) :
    TotallyOrdered M := fun α hα β hβ => hN α (h hα) β (h hβ)

theorem Polynomial.id_mem : id ∈ Polynomial := ⟨fun _ hx => hx, X, fun x => by simp⟩

theorem Polynomial.comp {f g : ℝ → ℝ} (hf : f ∈ Polynomial) (hg : g ∈ Polynomial) :
    g ∘ f ∈ Polynomial := by
  obtain ⟨hmf, p, hp⟩ := hf
  obtain ⟨hmg, q, hq⟩ := hg
  exact ⟨hmg.comp hmf, q.comp p, fun x => by simp [hp, hq]⟩

theorem Polynomial.subset_uni : Polynomial ⊆ Uni := fun f hf => by
  obtain ⟨hm, p, hp⟩ := hf
  have he : Endo f := ⟨((funext hp).symm ▸ p.continuous : Continuous f).continuousOn, hm⟩
  exact ⟨he, (stable_iff_unilateral he).1 (Polynomial.stable ⟨hm, p, hp⟩)⟩

theorem Linear.subset_polynomial : Linear ⊆ Polynomial := fun f ⟨hm, u, v, huv⟩ =>
  ⟨hm, C u * X + C v, fun x => by simp [huv]⟩

theorem PP.subset_uni : PP ⊆ Uni := fun _ hf =>
  ⟨hf.1, (stable_iff_unilateral hf.1).1 (PP.stable hf)⟩

/-- Menni's `L`: the affine endomaps of `I`. -/
noncomputable def IntervalMonoid.linear : IntervalMonoid :=
  ⟨Linear, ⟨fun _ hx => hx, 1, 0, fun x => by simp⟩, fun _ hf _ hg => Linear.comp hf hg,
    fun _ hf => Polynomial.subset_uni (Linear.subset_polynomial hf), Linear.restrictionClosed⟩

/-- Menni's `A`: the polynomial endomaps of `I`. -/
noncomputable def IntervalMonoid.polynomial : IntervalMonoid :=
  ⟨Polynomial, Polynomial.id_mem, fun _ hf _ hg => Polynomial.comp hf hg, Polynomial.subset_uni,
    Polynomial.restrictionClosed⟩

/-- The piecewise-polynomial endomaps of `I`. -/
noncomputable def IntervalMonoid.piecewisePolynomial : IntervalMonoid :=
  ⟨PP, polynomial_subset_PP Polynomial.id_mem, fun _ hf _ hg => PP.comp hf hg, PP.subset_uni,
    PP.restrictionClosed⟩

/-- Menni's `C`: the continuous endomaps of `I` for which partitions are stable, which are the
unilateral ones by Turcio's Proposition 2.3 (`stable_iff_unilateral`). -/
noncomputable def IntervalMonoid.uni : IntervalMonoid :=
  ⟨Uni, Polynomial.subset_uni Polynomial.id_mem, fun _ hf _ hg => Uni.comp hf hg, subset_rfl,
    Uni.restrictionClosed⟩

/-- Menni's Proposition 10.6 for `Shv(L, K)`, the total order of the interval. -/
theorem linear_toposTotallyOrdered : IntervalMonoid.linear.ToposTotallyOrdered :=
  IntervalMonoid.toposTotallyOrdered_iff.2 Linear.totallyOrdered

/-- Yes to Menni's question on page 566 for `Shv(A, K)`, his polynomial site: the usual order of
the interval is total in the topos. -/
theorem polynomial_toposTotallyOrdered : IntervalMonoid.polynomial.ToposTotallyOrdered :=
  IntervalMonoid.toposTotallyOrdered_iff.2 (PP.totallyOrdered.mono polynomial_subset_PP)

/-- The same for the piecewise-polynomial maps. -/
theorem piecewisePolynomial_toposTotallyOrdered :
    IntervalMonoid.piecewisePolynomial.ToposTotallyOrdered :=
  IntervalMonoid.toposTotallyOrdered_iff.2 PP.totallyOrdered

/-- No to Menni's question on page 566 for `Shv(C, K)`, with `C` the unilateral maps: the usual
order of the interval is not total in the topos, refuted by `x ↦ x |sin (1/x)|` against
`x ↦ x / 2`, ordered on no piece `[0, y]`. Another order on the interval of this topos is not
excluded. -/
theorem uni_not_toposTotallyOrdered : ¬IntervalMonoid.uni.ToposTotallyOrdered :=
  fun h => Uni.not_totallyOrdered (IntervalMonoid.toposTotallyOrdered_iff.1 h)

end DisCoLean.TameInterval
