import DisCoLean.TameInterval

/-! # The piecewise-polynomial maps are a tame interval

At site level, in the sense of `IsTameInterval`, the continuous endomaps of `I` that are polynomial
on the pieces of a partition are a tame interval: the analogue, for Menni's polynomial site, of the
local-order step in his Proposition 10.6 (pages 565 to 566), which he invites the reader to check
(page 566). The full proposition also constructs a geometric morphism preserving pieces, which is
not stated. Two such maps differ by a polynomial on each piece, with finitely many roots, so
refining the partition by those roots orders them, and the same refinement handles composition,
`max`, `min` and stability. `DisCoLean.TameTopos` carries the order to the topos.

The total order of the interval in a tame topos is not new: Barton and Commelin, *Model categories
for o-minimal geometry* (2021, [arXiv:2108.11952](https://arxiv.org/abs/2108.11952)),
Proposition 11.5, prove it for sheaves on all closed and bounded definable sets of any o-minimal
structure, for finite jointly surjective families, by the same covering of the square by two
triangles. Their site has definable sets of every dimension; this one is a monoid of maps of the
interval covered by partitions, as in Lawvere's problem and Menni's page 566. -/

open Set _root_.Polynomial

namespace DisCoLean.TameInterval

/-- `f` agrees with a polynomial on `[x, y]`. -/
def PolyOn (f : ℝ → ℝ) (x y : ℝ) : Prop := ∃ p : _root_.Polynomial ℝ, ∀ z ∈ Icc x y, f z = p.eval z

/-- Piecewise-polynomial maps, by a finite set of breakpoints. -/
def PP : Set (ℝ → ℝ) := {f | Endo f ∧ ∃ r : Finset ℝ, ∀ x y, Piece r x y → PolyOn f x y}

theorem Piece.mono {r s : Finset ℝ} (hrs : r ⊆ s) {x y : ℝ} (h : Piece s x y) : Piece r x y :=
  ⟨h.1, h.2.1, h.2.2.1, fun c hc => h.2.2.2 c (hrs hc)⟩

/-- A piece of a finer set lies in a maximal piece of a partition whose points it contains. -/
theorem Piece.subset_maximal (P : Partition) {r : Finset ℝ} (hP : ∀ j, P.p j ∈ r) {x y : ℝ}
    (h : Piece r x y) : ∃ i : Fin P.n, P.p i.castSucc ≤ x ∧ y ≤ P.p i.succ :=
  P.exists_piece h.1 h.2.2.1 fun j => by
    by_contra hc
    push Not at hc
    exact h.2.2.2 _ (hP j) ⟨hc.2, hc.1⟩

/-- A polynomial with no root of `p - c` inside `[x, y]` stays on one side of `c` there. -/
theorem oneSide_of_roots {p : _root_.Polynomial ℝ} {c x y : ℝ}
    (h : ∀ z ∈ Ioo x y, z ∉ (p - C c).roots.toFinset) :
    (∀ z ∈ Icc x y, c ≤ p.eval z) ∨ (∀ z ∈ Icc x y, p.eval z ≤ c) := by
  by_cases h0 : p - C c = 0
  · have : ∀ z, p.eval z = c := fun z => by
      have := congrArg (eval z) h0; simp at this; linarith
    exact Or.inl fun z _ => (this z).ge
  · refine oneSide_of_ne p.continuous.continuousOn fun z hz he => h z hz ?_
    rw [Multiset.mem_toFinset, mem_roots h0]
    simp [IsRoot, he]

/-- The breakpoints of `f ∈ PP` as a partition, with a polynomial on each maximal piece. -/
theorem PP.maximal {f : ℝ → ℝ} {r : Finset ℝ} (hr : ∀ x y, Piece r x y → PolyOn f x y) :
    ∃ (P : Partition) (q : Fin P.n → _root_.Polynomial ℝ),
      (∀ x y, Piece (Finset.univ.image P.p) x y → ∃ i : Fin P.n, P.p i.castSucc ≤ x ∧ y ≤ P.p i.succ) ∧
      ∀ i, ∀ z ∈ Icc (P.p i.castSucc) (P.p i.succ), f z = (q i).eval z := by
  classical
  obtain ⟨P, hP⟩ := Partition.ofFinset r
  choose q hq using fun i => hr _ _ (hP i)
  exact ⟨P, q, fun x y h => Piece.subset_maximal P (fun j => Finset.mem_image_of_mem _
    (Finset.mem_univ j)) h, hq⟩

theorem Endo.image {f : ℝ → ℝ} (hf : Endo f) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∃ a ∈ Icc x y, ∃ b ∈ Icc x y, ∀ z ∈ Icc x y, f a ≤ f z ∧ f z ≤ f b := by
  have cont : ContinuousOn f (Icc x y) := hf.1.mono (Icc_subset_Icc hx hy)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy) cont
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxy) cont
  exact ⟨a, ha, b, hb, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- The refinement: breakpoints of `f`, and the roots of `q i - c` for each maximal piece `i` and
`c ∈ s`, keep `f` on one side of each `c ∈ s` on every piece. -/
theorem PP.refine {f : ℝ → ℝ} {r : Finset ℝ} (hr : ∀ x y, Piece r x y → PolyOn f x y)
    (s : Finset ℝ) : ∃ t : Finset ℝ, r ⊆ t ∧ ∀ x y, Piece t x y → ∃ p : _root_.Polynomial ℝ,
      (∀ z ∈ Icc x y, f z = p.eval z) ∧
      ∀ c ∈ s, (∀ z ∈ Icc x y, c ≤ f z) ∨ (∀ z ∈ Icc x y, f z ≤ c) := by
  classical
  obtain ⟨P, q, hmax, hq⟩ := PP.maximal hr
  refine ⟨r ∪ Finset.univ.image P.p ∪ Finset.univ.biUnion fun i =>
    s.biUnion fun c => (q i - C c).roots.toFinset, fun z hz => by simp [hz], fun x y h => ?_⟩
  obtain ⟨i, hxi, hyi⟩ := hmax x y (h.mono fun z hz => by simp [hz])
  have sub : Icc x y ⊆ Icc (P.p i.castSucc) (P.p i.succ) := Icc_subset_Icc hxi hyi
  refine ⟨q i, fun z hz => hq i z (sub hz), fun c hc => ?_⟩
  have := oneSide_of_roots (p := q i) (c := c) (x := x) (y := y) fun z hz hroot =>
    h.2.2.2 z (by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact Or.inr ⟨i, c, hc, hroot⟩) hz
  exact this.imp (fun h z hz => by rw [hq i z (sub hz)]; exact h z hz)
    (fun h z hz => by rw [hq i z (sub hz)]; exact h z hz)

theorem PP.stable {f : ℝ → ℝ} (hf : f ∈ PP) : Stable f := by
  obtain ⟨-, r, hr⟩ := hf
  intro s
  obtain ⟨t, -, ht⟩ := PP.refine hr s
  exact ⟨t, fun x y h c hc => (ht x y h).choose_spec.2 c hc |>.symm⟩

/-- Two maps of `PP` are ordered on the pieces of a common refinement by the roots of their
difference. -/
theorem PP.compare {f g : ℝ → ℝ} (hf : f ∈ PP) (hg : g ∈ PP) : ∃ t : Finset ℝ, ∀ x y,
    Piece t x y → ∃ p q : _root_.Polynomial ℝ, (∀ z ∈ Icc x y, f z = p.eval z) ∧
      (∀ z ∈ Icc x y, g z = q.eval z) ∧
      ((∀ z ∈ Icc x y, f z ≤ g z) ∨ (∀ z ∈ Icc x y, g z ≤ f z)) := by
  classical
  obtain ⟨-, rf, hrf⟩ := hf
  obtain ⟨-, rg, hrg⟩ := hg
  have hr : ∀ x y, Piece (rf ∪ rg) x y → PolyOn (fun z => f z - g z) x y := fun x y h => by
    obtain ⟨p, hp⟩ := hrf x y (h.mono Finset.subset_union_left)
    obtain ⟨q, hq⟩ := hrg x y (h.mono Finset.subset_union_right)
    exact ⟨p - q, fun z hz => by simp [hp z hz, hq z hz]⟩
  obtain ⟨t, ht, hside⟩ := PP.refine hr {0}
  refine ⟨t, fun x y h => ?_⟩
  obtain ⟨p, hp⟩ := hrf x y ((h.mono ht).mono Finset.subset_union_left)
  obtain ⟨q, hq⟩ := hrg x y ((h.mono ht).mono Finset.subset_union_right)
  obtain ⟨-, -, hd⟩ := hside x y h
  refine ⟨p, q, hp, hq, ?_⟩
  rcases hd 0 (Finset.mem_singleton_self 0) with h0 | h0
  · exact Or.inr fun z hz => by linarith [h0 z hz]
  · exact Or.inl fun z hz => by linarith [h0 z hz]

theorem PP.comp {f g : ℝ → ℝ} (hf : f ∈ PP) (hg : g ∈ PP) : g ∘ f ∈ PP := by
  classical
  obtain ⟨ef, rf, hrf⟩ := id hf
  obtain ⟨eg, rg, hrg⟩ := id hg
  obtain ⟨t, -, ht⟩ := PP.refine hrf rg
  refine ⟨⟨eg.1.comp ef.1 ef.2, eg.2.comp ef.2⟩, t, fun x y h => ?_⟩
  obtain ⟨p, hp, hside⟩ := ht x y h
  obtain ⟨a, ha, b, hb, hab⟩ := ef.image h.1 h.2.1 h.2.2.1
  have hsub : Icc x y ⊆ I := Icc_subset_Icc h.1 h.2.2.1
  have piece : Piece rg (f a) (f b) := ⟨(ef.2 (hsub ha)).1, (hab a ha).2, (ef.2 (hsub hb)).2,
    fun c hc hc' => by
      rcases hside c hc with h' | h'
      · exact absurd (h' a ha) (not_le.2 hc'.1)
      · exact absurd (h' b hb) (not_le.2 hc'.2)⟩
  obtain ⟨q, hq⟩ := hrg _ _ piece
  exact ⟨q.comp p, fun z hz => by
    simp only [Function.comp, eval_comp, ← hp z hz]
    exact hq _ ⟨(hab z hz).1, (hab z hz).2⟩⟩

theorem PP.max {f g : ℝ → ℝ} (hf : f ∈ PP) (hg : g ∈ PP) :
    (fun x => max (f x) (g x)) ∈ PP ∧ (fun x => min (f x) (g x)) ∈ PP := by
  obtain ⟨t, ht⟩ := PP.compare hf hg
  have endo : ∀ (op : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => op p.1 p.2) →
      (∀ a b, a ∈ I → b ∈ I → op a b ∈ I) → Endo fun x => op (f x) (g x) := fun op hop hI =>
    ⟨hop.comp_continuousOn (hf.1.1.prodMk hg.1.1), fun x hx => hI _ _ (hf.1.2 hx) (hg.1.2 hx)⟩
  refine ⟨⟨endo _ (by fun_prop) fun a b ha hb => ⟨le_max_of_le_left ha.1, max_le ha.2 hb.2⟩,
    t, fun x y h => ?_⟩, ⟨endo _ (by fun_prop) fun a b ha hb => ⟨le_min ha.1 hb.1,
    min_le_of_left_le ha.2⟩, t, fun x y h => ?_⟩⟩ <;>
  obtain ⟨p, q, hp, hq, hle | hle⟩ := ht x y h
  · exact ⟨q, fun z hz => by dsimp only; rw [max_eq_right (hle z hz), hq z hz]⟩
  · exact ⟨p, fun z hz => by dsimp only; rw [max_eq_left (hle z hz), hp z hz]⟩
  · exact ⟨p, fun z hz => by dsimp only; rw [min_eq_left (hle z hz), hp z hz]⟩
  · exact ⟨q, fun z hz => by dsimp only; rw [min_eq_right (hle z hz), hq z hz]⟩

theorem PP.totallyOrdered : TotallyOrdered PP := fun f hf g hg => by
  obtain ⟨t, ht⟩ := PP.compare hf hg
  exact ⟨t, fun x y h => by
    obtain ⟨-, -, -, -, h⟩ := ht x y h
    exact h⟩

theorem polynomial_subset_PP : Polynomial ⊆ PP := fun f ⟨maps, p, hp⟩ =>
  ⟨⟨by rw [show f = fun x => p.eval x from funext hp]; exact p.continuous.continuousOn, maps⟩,
    ∅, fun _ _ _ => ⟨p, fun z _ => hp z⟩⟩

/-! ## `PP` is `Piecewise Polynomial` -/

theorem PP.piecewise {f : ℝ → ℝ} (hf : f ∈ PP) : f ∈ Piecewise Polynomial := by
  obtain ⟨endo, r, hr⟩ := hf
  obtain ⟨P, hP⟩ := Partition.ofFinset r
  refine ⟨endo, P, fun i => ?_⟩
  obtain ⟨p, hp⟩ := hr _ _ (hP i)
  have hab : P.p i.castSucc < P.p i.succ := P.mono (Fin.castSucc_lt_succ (i := i))
  have inPiece : ∀ u ∈ I, P.piece i u ∈ Icc (P.p i.castSucc) (P.p i.succ) := fun u hu =>
    ⟨by simp only [Partition.piece]; nlinarith [hu.1], by simp only [Partition.piece]; nlinarith [hu.2]⟩
  refine ⟨fun u => (p.comp (C (P.p i.succ - P.p i.castSucc) * X + C (P.p i.castSucc))).eval u,
    ⟨fun u hu => ?_, _, fun u => rfl⟩, fun u hu => ?_⟩
  · have := endo.2 (Icc_subset_Icc (hP i).1 (hP i).2.2.1 (inPiece u hu))
    rwa [hp _ (inPiece u hu), Partition.piece, show P.p i.castSucc + (P.p i.succ - P.p i.castSucc)
      * u = (C (P.p i.succ - P.p i.castSucc) * X + C (P.p i.castSucc)).eval u by simp; ring,
      ← eval_comp] at this
  · rw [hp _ (inPiece u hu)]
    simp only [eval_comp, Partition.piece]
    simp; ring_nf

theorem Piecewise.pp {f : ℝ → ℝ} (hf : f ∈ Piecewise Polynomial) : f ∈ PP := by
  classical
  obtain ⟨endo, P, hP⟩ := hf
  refine ⟨endo, Finset.univ.image P.p, fun x y h => ?_⟩
  obtain ⟨i, hxi, hyi⟩ := Piece.subset_maximal P (fun j => Finset.mem_image_of_mem _
    (Finset.mem_univ j)) h
  obtain ⟨g, ⟨-, q, hq⟩, hg⟩ := hP i
  set a := P.p i.castSucc
  set b := P.p i.succ
  have hab : a < b := P.mono (Fin.castSucc_lt_succ (i := i))
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  refine ⟨q.comp (C (1 / (b - a)) * X + C (-a / (b - a))), fun z hz => ?_⟩
  have hu : (z - a) / (b - a) ∈ I := ⟨div_nonneg (by linarith [hz.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hz.2])⟩
  have := hg _ hu
  rw [Partition.piece, show a + (b - a) * ((z - a) / (b - a)) = z by field_simp; ring] at this
  rw [this, hq, eval_comp]
  congr 1
  simp; field_simp; ring

theorem piecewise_eq_PP : Piecewise Polynomial = PP :=
  Set.ext fun _ => ⟨Piecewise.pp, PP.piecewise⟩

/-- The piecewise-polynomial maps, Menni's polynomial site made subcanonical (page 564), are a
tame interval at site level, since two of them differ by a piecewise-polynomial map with finitely
many sign changes. That is the analogue of the local-order step in Menni's Proposition 10.6
(pages 565 to 566) that he invites the reader to check (page 566). The order is carried to the
topos by `IntervalMonoid.toposTotallyOrdered_iff` in `DisCoLean.TameTopos`
(`piecewisePolynomial_toposTotallyOrdered`); Lawvere's further questions (a cartesian closed tame
category whose function spaces have finitely many pieces) are not stated. -/
theorem piecewisePolynomial_tame : IsTameInterval (Piecewise Polynomial) := by
  rw [piecewise_eq_PP]
  refine ⟨fun f hf => hf.1, polynomial_subset_PP ⟨fun x hx => hx, X, fun x => by simp⟩,
    fun f hf g hg => PP.comp hf hg, polynomial_subset_PP,
    fun f hf g hg => PP.max hf hg, fun f hf => PP.stable hf, PP.totallyOrdered⟩

end DisCoLean.TameInterval
