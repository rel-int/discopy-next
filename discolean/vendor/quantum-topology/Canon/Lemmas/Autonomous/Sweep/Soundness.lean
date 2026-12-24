/-
Soundness of the sweep of a diagram.
-/
import Canon.Lemmas.Autonomous.Sweep.Move
import Canon.Lemmas.Autonomous.Sweep.Rigid
import Canon.Lemmas.Autonomous.Sweep.SamePicture
import Canon.Lemmas.Autonomous.Sweep.Tensor
import Canon.Lemmas.Autonomous.Sweep.Unique

/-!
# Soundness of the sweep

The sweep of a diagram is a word of the word category of the signature.  This file collects
what the comparison of diagrams with the word category needs to know about it:

* a motion of diagrams keeps the class of the sweep (`Autonomous.Diagram.Moves.eqv_sweep`);
* planar isotopic diagrams have the same domain and codomain, and their sweeps have the same
  class (`Autonomous.Diagram.PlanarIsotopic.eqv_sweep`,
  `Autonomous.Diagram.PlanarIsotopic.homMk_sweep_eq`): a redrawing of the same picture has the
  same sweep, and a motion keeps the class of the sweep;
* the sweep of a diagram drawn above another one gives the tensor product of the two
  morphisms (`Autonomous.Diagram.IsTensor.homMk_sweep_eq`);
* the sweep of a diagram with at most one box or turning point
  (`Autonomous.Diagram.sweep_eq_nil_or_turn`, `Autonomous.Diagram.sweep_eq_box`).

## The sweep along a motion

Near a time `t₀` of a motion the diagram at time `t` has the shape of the diagram at time
`t₀` with its points moved by a map close to the identity (rigidity of a motion).  The points
are then moved one at a time: moving one point of a configuration that stays valid for all
tilts between `0` and a fixed generic tilt keeps the class of the sweep.  The winding numbers
of the moved configuration are those of the diagram at time `t`, because the winding numbers
of a valid configuration are determined by its shape.  So the class of the sweep is locally
constant in the time, hence the same at the two ends of the motion.
-/

namespace Autonomous

universe u

open WordCat Filter Topology CategoryTheory MonoidalCategory

variable {S : Signature.{u}}

namespace Diagram

/-- The labels of the inputs of the configuration of a diagram are those of the diagram. -/
theorem cfg_dom (D : Diagram S) : D.cfg.dom = D.dom := by
  simp [cfg, Cfg.dom, dom, List.map_map, Function.comp_def]

/-- The labels of the outputs of the configuration of a diagram are those of the diagram. -/
theorem cfg_cod (D : Diagram S) : D.cfg.cod = D.cod := by
  simp [cfg, Cfg.cod, cod, List.map_map, Function.comp_def]

/-- Along a motion the labels of the inputs do not change. -/
theorem IsMotion.dom_eq {γ : ℝ → Diagram S} (hγ : IsMotion γ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (γ t).dom = (γ 0).dom := by
  obtain ⟨n, x, b, -, h⟩ := hγ.2.2.2.2.2.2.1
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h t ht
  simp only at h0 h1
  simp [dom, h0, h1, List.map_ofFn, Function.comp_def]

/-- Along a motion the labels of the outputs do not change. -/
theorem IsMotion.cod_eq {γ : ℝ → Diagram S} (hγ : IsMotion γ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (γ t).cod = (γ 0).cod := by
  obtain ⟨n, x, b, -, h⟩ := hγ.2.2.2.2.2.2.2.1
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h t ht
  simp only at h0 h1
  simp [cod, h0, h1, List.map_ofFn, Function.comp_def]

end Diagram

/-- The points of a configuration: the end points of its edges, its boxes, its input and
output points. -/
def Cfg.points (C : Cfg S) : List (ℝ × ℝ) :=
  C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst ++ C.ins.map Prod.fst ++
    C.outs.map Prod.fst

/-- A vertex, an input point or an output point is a point of the configuration. -/
theorem Cfg.mem_points {C : Cfg S} {p : ℝ × ℝ} (h : C.IsVertex p ∨ C.IsIn p ∨ C.IsOut p) :
    p ∈ C.points := by
  unfold Cfg.points
  simp only [List.mem_append, List.mem_map]
  rcases h with (⟨e, he, h | h⟩ | h) | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨e, he, h⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, h⟩)))
  · exact Or.inl (Or.inl (Or.inr (List.mem_map.1 h)))
  · exact Or.inl (Or.inr (List.mem_map.1 h))
  · exact Or.inr (List.mem_map.1 h)

/-- The points of a finite list are uniformly separated. -/
theorem exists_two_mul_le_dist (l : List (ℝ × ℝ)) :
    ∃ ε > 0, ∀ u ∈ l, ∀ w ∈ l, u ≠ w → 2 * ε ≤ dist u w := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ {u | u ∈ l}, ∀ w ∈ {w | w ∈ l}, u ≠ w →
      2 * ε ≤ dist u w := by
    rw [Filter.eventually_all_finite (List.finite_toSet l)]
    intro u _
    rw [Filter.eventually_all_finite (List.finite_toSet l)]
    intro w _
    by_cases huw : u = w
    · exact Filter.Eventually.of_forall fun ε h => (h huw).elim
    · have hd : 0 < dist u w / 2 := by
        have := dist_pos.2 huw
        linarith
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < dist u w / 2 :=
        nhdsWithin_le_nhds (eventually_lt_nhds hd)
      filter_upwards [h1] with ε hε _
      linarith
  obtain ⟨ε, hε, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hε⟩

open Classical in
/-- Moving the points of a list one at a time keeps the class of the sweep. -/
theorem Cfg.eqv_sweepAt_hybrid {B : Cfg S} {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    (hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < ε) →
      (B.map ψ).Robust δ₀ ∧ (B.map ψ).Generic δ₀)
    (hsep : ∀ u w, (B.IsVertex u ∨ B.IsIn u ∨ B.IsOut u) → (B.IsVertex w ∨ B.IsIn w ∨ B.IsOut w) →
      u ≠ w → 2 * ε ≤ dist u w)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : ∀ p, dist (φ p) p < ε)
    (hty : IsPath B.dom (sweepAt 0 (Edge.numAt δ₀ 0) B.edges B.boxes B.dom) B.cod)
    (l : List (ℝ × ℝ)) :
    Eqv B.dom B.cod (sweepAt 0 (Edge.numAt δ₀ 0) B.edges B.boxes B.dom)
      (sweepAt 0 (Edge.numAt δ₀ 0) (B.map fun p => if p ∈ l then φ p else p).edges
        (B.map fun p => if p ∈ l then φ p else p).boxes B.dom) := by
  induction l with
  | nil =>
    have : (fun p : ℝ × ℝ => if p ∈ ([] : List (ℝ × ℝ)) then φ p else p) = id := by
      funext p; simp
    rw [this, Cfg.map_id]
    exact Eqv.refl hty
  | cons v l ih =>
    have hψ : ∀ p, dist ((fun p => if p ∈ l then φ p else p) p) p < ε := by
      intro p
      by_cases hp : p ∈ l
      · simpa [hp] using hφ p
      · simpa [hp] using hε
    have key := Cfg.eqv_sweepAt_update hδ₀ hε hB hsep hψ v (φ v) (hφ v)
    have : Function.update (fun p => if p ∈ l then φ p else p) v (φ v) =
        fun p => if p ∈ v :: l then φ p else p := by
      funext p
      by_cases hpv : p = v
      · subst hpv; simp
      · simp [hpv]
    rw [this] at key
    exact ih.trans key

namespace Diagram

/-- Near a time of a motion the class of the sweep does not change. -/
theorem IsMotion.eventually_eqv_sweep {γ : ℝ → Diagram S} (hγ : IsMotion γ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, Eqv (γ t₀).dom (γ t₀).cod (γ t₀).sweep (γ t).sweep := by
  classical
  obtain ⟨δ₀, hδ₀, hval, hgen⟩ := (γ t₀).exists_tilt
  have hv0 := (hval 0 ⟨le_rfl, hδ₀.le⟩).1
  obtain ⟨hvδ, -, hfw⟩ := hval δ₀ ⟨hδ₀.le, le_rfl⟩
  have hG := hgen δ₀ ⟨hδ₀, le_rfl⟩
  have hbox : ∀ b ∈ (γ t₀).cfg.boxes, ∀ e ∈ (γ t₀).cfg.edges, e.EndsAt b.1 →
      0 < lev 0 (e.tgt - e.src) * lev δ₀ (e.tgt - e.src) := by
    intro b hb e he heb
    have h1 := hv0.box_side b hb e he heb
    have h2 := hvδ.box_side b hb e he heb
    have h3 := hfw e he
    simp only [Fwd] at h3
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · exact absurd (h3.1 (Or.inl h2)) (by
        rintro (h | ⟨h, -⟩) <;> linarith)
    · exact absurd (h3.2 (Or.inl h1)) (by
        rintro (h | ⟨h, -⟩) <;> linarith)
    · exact mul_pos h1 h2
  have hrob := hvδ.eventually_map_robust hG hv0.ins_before hv0.outs_after hbox
  obtain ⟨ε₁, hε₁, H₁⟩ := eventually_nearId_iff.1 hrob
  obtain ⟨ε₂, hε₂, hsep⟩ := exists_two_mul_le_dist (γ t₀).cfg.points
  obtain ⟨φ, hφ, hshape⟩ := hγ.pointsMove.exists_map ht₀
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hclose : ∀ᶠ t in 𝓝[Set.Icc 0 1] t₀, ∀ p, dist (φ t p) p < min ε₁ ε₂ :=
    hφ.eventually (eventually_nearId_iff.2 ⟨_, hε, fun φ h => h⟩)
  have hB : ∀ ψ : ℝ × ℝ → ℝ × ℝ, (∀ p, dist (ψ p) p < min ε₁ ε₂) →
      ((γ t₀).cfg.map ψ).Robust δ₀ ∧ ((γ t₀).cfg.map ψ).Generic δ₀ := fun ψ hψ =>
    let h := H₁ ψ fun p => (hψ p).trans_le (min_le_left _ _)
    ⟨h.1, h.2.1⟩
  have hsep' : ∀ u w, ((γ t₀).cfg.IsVertex u ∨ (γ t₀).cfg.IsIn u ∨ (γ t₀).cfg.IsOut u) →
      ((γ t₀).cfg.IsVertex w ∨ (γ t₀).cfg.IsIn w ∨ (γ t₀).cfg.IsOut w) → u ≠ w →
      2 * min ε₁ ε₂ ≤ dist u w := fun u w hu hw huw =>
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      (hsep u (Cfg.mem_points hu) w (Cfg.mem_points hw) huw)
  -- the numbers of the diagram at time `t₀` do not change between the tilts `0` and `δ₀`
  have hnum : ∀ e ∈ (γ t₀).edges, Edge.numAt δ₀ 0 e = e.num := by
    intro e he
    have := hfw e he
    simp [Edge.numAt, corr, this]
  have hsw0 : sweepAt 0 (Edge.numAt δ₀ 0) (γ t₀).cfg.edges (γ t₀).cfg.boxes (γ t₀).cfg.dom =
      (γ t₀).sweep := by
    rw [cfg_dom]
    exact sweepAt_congr_num hnum _
  have hty : IsPath (γ t₀).cfg.dom
      (sweepAt 0 (Edge.numAt δ₀ 0) (γ t₀).cfg.edges (γ t₀).cfg.boxes (γ t₀).cfg.dom)
      (γ t₀).cfg.cod := by
    rw [hsw0, cfg_dom, cfg_cod]
    exact (γ t₀).isPath_sweep
  filter_upwards [hclose, hshape, self_mem_nhdsWithin] with t hc hs htI
  have hchain := Cfg.eqv_sweepAt_hybrid hδ₀ hε hB hsep' hc hty (γ t₀).cfg.points
  have hmap : ((γ t₀).cfg.map fun p => if p ∈ (γ t₀).cfg.points then φ t p else p) =
      (γ t₀).cfg.map (φ t) :=
    Cfg.map_congr fun p hp => by simp [Cfg.mem_points hp]
  rw [hmap, hsw0, cfg_dom, cfg_cod] at hchain
  refine hchain.trans (Eqv.of_eq ?_ hchain.isPath_right)
  -- the numbers on the moved configuration are those of the diagram at time `t`
  have hrobt := (hB (φ t) hc).1 0 Set.left_mem_uIcc
  have huniq := hrobt.setNum_eq (γ t).cfg_valid hs
  have hid : (γ t).cfg.edges.map (Edge.setNum Edge.num) = (γ t).edges := by
    have h1 : (Edge.setNum Edge.num : Edge S.Obj → Edge S.Obj) = id := funext fun e => rfl
    rw [h1, List.map_id]
    rfl
  rw [hid] at huniq
  rw [← sweepAt_setNum, huniq, hs.2.1]
  have hd : (γ t₀).dom = (γ t).dom := (hγ.dom_eq ht₀).trans (hγ.dom_eq htI).symm
  rw [hd]
  rfl

/-- A motion keeps the class of the sweep. -/
theorem Moves.eqv_sweep {D D' : Diagram S} (h : D.Moves D') :
    Eqv D.dom D.cod D.sweep D'.sweep := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := h
  refine eqv_of_locally (w := fun t => (γ t).sweep) zero_le_one fun t ht => ?_
  have h1 := hγ.eventually_eqv_sweep ht
  rw [hγ.dom_eq ht, hγ.cod_eq ht] at h1
  exact h1

end Diagram

namespace WordCat

variable {T : Sig.{u}}

/-- A nonempty word of slabs is a path from at most one source. -/
theorem IsPath.src_unique {X X' Y Y' : List T.Label} {w : List (Slab T)} (hw : w ≠ [])
    (h : IsPath X w Y) (h' : IsPath X' w Y') : X = X' := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s w => exact h.1.trans h'.1.symm

/-- A word of slabs is a path from a given source to at most one target. -/
theorem IsPath.tgt_unique {X Y Y' : List T.Label} {w : List (Slab T)}
    (h : IsPath X w Y) (h' : IsPath X w Y') : Y = Y' := by
  induction w generalizing X with
  | nil => exact h.symm.trans h'
  | cons s w ih => exact ih h.2 h'.2

end WordCat

namespace Diagram

/-- Planar isotopic diagrams have the same domain. -/
theorem PlanarIsotopic.dom_eq {D D' : Diagram S} (h : D.PlanarIsotopic D') : D.dom = D'.dom := by
  induction h with
  | rel D D' h =>
    rcases h with h | ⟨γ, hγ, rfl, rfl⟩
    · exact congrArg (List.map Prod.snd) h.2.2.1
    · exact (hγ.dom_eq ⟨zero_le_one, le_rfl⟩).symm
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- Planar isotopic diagrams have the same codomain. -/
theorem PlanarIsotopic.cod_eq {D D' : Diagram S} (h : D.PlanarIsotopic D') : D.cod = D'.cod := by
  induction h with
  | rel D D' h =>
    rcases h with h | ⟨γ, hγ, rfl, rfl⟩
    · exact congrArg (List.map Prod.snd) h.2.2.2.1
    · exact (hγ.cod_eq ⟨zero_le_one, le_rfl⟩).symm
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- Planar isotopic diagrams have sweeps with the same class in the word category. -/
theorem PlanarIsotopic.eqv_sweep {D D' : Diagram S} (h : D.PlanarIsotopic D') :
    Eqv D.dom D.cod D.sweep D'.sweep := by
  induction h with
  | rel D D' h =>
    rcases h with h | h
    · exact Eqv.of_eq h.sweep_eq D.isPath_sweep
    · exact h.eqv_sweep
  | refl D => exact Eqv.refl D.isPath_sweep
  | symm D D' h ih =>
    rw [← PlanarIsotopic.dom_eq h, ← PlanarIsotopic.cod_eq h]
    exact ih.symm
  | trans D D' D'' h _ ih ih' =>
    rw [← PlanarIsotopic.dom_eq h, ← PlanarIsotopic.cod_eq h] at ih'
    exact ih.trans ih'

/-- Planar isotopic diagrams give the same morphism of the word category, whatever the objects
at which their sweeps are typed. -/
theorem PlanarIsotopic.homMk_sweep_eq {D D' : Diagram S} (h : D.PlanarIsotopic D')
    {X Y : Obj S.wordSig} (p : IsPath X.as D.sweep Y.as) (p' : IsPath X.as D'.sweep Y.as) :
    homMk (⟨D.sweep, p⟩ : Word X Y) = homMk ⟨D'.sweep, p'⟩ := by
  by_cases h0 : D.sweep = [] ∧ D'.sweep = []
  · exact homMk_congr (h0.1.trans h0.2.symm)
  · have hX : D.dom = X.as := by
      by_cases h1 : D.sweep = []
      · have h2 : D'.sweep ≠ [] := fun h2 => h0 ⟨h1, h2⟩
        exact (PlanarIsotopic.dom_eq h).trans (IsPath.src_unique h2 D'.isPath_sweep p')
      · exact IsPath.src_unique h1 D.isPath_sweep p
    have hY : D.cod = Y.as := IsPath.tgt_unique (hX ▸ D.isPath_sweep) p
    have hX' : X = Obj.mk D.dom := hX.symm
    have hY' : Y = Obj.mk D.cod := hY.symm
    subst hX' hY'
    exact (PlanarIsotopic.eqv_sweep h).homMk_eq p p'

/-- The sweep of a diagram made of a diagram drawn above another one gives the tensor product
of the morphisms of the word category given by the sweeps of the two diagrams. -/
theorem IsTensor.homMk_sweep_eq {F D E : Diagram S} (h : F.IsTensor D E)
    {X Y X' Y' : Obj S.wordSig} (hd : D.dom = X.as) (hc : D.cod = Y.as) (hd' : E.dom = X'.as)
    (hc' : E.cod = Y'.as) (p : IsPath X.as D.sweep Y.as) (p' : IsPath X'.as E.sweep Y'.as)
    (q : IsPath (X ⊗ X').as F.sweep (Y ⊗ Y').as) :
    homMk (⟨F.sweep, q⟩ : Word (X ⊗ X') (Y ⊗ Y')) =
      homMk (⟨D.sweep, p⟩ : Word X Y) ⊗ₘ homMk (⟨E.sweep, p'⟩ : Word X' Y') := by
  have e₁ : X = Obj.mk D.dom := hd.symm
  have e₂ : Y = Obj.mk D.cod := hc.symm
  have e₃ : X' = Obj.mk E.dom := hd'.symm
  have e₄ : Y' = Obj.mk E.cod := hc'.symm
  subst e₁ e₂ e₃ e₄
  exact (h.eqv_sweep.homMk_eq ((p.addRight _).append (p'.addLeft _)) q).symm

/-- The sweep of a diagram without boxes and with at most one turning point is empty or a
single cup or cap. -/
theorem sweep_eq_nil_or_turn (D : Diagram S) (hb : D.boxes = [])
    (ht : ∀ p q, D.IsTurn p → D.IsTurn q → p = q) :
    D.sweep = [] ∨ ∃ l y r, D.sweep = [⟨l, Gen.cup y, r⟩] ∨ D.sweep = [⟨l, Gen.cap y, r⟩] := by
  by_cases h : ∃ p, D.IsTurn p
  · obtain ⟨p, hp⟩ := h
    have h1 : ∀ q, q ∈ D.boxes.map Prod.fst ∨ D.IsTurn q ↔ q = p := by
      intro q
      constructor
      · rintro (hq | hq)
        · simp [hb] at hq
        · exact ht q p hq hp
      · rintro rfl
        exact Or.inr hp
    obtain ⟨g, hg, hs⟩ := D.sweep_eq_singleton h1
    obtain ⟨x, hx | hx⟩ := D.genAt_turn hp
    · rw [hx] at hg
      cases hg
      exact Or.inr ⟨_, x, _, Or.inl hs⟩
    · rw [hx] at hg
      cases hg
      exact Or.inr ⟨_, x, _, Or.inr hs⟩
  · exact Or.inl (D.sweep_eq_nil hb fun p hp => h ⟨p, hp⟩)

/-- The sweep of a diagram with one box and without turning points is the slab of the box. -/
theorem sweep_eq_box (D : Diagram S) (f : S.Mor) (hb : D.boxes.map Prod.snd = [f])
    (ht : ∀ p, ¬ D.IsTurn p) : ∃ l r, D.sweep = [⟨l, Gen.box f, r⟩] := by
  obtain ⟨b, hb', rfl⟩ : ∃ b, D.boxes = [b] ∧ b.2 = f := by
    cases hD : D.boxes with
    | nil => simp [hD] at hb
    | cons b l =>
      cases l with
      | nil =>
        rw [hD] at hb
        exact ⟨b, rfl, by simpa using hb⟩
      | cons c l => simp [hD] at hb
  have h1 : ∀ q, q ∈ D.boxes.map Prod.fst ∨ D.IsTurn q ↔ q = b.1 := by
    intro q
    constructor
    · rintro (hq | hq)
      · simpa [hb'] using hq
      · exact absurd hq (ht q)
    · rintro rfl
      exact Or.inl (by simp [hb'])
  obtain ⟨g, hg, hs⟩ := D.sweep_eq_singleton h1
  rw [D.genAt_box (b := b) (by simp [hb'])] at hg
  cases hg
  exact ⟨_, _, hs⟩

end Diagram

end Autonomous
