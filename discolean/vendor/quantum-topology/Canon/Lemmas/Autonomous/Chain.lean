/-
Chains of standard slabs and the isotopies between them.
-/
import Canon.Lemmas.Autonomous.SlabCut

/-!
# Chains of standard slabs

This file collects the isotopies, with the two sides kept fixed, between composites of strips
and slabs: the heights on the line between two pieces may be changed, two strips merge into
one, a strip is absorbed by a slab, and a strip followed by a slab becomes the standard slab
followed by a strip.  Chains of standard slabs with the same word are isotopic, wherever their
slabs are placed.
-/

open Set

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-! ### Planar isotopy is transitive -/

/-- Planar isotopy is transitive. -/
theorem PlanarIsotopic.trans {D D' D'' : Diagram S} (h : D.PlanarIsotopic D')
    (h' : D'.PlanarIsotopic D'') : D.PlanarIsotopic D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Diagrams that show the same picture are planar isotopic. -/
theorem SamePicture.planarIsotopic {D D' : Diagram S} (h : D.SamePicture D') :
    D.PlanarIsotopic D' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- The two ends of a motion are planar isotopic. -/
theorem Moves.planarIsotopic {D D' : Diagram S} (h : D.Moves D') : D.PlanarIsotopic D' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-! ### Linear interpolation of heights -/

/-- The time of a motion, clamped to the unit interval. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The clamped time is nonnegative. -/
theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

/-- The clamped time is at most one. -/
theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- Clamping does not change the time `0`. -/
@[simp] theorem clamp01_zero : clamp01 0 = 0 := by simp [clamp01]

/-- Clamping does not change the time `1`. -/
@[simp] theorem clamp01_one : clamp01 1 = 1 := by simp [clamp01]

/-- Clamping to the unit interval is continuous. -/
theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  fun_prop

/-- The heights `a` at time `0` moved linearly to the heights `a'` at time `1`. -/
noncomputable def mix (t : ℝ) (a a' : ℕ → ℝ) : ℕ → ℝ :=
  fun i => (1 - clamp01 t) * a i + clamp01 t * a' i

/-- At the time `0` the moving heights are the heights `a`. -/
@[simp] theorem mix_zero (a a' : ℕ → ℝ) : mix 0 a a' = a := by
  funext i
  simp [mix]

/-- At the time `1` the moving heights are the heights `a'`. -/
@[simp] theorem mix_one (a a' : ℕ → ℝ) : mix 1 a a' = a' := by
  funext i
  simp [mix]

/-- Each of the moving heights depends continuously on the time. -/
theorem continuous_mix (a a' : ℕ → ℝ) (i : ℕ) : Continuous fun t => mix t a a' i := by
  unfold mix
  exact ((continuous_const.sub continuous_clamp01).mul continuous_const).add
    (continuous_clamp01.mul continuous_const)

/-- A convex combination of two positive numbers is positive. -/
theorem lerp_pos {τ x y : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - τ) * x + τ * y := by
  rcases le_or_gt τ (1 / 2) with h | h
  · nlinarith [mul_nonneg h0 hy.le, mul_nonneg (sub_nonneg.2 h) hx.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hx.le, mul_pos (sub_pos.2 h) hy]

/-- If the first `n` heights decrease at both ends of the motion, they decrease at every time. -/
theorem mix_decr {n : ℕ} {a a' : ℕ → ℝ} (h : ∀ i j, i < j → j < n → a j < a i)
    (h' : ∀ i j, i < j → j < n → a' j < a' i) (t : ℝ) :
    ∀ i j, i < j → j < n → mix t a a' j < mix t a a' i := by
  intro i j hij hj
  have h0 := clamp01_nonneg t
  have h1 := clamp01_le_one t
  have e := lerp_pos h0 h1 (sub_pos.2 (h i j hij hj)) (sub_pos.2 (h' i j hij hj))
  simp only [mix]
  linarith

/-! ### Composites: sides, inputs and outputs -/

/-- The left side of a composite is the left side of its first factor. -/
theorem comp_left (D E : Diagram S) : (D.comp E).left = D.left := by
  unfold comp
  split_ifs <;> rfl

/-- The inputs of a composite are the inputs of its first factor. -/
theorem comp_ins (D E : Diagram S) : (D.comp E).ins = D.ins := by
  unfold comp
  split_ifs <;> rfl

/-- The right side of a composite of composable diagrams is the right side of the second factor. -/
theorem comp_right (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    (D.comp E).right = E.right := by
  rw [comp_eq D E h₁ h₂]
  rfl

/-- The outputs of a composite of composable diagrams are the outputs of the second factor. -/
theorem comp_outs (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    (D.comp E).outs = E.outs := by
  rw [comp_eq D E h₁ h₂]
  rfl

/-- A continuous family over the real line whose sides, inputs and outputs do not change gives
a motion that keeps them fixed. -/
theorem movesRel_of_isContFamily {F : ℝ → Diagram S} (hF : IsContFamily F)
    (hfix : ∀ t, (F t).left = (F 0).left ∧ (F t).right = (F 0).right ∧
      (F t).ins = (F 0).ins ∧ (F t).outs = (F 0).outs) : (F 0).MovesRel (F 1) :=
  ⟨F, hF.isMotion, rfl, rfl, hfix⟩

/-- Two continuous families that can be composed at every time, the first with fixed left side
and inputs, the second with fixed right side and outputs: the composite at time `0` moves to
the composite at time `1`, the sides being kept fixed. -/
theorem comp_movesRel {A B : ℝ → Diagram S} (hA : IsContFamily A) (hB : IsContFamily B)
    (h₁ : ∀ t, (A t).right = (B t).left) (h₂ : ∀ t, (A t).outs = (B t).ins)
    (hl : ∀ t, (A t).left = (A 0).left) (hi : ∀ t, (A t).ins = (A 0).ins)
    (hr : ∀ t, (B t).right = (B 0).right) (ho : ∀ t, (B t).outs = (B 0).outs) :
    ((A 0).comp (B 0)).MovesRel ((A 1).comp (B 1)) := by
  refine movesRel_of_isContFamily (F := fun t => (A t).comp (B t)) (hA.comp' hB h₁ h₂) fun t => ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [comp_left, comp_left, hl]
  · rw [comp_right _ _ (h₁ t) (h₂ t), comp_right _ _ (h₁ 0) (h₂ 0), hr]
  · rw [comp_ins, comp_ins, hi]
  · rw [comp_outs _ _ (h₁ t) (h₂ t), comp_outs _ _ (h₁ 0) (h₂ 0), ho]


/-! ### Changing the heights on the line between two pieces -/

section Seam

variable {x₀ c ξ x₁ : ℝ} {l : List (S.Obj × ℤ)} {k : Kind S} {r : List (S.Obj × ℤ)}

/-- The number of labels on the left of a slab: the passive strands above the node, the inputs of
the node and the passive strands below it. -/
theorem length_src (l : List (S.Obj × ℤ)) (k : Kind S) (r : List (S.Obj × ℤ)) :
    (l ++ (k.dom ++ r)).length = l.length + k.dom.length + r.length := by
  simp [Nat.add_assoc]

/-- The number of labels on the right of a slab: the passive strands above the node, the outputs of
the node and the passive strands below it. -/
theorem length_tgt (l : List (S.Obj × ℤ)) (k : Kind S) (r : List (S.Obj × ℤ)) :
    (l ++ (k.cod ++ r)).length = l.length + k.cod.length + r.length := by
  simp [Nat.add_assoc]

/-- The height that moves linearly from `η` to `η'` depends continuously on the time. -/
theorem continuous_lerp (η η' : ℝ) :
    Continuous fun t => (1 - clamp01 t) * η + clamp01 t * η' :=
  ((continuous_const.sub continuous_clamp01).mul continuous_const).add
    (continuous_clamp01.mul continuous_const)

/-- A strip followed by a slab: the heights on the line between them and the height of the node
may be changed. -/
theorem strip_comp_tslab_movesRel {a m m' b : ℕ → ℝ} {η η' : ℝ}
    (h₁ : StripOK x₀ c (l.length + k.dom.length + r.length) a m)
    (h₂ : TSlabOK c ξ x₁ l k r m b η)
    (h₁' : StripOK x₀ c (l.length + k.dom.length + r.length) a m')
    (h₂' : TSlabOK c ξ x₁ l k r m' b η') :
    ((strip x₀ c (l ++ (k.dom ++ r)) a m).comp (tslab c ξ x₁ l k r m b η)).MovesRel
      ((strip x₀ c (l ++ (k.dom ++ r)) a m').comp (tslab c ξ x₁ l k r m' b η')) := by
  have hS : ∀ t, StripOK x₀ c (l ++ (k.dom ++ r)).length a (mix t m m') := fun t => by
    rw [length_src]
    exact ⟨h₁.1, h₁.2.1, mix_decr h₁.2.2 h₁'.2.2 t⟩
  have hT : ∀ t, TSlabOK c ξ x₁ l k r (mix t m m') b
      ((1 - clamp01 t) * η + clamp01 t * η') := fun t => by
    have := TSlabOK.lerp (clamp01_nonneg t) (clamp01_le_one t) h₂ h₂'
    have hb : (fun i => (1 - clamp01 t) * b i + clamp01 t * b i) = b := by
      funext i
      ring
    rw [hb] at this
    exact this
  have := comp_movesRel (A := fun t => strip x₀ c (l ++ (k.dom ++ r)) a (mix t m m'))
    (B := fun t => tslab c ξ x₁ l k r (mix t m m') b ((1 - clamp01 t) * η + clamp01 t * η'))
    (isContFamily_strip _ continuous_const continuous_const (fun _ => continuous_const)
      (fun i => continuous_mix m m' i) hS)
    (isContFamily_tslab l k r continuous_const continuous_const continuous_const
      (continuous_lerp η η') (fun i => continuous_mix m m' i) (fun _ => continuous_const) hT)
    (fun t => by rw [strip_right (hS t).1, tslab_left (hT t)])
    (fun t => by rw [strip_outs (hS t), tslab_ins (hT t)])
    (fun t => by rw [strip_left (hS t).1, strip_left (hS 0).1])
    (fun t => by rw [strip_ins (hS t), strip_ins (hS 0)])
    (fun t => by rw [tslab_right (hT t), tslab_right (hT 0)])
    (fun t => by rw [tslab_outs (hT t), tslab_outs (hT 0)])
  simpa using this

/-- A slab followed by a strip: the heights on the line between them and the height of the node
may be changed. -/
theorem tslab_comp_strip_movesRel {a m m' b : ℕ → ℝ} {η η' : ℝ}
    (h₁ : TSlabOK x₀ ξ c l k r a m η)
    (h₂ : StripOK c x₁ (l.length + k.cod.length + r.length) m b)
    (h₁' : TSlabOK x₀ ξ c l k r a m' η')
    (h₂' : StripOK c x₁ (l.length + k.cod.length + r.length) m' b) :
    ((tslab x₀ ξ c l k r a m η).comp (strip c x₁ (l ++ (k.cod ++ r)) m b)).MovesRel
      ((tslab x₀ ξ c l k r a m' η').comp (strip c x₁ (l ++ (k.cod ++ r)) m' b)) := by
  have hS : ∀ t, StripOK c x₁ (l ++ (k.cod ++ r)).length (mix t m m') b := fun t => by
    rw [length_tgt]
    exact ⟨h₂.1, mix_decr h₂.2.1 h₂'.2.1 t, h₂.2.2⟩
  have hT : ∀ t, TSlabOK x₀ ξ c l k r a (mix t m m')
      ((1 - clamp01 t) * η + clamp01 t * η') := fun t => by
    have := TSlabOK.lerp (clamp01_nonneg t) (clamp01_le_one t) h₁ h₁'
    have ha : (fun i => (1 - clamp01 t) * a i + clamp01 t * a i) = a := by
      funext i
      ring
    rw [ha] at this
    exact this
  have := comp_movesRel
    (A := fun t => tslab x₀ ξ c l k r a (mix t m m') ((1 - clamp01 t) * η + clamp01 t * η'))
    (B := fun t => strip c x₁ (l ++ (k.cod ++ r)) (mix t m m') b)
    (isContFamily_tslab l k r continuous_const continuous_const continuous_const
      (continuous_lerp η η') (fun _ => continuous_const) (fun i => continuous_mix m m' i) hT)
    (isContFamily_strip _ continuous_const continuous_const (fun i => continuous_mix m m' i)
      (fun _ => continuous_const) hS)
    (fun t => by rw [tslab_right (hT t), strip_left (hS t).1])
    (fun t => by rw [tslab_outs (hT t), strip_ins (hS t)])
    (fun t => by rw [tslab_left (hT t), tslab_left (hT 0)])
    (fun t => by rw [tslab_ins (hT t), tslab_ins (hT 0)])
    (fun t => by rw [strip_right (hS t).1, strip_right (hS 0).1])
    (fun t => by rw [strip_outs (hS t), strip_outs (hS 0)])
  simpa using this

/-- Two slabs side by side: the heights on the line between them and the heights of the two
nodes may be changed. -/
theorem tslab_comp_tslab_movesRel {ξ' : ℝ} {l' : List (S.Obj × ℤ)} {k' : Kind S}
    {r' : List (S.Obj × ℤ)} {a m m' b : ℕ → ℝ} {η η' θ θ' : ℝ}
    (h₁ : TSlabOK x₀ ξ c l k r a m η) (h₂ : TSlabOK c ξ' x₁ l' k' r' m b θ)
    (h₁' : TSlabOK x₀ ξ c l k r a m' η') (h₂' : TSlabOK c ξ' x₁ l' k' r' m' b θ')
    (hty : l ++ (k.cod ++ r) = l' ++ (k'.dom ++ r')) :
    ((tslab x₀ ξ c l k r a m η).comp (tslab c ξ' x₁ l' k' r' m b θ)).MovesRel
      ((tslab x₀ ξ c l k r a m' η').comp (tslab c ξ' x₁ l' k' r' m' b θ')) := by
  have hT : ∀ t, TSlabOK x₀ ξ c l k r a (mix t m m')
      ((1 - clamp01 t) * η + clamp01 t * η') := fun t => by
    have := TSlabOK.lerp (clamp01_nonneg t) (clamp01_le_one t) h₁ h₁'
    have ha : (fun i => (1 - clamp01 t) * a i + clamp01 t * a i) = a := by
      funext i
      ring
    rw [ha] at this
    exact this
  have hT' : ∀ t, TSlabOK c ξ' x₁ l' k' r' (mix t m m') b
      ((1 - clamp01 t) * θ + clamp01 t * θ') := fun t => by
    have := TSlabOK.lerp (clamp01_nonneg t) (clamp01_le_one t) h₂ h₂'
    have hb : (fun i => (1 - clamp01 t) * b i + clamp01 t * b i) = b := by
      funext i
      ring
    rw [hb] at this
    exact this
  have := comp_movesRel
    (A := fun t => tslab x₀ ξ c l k r a (mix t m m') ((1 - clamp01 t) * η + clamp01 t * η'))
    (B := fun t => tslab c ξ' x₁ l' k' r' (mix t m m') b
      ((1 - clamp01 t) * θ + clamp01 t * θ'))
    (isContFamily_tslab l k r continuous_const continuous_const continuous_const
      (continuous_lerp η η') (fun _ => continuous_const) (fun i => continuous_mix m m' i) hT)
    (isContFamily_tslab l' k' r' continuous_const continuous_const continuous_const
      (continuous_lerp θ θ') (fun i => continuous_mix m m' i) (fun _ => continuous_const) hT')
    (fun t => by rw [tslab_right (hT t), tslab_left (hT' t)])
    (fun t => by rw [tslab_outs (hT t), tslab_ins (hT' t), hty])
    (fun t => by rw [tslab_left (hT t), tslab_left (hT 0)])
    (fun t => by rw [tslab_ins (hT t), tslab_ins (hT 0)])
    (fun t => by rw [tslab_right (hT' t), tslab_right (hT' 0)])
    (fun t => by rw [tslab_outs (hT' t), tslab_outs (hT' 0)])
  simpa using this

/-- Two strips side by side: the heights on the line between them may be changed. -/
theorem strip_comp_strip_movesRel {X : List (S.Obj × ℤ)} {a m m' b : ℕ → ℝ}
    (h₁ : StripOK x₀ c X.length a m) (h₂ : StripOK c x₁ X.length m b)
    (h₁' : StripOK x₀ c X.length a m') (h₂' : StripOK c x₁ X.length m' b) :
    ((strip x₀ c X a m).comp (strip c x₁ X m b) : Diagram S).MovesRel
      ((strip x₀ c X a m').comp (strip c x₁ X m' b)) := by
  have hS : ∀ t, StripOK x₀ c X.length a (mix t m m') := fun t =>
    ⟨h₁.1, h₁.2.1, mix_decr h₁.2.2 h₁'.2.2 t⟩
  have hS' : ∀ t, StripOK c x₁ X.length (mix t m m') b := fun t =>
    ⟨h₂.1, mix_decr h₂.2.1 h₂'.2.1 t, h₂.2.2⟩
  have := comp_movesRel (S := S) (A := fun t => strip x₀ c X a (mix t m m'))
    (B := fun t => strip c x₁ X (mix t m m') b)
    (isContFamily_strip _ continuous_const continuous_const (fun _ => continuous_const)
      (fun i => continuous_mix m m' i) hS)
    (isContFamily_strip _ continuous_const continuous_const (fun i => continuous_mix m m' i)
      (fun _ => continuous_const) hS')
    (fun t => by rw [strip_right (hS t).1, strip_left (hS' t).1])
    (fun t => by rw [strip_outs (hS t), strip_ins (hS' t)])
    (fun t => by rw [strip_left (hS t).1, strip_left (hS 0).1])
    (fun t => by rw [strip_ins (hS t), strip_ins (hS 0)])
    (fun t => by rw [strip_right (hS' t).1, strip_right (hS' 0).1])
    (fun t => by rw [strip_outs (hS' t), strip_outs (hS' 0)])
  simpa using this


/-- The standard heights decrease. -/
theorem canon_decr (y₀ : ℝ) (n : ℕ) : ∀ i j, i < j → j < n → canon y₀ j < canon y₀ i := by
  intro i j hij _
  have : (i : ℝ) < j := by exact_mod_cast hij
  simp only [canon]
  linarith

/-- The height on a line at an abscissa between its two ends is monotone in the heights of the
ends. -/
theorem hAt_lt_hAt {a a' b b' : ℝ} (h₀ : x₀ < c) (h₁ : c < x₁) (ha : a' < a) (hb : b' < b) :
    hAt x₀ x₁ c a' b' < hAt x₀ x₁ c a b := by
  have hx : 0 < x₁ - x₀ := by linarith
  have key : hAt x₀ x₁ c a b - hAt x₀ x₁ c a' b' =
      (1 - (c - x₀) / (x₁ - x₀)) * (a - a') + (c - x₀) / (x₁ - x₀) * (b - b') := by
    simp only [hAt]
    field_simp
    ring
  have h0 : 0 ≤ (c - x₀) / (x₁ - x₀) := div_nonneg (by linarith) hx.le
  have h1 : (c - x₀) / (x₁ - x₀) ≤ 1 := by
    rw [div_le_one hx]
    linarith
  have := lerp_pos h0 h1 (sub_pos.2 ha) (sub_pos.2 hb)
  linarith

/-- Two strips side by side merge into one strip. -/
theorem strip_comp_strip_isoRel {X : List (S.Obj × ℤ)} {a m b : ℕ → ℝ}
    (h : StripOK x₀ c X.length a m) (h' : StripOK c x₁ X.length m b) :
    ((strip x₀ c X a m).comp (strip c x₁ X m b) : Diagram S).IsoRel (strip x₀ x₁ X a b) := by
  have hab : StripOK x₀ x₁ X.length a b := ⟨h.1.trans h'.1, h.2.1, h'.2.2⟩
  have hK : ∀ i j, i < j → j < X.length →
      hAt x₀ x₁ c (a j) (b j) < hAt x₀ x₁ c (a i) (b i) := fun i j hij hj =>
    hAt_lt_hAt h.1 h'.1 (h.2.1 i j hij hj) (h'.2.2 i j hij hj)
  exact (strip_comp_strip_movesRel h h' ⟨h.1, h.2.1, hK⟩ ⟨h'.1, hK, h'.2.2⟩).isoRel.trans
    (strip_cut hab h.1 h'.1).symm.isoRel

/-- A strip from the standard heights followed by a slab is isotopic to the standard slab
followed by a strip from the standard heights. -/
theorem strip_comp_tslab_isoRel_cslab {y₀ : ℝ} {s : WordCat.Slab S.wordSig} {m b : ℕ → ℝ}
    {η c' : ℝ} (h₀ : x₀ < c) (ht : TSlabOK c ξ x₁ s.left (.gen s.gen) s.right m b η)
    (hc₀ : ξ < c') (hc₁ : c' < x₁) :
    ((strip x₀ c s.src (canon y₀) m).comp
        (tslab c ξ x₁ s.left (.gen s.gen) s.right m b η)).IsoRel
      ((cslab x₀ ξ c' y₀ s).comp (strip c' x₁ s.tgt (canon y₀) b)) := by
  obtain ⟨η₁, hW⟩ := exists_tslabOK (S := S) (x₀ := x₀) (ξ := ξ) (x₁ := x₁) (l := s.left)
    (k := .gen s.gen) (r := s.right) (a := canon y₀) (b := b) (h₀.trans ht.1) ht.2.1
    (canon_decr y₀ _) ht.2.2.2.1
  have hL := TSlabOK.cutL hW h₀ ht.1
  have hR := TSlabOK.cutR hW hc₀ hc₁
  have e1 := strip_comp_tslab_movesRel ⟨h₀, canon_decr y₀ _, ht.2.2.1⟩ ht hL.1 hL.2
  have e2 := (tslab_cut_left hW h₀ ht.1).symm
  have e3 := tslab_cut_right hW hc₀ hc₁
  have e4 := tslab_comp_strip_movesRel hR.1 hR.2 (tslabOK_cslab (h₀.trans ht.1) hc₀ y₀ s)
    ⟨hc₁, canon_decr y₀ _, ht.2.2.2.1⟩
  exact e1.isoRel.trans (e2.isoRel.trans (e3.isoRel.trans e4.isoRel))

/-- A node that is a bend may be placed on the straight line between its two neighbours. -/
theorem tslabOK_bend {w : S.Obj × ℤ} {a b : ℕ → ℝ} (h₀ : x₀ < ξ) (h₁ : ξ < x₁)
    (ha : ∀ i j, i < j → j < l.length + 1 + r.length → a j < a i)
    (hb : ∀ i j, i < j → j < l.length + 1 + r.length → b j < b i) :
    TSlabOK x₀ ξ x₁ l (.bend w) r a b (hAt x₀ x₁ ξ (a l.length) (b l.length)) := by
  have hx : 0 < x₁ - x₀ := by linarith
  have key : ∀ u v : ℝ, hAt x₀ x₁ ξ u v * (x₁ - x₀) = u * (x₁ - ξ) + v * (ξ - x₀) := by
    intro u v
    simp only [hAt]
    field_simp
    ring
  refine ⟨h₀, h₁, ha, hb, fun i hi => ?_, fun i hi => ?_⟩
  · rw [key]
    have e1 := ha i l.length hi (by omega)
    have e2 := hb i l.length hi (by omega)
    nlinarith
  · rw [key]
    have e1 := ha l.length (i + (l.length + 1)) (by omega) (by omega)
    have e2 := hb l.length (i + (l.length + 1)) (by omega) (by omega)
    change a (i + (l.length + 1)) * (x₁ - ξ) + b (i + (l.length + 1)) * (ξ - x₀) < _
    nlinarith

/-- A strip from the standard heights followed by a slab whose node is a bend is isotopic to a
strip. -/
theorem strip_comp_tslab_isoRel_strip {y₀ : ℝ} {w : S.Obj × ℤ} {m b : ℕ → ℝ} {η : ℝ}
    (h₀ : x₀ < c) (ht : TSlabOK c ξ x₁ l (.bend w) r m b η) :
    ((strip x₀ c (l ++ (w :: r)) (canon y₀) m).comp (tslab c ξ x₁ l (.bend w) r m b η)).IsoRel
      (strip x₀ x₁ (l ++ (w :: r)) (canon y₀) b) := by
  have hW : TSlabOK x₀ ξ x₁ l (.bend w) r (canon y₀) b
      (hAt x₀ x₁ ξ (canon y₀ l.length) (b l.length)) :=
    tslabOK_bend (h₀.trans ht.1) ht.2.1 (canon_decr y₀ _) ht.2.2.2.1
  have hL := TSlabOK.cutL hW h₀ ht.1
  have e1 := strip_comp_tslab_movesRel ⟨h₀, canon_decr y₀ _, ht.2.2.1⟩ ht hL.1 hL.2
  have e2 := (tslab_cut_left hW h₀ ht.1).symm
  have e3 := tslab_bend hW rfl
  exact e1.isoRel.trans (e2.isoRel.trans e3.isoRel)

/-- A strip at the standard heights followed by a standard slab is a standard slab. -/
theorem strip_comp_cslab_isoRel {y₀ : ℝ} {s : WordCat.Slab S.wordSig} (h₀ : x₀ < c)
    (h₁ : c < ξ) (h₂ : ξ < x₁) :
    ((strip x₀ c s.src (canon y₀) (canon y₀)).comp (cslab c ξ x₁ y₀ s)).IsoRel
      (cslab x₀ ξ x₁ y₀ s) := by
  have hW := tslabOK_cslab (S := S) (h₀.trans h₁) h₂ y₀ s
  have hL := TSlabOK.cutL hW h₀ h₁
  have e1 := strip_comp_tslab_movesRel (S := S) ⟨h₀, canon_decr y₀ _, canon_decr y₀ _⟩
    (tslabOK_cslab h₁ h₂ y₀ s) hL.1 hL.2
  exact e1.isoRel.trans (tslab_cut_left hW h₀ h₁).symm.isoRel

end Seam


/-! ### Chains of standard slabs -/

section Chain

open WordCat

variable {y₀ x₀ ξ x₁ : ℝ} {s : Slab S.wordSig}

/-- The left side of a standard slab. -/
theorem cslab_left (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y₀ : ℝ) (s : Slab S.wordSig) :
    (cslab x₀ ξ x₁ y₀ s).left = x₀ :=
  tslab_left (tslabOK_cslab h₀ h₁ y₀ s)

/-- The right side of a standard slab. -/
theorem cslab_right (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y₀ : ℝ) (s : Slab S.wordSig) :
    (cslab x₀ ξ x₁ y₀ s).right = x₁ :=
  tslab_right (tslabOK_cslab h₀ h₁ y₀ s)

/-- The inputs of a standard slab: the source labels of the slab at the standard heights. -/
theorem cslab_ins (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y₀ : ℝ) (s : Slab S.wordSig) :
    (cslab x₀ ξ x₁ y₀ s).ins = hts s.src (canon y₀) :=
  tslab_ins (tslabOK_cslab h₀ h₁ y₀ s)

/-- The outputs of a standard slab: the target labels of the slab at the standard heights. -/
theorem cslab_outs (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y₀ : ℝ) (s : Slab S.wordSig) :
    (cslab x₀ ξ x₁ y₀ s).outs = hts s.tgt (canon y₀) :=
  tslab_outs (tslabOK_cslab h₀ h₁ y₀ s)

/-- `IsChainT y₀ x₀ w T D`: the diagram `D` consists of the standard slabs of the word `w`, side
by side from the abscissa `x₀` on, followed by the diagram `T`. -/
inductive IsChainT (y₀ : ℝ) : ℝ → List (Slab S.wordSig) → Diagram S → Diagram S → Prop
  | nil (T : Diagram S) : IsChainT y₀ T.left [] T T
  | cons {x₀ ξ x₁ : ℝ} {s : Slab S.wordSig} {w : List (Slab S.wordSig)} {T D : Diagram S}
      (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (h : IsChainT y₀ x₁ w T D) :
      IsChainT y₀ x₀ (s :: w) T ((cslab x₀ ξ x₁ y₀ s).comp D)

/-- The sides, inputs and outputs of a chain. -/
theorem IsChainT.frame {w : List (Slab S.wordSig)} {T D : Diagram S}
    (h : IsChainT y₀ x₀ w T D) {X Y : List (S.Obj × ℤ)} (hw : IsPath X w Y)
    (hT : T.ins = hts Y (canon y₀)) :
    D.left = x₀ ∧ D.right = T.right ∧ D.ins = hts X (canon y₀) ∧ D.outs = T.outs := by
  induction h generalizing X with
  | nil T =>
    cases hw
    exact ⟨rfl, rfl, hT, rfl⟩
  | @cons x₀ ξ x₁ s w T D h₀ h₁ h ih =>
    obtain ⟨rfl, hw'⟩ := hw
    obtain ⟨e1, e2, e3, e4⟩ := ih hw' hT
    have c1 : (cslab x₀ ξ x₁ y₀ s).right = D.left := by rw [cslab_right h₀ h₁, e1]
    have c2 : (cslab x₀ ξ x₁ y₀ s).outs = D.ins := by rw [cslab_outs h₀ h₁, e3]
    exact ⟨by rw [comp_left, cslab_left h₀ h₁], by rw [comp_right _ _ c1 c2, e2],
      by rw [comp_ins, cslab_ins h₀ h₁], by rw [comp_outs _ _ c1 c2, e4]⟩

/-- A chain followed by a chain is a chain. -/
theorem IsChainT.append {w w' : List (Slab S.wordSig)} {T T' D : Diagram S}
    (h : IsChainT y₀ x₀ w T' D) (h' : IsChainT y₀ T'.left w' T T') :
    IsChainT y₀ x₀ (w ++ w') T D := by
  induction h with
  | nil T' => exact h'
  | cons h₀ h₁ _ ih => exact IsChainT.cons h₀ h₁ (ih h')

/-- An isotopy of the last piece of a chain, with its sides kept fixed, gives one of the chain. -/
theorem IsChainT.isoRel_tail {w : List (Slab S.wordSig)} {T T' D : Diagram S}
    (h : IsChainT y₀ x₀ w T D) {X Y : List (S.Obj × ℤ)} (hw : IsPath X w Y)
    (hT : T.ins = hts Y (canon y₀)) (hTT' : T.IsoRel T') :
    ∃ D', IsChainT y₀ x₀ w T' D' ∧ D.IsoRel D' := by
  induction h generalizing X with
  | nil T =>
    refine ⟨T', ?_, hTT'⟩
    rw [(IsoRel.frame hTT').1]
    exact IsChainT.nil T'
  | @cons x₀ ξ x₁ s w T D h₀ h₁ h ih =>
    obtain ⟨rfl, hw'⟩ := hw
    obtain ⟨D', hD', hiso⟩ := ih hw' hT hTT'
    obtain ⟨e1, -, e3, -⟩ := h.frame hw' hT
    exact ⟨_, IsChainT.cons h₀ h₁ hD', hiso.comp_right _ (by rw [cslab_right h₀ h₁, e1])
      (by rw [cslab_outs h₀ h₁, e3])⟩

/-- A chain followed by a diagram is a chain whose last piece is followed by that diagram. -/
theorem IsChainT.comp {w : List (Slab S.wordSig)} {T D : Diagram S}
    (h : IsChainT y₀ x₀ w T D) {X Y : List (S.Obj × ℤ)} (hw : IsPath X w Y)
    (hT : T.ins = hts Y (canon y₀)) (U : Diagram S) (h₁ : T.right = U.left)
    (h₂ : T.outs = U.ins) : IsChainT y₀ x₀ w (T.comp U) (D.comp U) := by
  induction h generalizing X with
  | nil T =>
    have := IsChainT.nil (y₀ := y₀) (T.comp U)
    rwa [comp_left] at this
  | @cons x₀ ξ x₁ s w T D h₀ h₁' h ih =>
    obtain ⟨rfl, hw'⟩ := hw
    obtain ⟨e1, e2, e3, e4⟩ := h.frame hw' hT
    rw [comp_assoc _ _ _ (by rw [cslab_right h₀ h₁', e1]) (by rw [cslab_outs h₀ h₁', e3])
      (by rw [e2, h₁]) (by rw [e4, h₂])]
    exact IsChainT.cons h₀ h₁' (ih hw' hT h₁ h₂)


/-- The end of a path, computed from its source and its slabs, is its target. -/
theorem isPath_endOf {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)} (hw : IsPath X w Y) :
    endOf X w = Y := by
  induction w generalizing X with
  | nil => exact hw
  | cons s w ih => exact ih hw.2

/-- A chain with given abscissas is a chain. -/
theorem isChainT_chain (y₀ : ℝ) (w : List (Slab S.wordSig)) :
    ∀ (c : ℕ → ℝ), StrictMono c → ∀ (X : List (S.Obj × ℤ)) (b : ℕ → ℝ),
      IsChainT y₀ (c 0) w
        (strip (c (2 * w.length)) (c (2 * w.length + 1)) (endOf X w) (canon y₀) b)
        (chain y₀ c X w b) := by
  induction w with
  | nil =>
    intro c hc X b
    have := IsChainT.nil (y₀ := y₀) (strip (c 0) (c 1) X (canon y₀) b : Diagram S)
    rwa [strip_left (hc Nat.zero_lt_one)] at this
  | cons s w ih =>
    intro c hc X b
    exact IsChainT.cons (hc Nat.zero_lt_one) (hc (by norm_num : 1 < 2))
      (ih (fun i => c (i + 2)) (fun i j hij => hc (by omega)) s.tgt b)

/-- The sides, inputs and outputs of a chain with given abscissas. -/
theorem chain_frame {c : ℕ → ℝ} (hc : StrictMono c) {X Y : List (S.Obj × ℤ)}
    {w : List (Slab S.wordSig)} (hw : IsPath X w Y) {b : ℕ → ℝ}
    (hb : ∀ i j, i < j → j < Y.length → b j < b i) (y₀ : ℝ) :
    (chain y₀ c X w b).left = c 0 ∧ (chain y₀ c X w b).right = c (2 * w.length + 1) ∧
      (chain y₀ c X w b).ins = hts X (canon y₀) ∧ (chain y₀ c X w b).outs = hts Y b := by
  have hS : StripOK (c (2 * w.length)) (c (2 * w.length + 1)) Y.length (canon y₀) b :=
    ⟨hc (by omega), canon_decr y₀ _, hb⟩
  have h := (isChainT_chain y₀ w c hc X b).frame hw (by rw [isPath_endOf hw, strip_ins hS])
  rw [isPath_endOf hw, strip_right hS.1, strip_outs hS] at h
  exact h

/-- A chain whose last piece is a strip is a chain with given abscissas. -/
theorem IsChainT.exists_chain {w : List (Slab S.wordSig)} {T D : Diagram S}
    (h : IsChainT y₀ x₀ w T D) :
    ∀ {X Y : List (S.Obj × ℤ)} {x x₁ : ℝ} {b : ℕ → ℝ}, IsPath X w Y → x < x₁ →
      T = strip x x₁ Y (canon y₀) b →
      ∃ c : ℕ → ℝ, StrictMono c ∧ c 0 = x₀ ∧ c (2 * w.length + 1) = x₁ ∧
        D = chain y₀ c X w b := by
  induction h with
  | nil T =>
    intro X Y x x₁ b hw hx hT
    cases hw
    subst hT
    refine ⟨fun i => x + i * (x₁ - x), ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have : (i : ℝ) < j := by exact_mod_cast hij
      have : 0 < x₁ - x := by linarith
      simp only
      nlinarith
    · rw [strip_left hx]
      simp
    · simp
    · simp [chain]
  | @cons x₀ ξ x₁' s w T D h₀ h₁ h ih =>
    intro X Y x x₁ b hw hx hT
    obtain ⟨rfl, hw'⟩ := hw
    obtain ⟨c₁, hc₁, e0, e1, rfl⟩ := ih hw' hx hT
    refine ⟨fun i => match i with | 0 => x₀ | 1 => ξ | i + 2 => c₁ i, ?_, rfl, ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun i => ?_
      match i with
      | 0 => exact h₀
      | 1 => exact h₁.trans_eq e0.symm
      | i + 2 => exact hc₁ (Nat.lt_succ_self i)
    · exact e1
    · change _ = (cslab x₀ ξ (c₁ 0) y₀ s).comp (chain y₀ c₁ s.tgt w b)
      rw [e0]


/-- A chain depends continuously on its abscissas and on the heights of its outputs. -/
theorem isContFamily_chain {P : Type*} [TopologicalSpace P] (y₀ : ℝ)
    (w : List (Slab S.wordSig)) :
    ∀ {X Y : List (S.Obj × ℤ)}, IsPath X w Y → ∀ {c b : P → ℕ → ℝ},
      (∀ i, Continuous fun p => c p i) → (∀ i, Continuous fun p => b p i) →
      (∀ p, StrictMono (c p)) → (∀ p i j, i < j → j < Y.length → b p j < b p i) →
      IsContFamily fun p => chain y₀ (c p) X w (b p) := by
  induction w with
  | nil =>
    intro X Y hw c b hc hb hmono hdecr
    cases hw
    exact isContFamily_strip X (hc 0) (hc 1) (fun _ => continuous_const) hb
      fun p => ⟨hmono p Nat.zero_lt_one, canon_decr y₀ _, hdecr p⟩
  | cons s w ih =>
    intro X Y hw c b hc hb hmono hdecr
    obtain ⟨rfl, hw'⟩ := hw
    have hmono' : ∀ p, StrictMono fun i => c p (i + 2) := fun p i j hij => hmono p (by omega)
    have hfr := fun p => chain_frame (hmono' p) hw' (hdecr p) y₀
    have h01 := fun p => hmono p Nat.zero_lt_one
    have h12 := fun p => hmono p (by norm_num : 1 < 2)
    exact IsContFamily.comp'
      (isContFamily_tslab s.left (.gen s.gen) s.right (hc 0) (hc 1) (hc 2) continuous_const
        (fun _ => continuous_const) (fun _ => continuous_const)
        fun p => tslabOK_cslab (h01 p) (h12 p) y₀ s)
      (ih hw' (fun i => hc (i + 2)) hb hmono' hdecr)
      (fun p => by rw [(hfr p).1]; exact cslab_right (h01 p) (h12 p) y₀ s)
      (fun p => by rw [(hfr p).2.2.1]; exact cslab_outs (h01 p) (h12 p) y₀ s)

/-- Abscissas that move linearly between two strictly increasing sequences increase strictly at
every time. -/
theorem mix_strictMono {c c' : ℕ → ℝ} (hc : StrictMono c) (hc' : StrictMono c') (t : ℝ) :
    StrictMono (mix t c c') := by
  intro i j hij
  have e := lerp_pos (clamp01_nonneg t) (clamp01_le_one t) (sub_pos.2 (hc hij))
    (sub_pos.2 (hc' hij))
  simp only [mix]
  linarith

/-- Two chains of the same word move to one another. -/
theorem chain_moves {c c' : ℕ → ℝ} (hc : StrictMono c) (hc' : StrictMono c')
    {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)} (hw : IsPath X w Y) {b b' : ℕ → ℝ}
    (hb : ∀ i j, i < j → j < Y.length → b j < b i)
    (hb' : ∀ i j, i < j → j < Y.length → b' j < b' i) (y₀ : ℝ) :
    (chain y₀ c X w b).Moves (chain y₀ c' X w b') := by
  have hF := isContFamily_chain (P := ℝ) y₀ w hw (c := fun t => mix t c c')
    (b := fun t => mix t b b') (fun i => continuous_mix c c' i) (fun i => continuous_mix b b' i)
    (fun t => mix_strictMono hc hc' t) (fun t => mix_decr hb hb' t)
  have := hF.moves id continuous_id
  simpa using this

/-- The abscissas `i / (2 * n + 1)` of the standard diagram increase strictly. -/
theorem strictMono_std (n : ℕ) : StrictMono fun i : ℕ => (i : ℝ) / (2 * n + 1) := by
  intro i j hij
  have : (i : ℝ) < j := by exact_mod_cast hij
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  exact div_lt_div_of_pos_right this hn

/-- A chain whose last piece is a strip moves to the standard diagram of its word. -/
theorem IsChainT.moves_std {w : List (Slab S.wordSig)} {D : Diagram S}
    {X Y : List (S.Obj × ℤ)} {x x₁ : ℝ} {b : ℕ → ℝ}
    (h : IsChainT 0 x₀ w (strip x x₁ Y (canon 0) b) D) (hw : IsPath X w Y) (hx : x < x₁)
    (hb : ∀ i j, i < j → j < Y.length → b j < b i) : D.Moves (std X w) := by
  obtain ⟨c, hc, -, -, rfl⟩ := h.exists_chain hw hx rfl
  exact chain_moves hc (strictMono_std w.length) hw hb (canon_decr 0 _) 0

end Chain

end Diagram

end Autonomous
