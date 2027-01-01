/-
A zig-zag piece between horizontal wires.
-/
import Canon.Lemmas.Autonomous.NormalForm
import Canon.Lemmas.Autonomous.ZigZag

/-!
# A zig-zag piece between horizontal wires

`zzs x x₂ y₀ l w r p q` is the zig-zag piece of the wire `w`, which enters and leaves at the
standard height of index `l.length` below `y₀`, drawn between the horizontal wires `l` above it
and `r` below it, all at the standard heights.  While the two points `p` and `q` of the zig-zag
stay strictly between the neighbouring wires, the diagram moves with them; when `p` lies to the
left of `q` the wire does not turn back and the diagram is isotopic to a strip.  In particular a
zig-zag alone is planar isotopic to a straight wire.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

/-- The zig-zag piece of the wire `w` between the horizontal wires `l` above and `r` below. -/
noncomputable def zzs (x x₂ y₀ : ℝ) (l : List S.wordSig.Label) (w : S.wordSig.Label)
    (r : List S.wordSig.Label) (p q : ℝ × ℝ) : Diagram S :=
  (strip x x₂ l (canon y₀) (canon y₀)).stack
    ((zz x x₂ w (canon y₀ l.length) p q).stack
      (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
        fun i => canon y₀ (i + (l.length + 1))))

/-- The conditions on `zzs`: the zig-zag piece satisfies its conditions and its two points lie
less than one unit above or below the height of the wire, so strictly between the neighbouring
wires. -/
def ZZSOK (x x₂ y₀ : ℝ) (n : ℕ) (p q : ℝ × ℝ) : Prop :=
  ZZOK x x₂ (canon y₀ n) p q ∧ canon y₀ n - 1 < p.2 ∧ p.2 < canon y₀ n + 1 ∧
    canon y₀ n - 1 < q.2 ∧ q.2 < canon y₀ n + 1

variable {x x₂ y₀ : ℝ} {l : List S.wordSig.Label} {p q p' q' : ℝ × ℝ}

/-- The sides of `zzs` are in the right order. -/
theorem ZZSOK.left_lt_right {n : ℕ} (h : ZZSOK x x₂ y₀ n p q) : x < x₂ :=
  h.1.1.trans h.1.2.1

/-- The standard heights `n` places down decrease. -/
theorem canon_add_decr (y₀ : ℝ) (n m : ℕ) :
    ∀ i j, i < j → j < m → canon y₀ (j + n) < canon y₀ (i + n) :=
  fun i j hij _ => canon_decr y₀ (j + n + 1) (i + n) (j + n) (by omega) (by omega)

/-- The horizontal wires above the zig-zag piece of `zzs` form a strip. -/
theorem ZZSOK.stripOK_upper {n : ℕ} (h : ZZSOK x x₂ y₀ n p q) (m : ℕ) :
    StripOK x x₂ m (canon y₀) (canon y₀) :=
  ⟨h.left_lt_right, canon_decr y₀ m, canon_decr y₀ m⟩

/-- The horizontal wires below the zig-zag piece of `zzs` form a strip. -/
theorem ZZSOK.stripOK_lower {n : ℕ} (h : ZZSOK x x₂ y₀ n p q) (m : ℕ) :
    StripOK x x₂ m (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)) :=
  ⟨h.left_lt_right, canon_add_decr y₀ (n + 1) m, canon_add_decr y₀ (n + 1) m⟩

/-- The end points of the edges of a zig-zag piece: the input, the two points and the output. -/
theorem zz_endsAt_cases {x₀ x₁ h : ℝ} (hz : ZZOK x₀ x₁ h p q) (w : S.Obj × ℤ)
    {e : Edge S.Obj} (he : e ∈ (zz x₀ x₁ w h p q : Diagram S).edges) {v : ℝ × ℝ}
    (hv : e.EndsAt v) : v = (x₀, h) ∨ v = p ∨ v = q ∨ v = (x₁, h) := by
  rw [zz_edges hz] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rcases (mkEdge_endsAt_iff _ _ _).1 hv with hv | hv
    · exact Or.inl hv.symm
    · exact Or.inr (Or.inl hv.symm)
  · rcases (zzMid_endsAt _ _ _ _).1 hv with hv | hv
    · exact Or.inr (Or.inl hv.symm)
    · exact Or.inr (Or.inr (Or.inl hv.symm))
  · rcases (mkEdge_endsAt_iff _ _ _).1 hv with hv | hv
    · exact Or.inr (Or.inr (Or.inl hv.symm))
    · exact Or.inr (Or.inr (Or.inr hv.symm))

/-- The heights of the end points of the edges of the zig-zag piece of `zzs` lie less than one
unit above or below the height of the wire. -/
theorem ZZSOK.zz_endsAt_snd {n : ℕ} (h : ZZSOK x x₂ y₀ n p q) (w : S.Obj × ℤ)
    {e : Edge S.Obj} (he : e ∈ (zz x x₂ w (canon y₀ n) p q : Diagram S).edges) {v : ℝ × ℝ}
    (hv : e.EndsAt v) : canon y₀ n - 1 < v.2 ∧ v.2 < canon y₀ n + 1 := by
  rcases zz_endsAt_cases h.1 w he hv with rfl | rfl | rfl | rfl
  · exact ⟨by simp, by simp⟩
  · exact ⟨h.2.1, h.2.2.1⟩
  · exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · exact ⟨by simp, by simp⟩

/-- In `zzs` the zig-zag piece and the strip below it are separated by a line. -/
theorem ZZSOK.exists_separated_lower {n : ℕ} (h : ZZSOK x x₂ y₀ n p q) (w : S.Obj × ℤ)
    (r : List (S.Obj × ℤ)) :
    ∃ α β : ℝ, Separated (zz x x₂ w (canon y₀ n) p q : Diagram S)
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1))) α β := by
  have hW := h.stripOK_lower r.length
  refine exists_separated_of_lt_of_le (α := 0) (β := canon y₀ n - 1) (fun e he v hv => ?_)
    (fun bx hbx => ?_) (fun e he v hv => ?_) (fun bx hbx => ?_)
  · have := (h.zz_endsAt_snd w he hv).1
    linarith
  · rw [zz_boxes h.1] at hbx
    exact absurd hbx List.not_mem_nil
  · have key : ∀ i : ℕ, canon y₀ (i + (n + 1)) ≤ 0 * v.1 + (canon y₀ n - 1) := by
      intro i
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      simp only [canon]
      push_cast
      linarith
    obtain ⟨i, -, rfl | rfl⟩ := strip_endsAt hW he hv
    · exact key i
    · exact key i
  · rw [strip_boxes] at hbx
    exact absurd hbx List.not_mem_nil

/-- The sides, edges, boxes, inputs and outputs of the zig-zag piece of `zzs` stacked on the
strip below it. -/
theorem ZZSOK.lower_data {n : ℕ} (h : ZZSOK x x₂ y₀ n p q) (w : S.Obj × ℤ)
    (r : List (S.Obj × ℤ)) :
    ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)))).left =
        x ∧
    ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)))).right =
        x₂ ∧
    ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)))).edges =
        [mkEdge w (x, canon y₀ n) p, zzMid w p q, mkEdge w q (x₂, canon y₀ n)] ++
          wires x x₂ r (fun i => canon y₀ (i + (n + 1))) (fun i => canon y₀ (i + (n + 1))) ∧
    ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)))).boxes =
        [] ∧
    ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)))).ins =
        (canon y₀ n, w) :: hts r (fun i => canon y₀ (i + (n + 1))) ∧
    ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
      (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1)))).outs =
        (canon y₀ n, w) :: hts r (fun i => canon y₀ (i + (n + 1))) := by
  have hW := h.stripOK_lower r.length
  have hlt := h.left_lt_right
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := stack_data ((zz_left h.1).trans (strip_left hlt).symm)
    ((zz_right h.1).trans (strip_right hlt).symm) (h.exists_separated_lower w r)
  rw [d1, d2, d3, d4, d5, d6, strip_edges hW, strip_boxes, strip_ins hW, strip_outs hW,
    zz_left h.1, zz_right h.1, zz_edges h.1, zz_boxes h.1, zz_ins h.1, zz_outs h.1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In `zzs` the strip above the zig-zag piece and the rest of the diagram are separated by a
line. -/
theorem ZZSOK.exists_separated_upper {n : ℕ} (h : ZZSOK x x₂ y₀ n p q)
    (l : List (S.Obj × ℤ)) (hl : l.length = n) (w : S.Obj × ℤ) (r : List (S.Obj × ℤ)) :
    ∃ α β : ℝ, Separated (strip x x₂ l (canon y₀) (canon y₀))
      ((zz x x₂ w (canon y₀ n) p q : Diagram S).stack
        (strip x x₂ r (fun i => canon y₀ (i + (n + 1))) fun i => canon y₀ (i + (n + 1))))
      α β := by
  have hU := h.stripOK_upper (x := x) (x₂ := x₂) l.length
  have hW := h.stripOK_lower r.length
  obtain ⟨-, -, c3, c4, -, -⟩ := h.lower_data w r
  refine exists_separated_of_le_of_lt (α := 0) (β := canon y₀ n + 1) (fun e he v hv => ?_)
    (fun bx hbx => ?_) (fun e he v hv => ?_) (fun bx hbx => ?_)
  · have key : ∀ i : ℕ, i < l.length → 0 * v.1 + (canon y₀ n + 1) ≤ canon y₀ i := by
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hl ▸ hi : i < n)
      simp only [canon]
      linarith
    obtain ⟨i, hi, rfl | rfl⟩ := strip_endsAt hU he hv
    · exact key i hi
    · exact key i hi
  · rw [strip_boxes] at hbx
    exact absurd hbx List.not_mem_nil
  · rw [c3] at he
    rcases List.mem_append.1 he with he | he
    · have := (h.zz_endsAt_snd w (by rw [zz_edges h.1]; exact he) hv).2
      linarith
    · have key : ∀ i : ℕ, canon y₀ (i + (n + 1)) < 0 * v.1 + (canon y₀ n + 1) := by
        intro i
        have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        simp only [canon]
        push_cast
        linarith
      obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
      rcases (mkEdge_endsAt_iff _ _ _).1 hv with rfl | rfl
      · exact key i
      · exact key i
  · rw [c4] at hbx
    exact absurd hbx List.not_mem_nil

/-- The sides, edges, boxes, inputs and outputs of `zzs`. -/
theorem ZZSOK.data {l : List (S.Obj × ℤ)} (h : ZZSOK x x₂ y₀ l.length p q) (w : S.Obj × ℤ)
    (r : List (S.Obj × ℤ)) :
    (zzs x x₂ y₀ l w r p q).left = x ∧ (zzs x x₂ y₀ l w r p q).right = x₂ ∧
    (zzs x x₂ y₀ l w r p q).edges =
      wires x x₂ l (canon y₀) (canon y₀) ++
        ([mkEdge w (x, canon y₀ l.length) p, zzMid w p q, mkEdge w q (x₂, canon y₀ l.length)] ++
          wires x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
            fun i => canon y₀ (i + (l.length + 1))) ∧
    (zzs x x₂ y₀ l w r p q).boxes = [] ∧
    (zzs x x₂ y₀ l w r p q).ins = hts (l ++ w :: r) (canon y₀) ∧
    (zzs x x₂ y₀ l w r p q).outs = hts (l ++ w :: r) (canon y₀) := by
  have hU := h.stripOK_upper (x := x) (x₂ := x₂) l.length
  have hlt := h.left_lt_right
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h.lower_data w r
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := stack_data ((strip_left hlt).trans c1.symm)
    ((strip_right hlt).trans c2.symm) (h.exists_separated_upper l rfl w r)
  have e : hts (l ++ w :: r) (canon y₀) =
      hts l (canon y₀) ++
        (canon y₀ l.length, w) :: hts r fun i => canon y₀ (i + (l.length + 1)) := by
    rw [hts_append]
    refine congrArg (hts l (canon y₀) ++ ·) ?_
    show (canon y₀ (0 + l.length), w) :: hts r (fun i => canon y₀ (i + 1 + l.length)) = _
    rw [Nat.zero_add]
    refine congrArg ((canon y₀ l.length, w) :: ·) (hts_eq_hts_iff.2 fun i _ => ?_)
    show canon y₀ (i + 1 + l.length) = canon y₀ (i + (l.length + 1))
    congr 1
    omega
  have hz : zzs x x₂ y₀ l w r p q = (strip x x₂ l (canon y₀) (canon y₀) : Diagram S).stack
      ((zz x x₂ w (canon y₀ l.length) p q).stack
        (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
          fun i => canon y₀ (i + (l.length + 1)))) := rfl
  rw [hz, d1, d2, d3, d4, d5, d6, c3, c4, c5, c6, strip_edges hU, strip_boxes, strip_ins hU,
    strip_outs hU, strip_left hlt, strip_right hlt, e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The sides, inputs and outputs of `zzs`. -/
theorem zzs_frame (h : ZZSOK x x₂ y₀ l.length p q) (w : S.wordSig.Label)
    (r : List S.wordSig.Label) :
    (zzs x x₂ y₀ l w r p q).left = x ∧ (zzs x x₂ y₀ l w r p q).right = x₂ ∧
      (zzs x x₂ y₀ l w r p q).ins = hts (l ++ w :: r) (canon y₀) ∧
      (zzs x x₂ y₀ l w r p q).outs = hts (l ++ w :: r) (canon y₀) :=
  ⟨(h.data w r).1, (h.data w r).2.1, (h.data w r).2.2.2.2.1, (h.data w r).2.2.2.2.2⟩

/-- A convex combination of two numbers above a bound lies above the bound. -/
theorem lt_lerp {t c u u' : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : c < u) (h' : c < u') :
    c < (1 - t) * u + t * u' := by
  have := lerp_lt_lerp ht₀ ht₁ h h'
  linarith

/-- A convex combination of two numbers below a bound lies below the bound. -/
theorem lerp_lt {t c u u' : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : u < c) (h' : u' < c) :
    (1 - t) * u + t * u' < c := by
  have := lerp_lt_lerp ht₀ ht₁ h h'
  linarith

/-- The conditions on `zzs` are convex in the two points of the zig-zag, once the side of the
first point is fixed. -/
theorem ZZSOK.lerp {n : ℕ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : ZZSOK x x₂ y₀ n p q)
    (h' : ZZSOK x x₂ y₀ n p' q') (hside : p.2 < canon y₀ n ↔ p'.2 < canon y₀ n) :
    ZZSOK x x₂ y₀ n ((1 - t) * p.1 + t * p'.1, (1 - t) * p.2 + t * p'.2)
      ((1 - t) * q.1 + t * q'.1, (1 - t) * q.2 + t * q'.2) := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7, a8, a9⟩ := h
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7, b8, b9⟩ := h'
  refine ⟨⟨lt_lerp ht₀ ht₁ a1 b1, lerp_lt ht₀ ht₁ a2 b2, lt_lerp ht₀ ht₁ a3 b3,
    lerp_lt ht₀ ht₁ a4 b4, ?_⟩, lt_lerp ht₀ ht₁ a6 b6, lerp_lt ht₀ ht₁ a7 b7,
    lt_lerp ht₀ ht₁ a8 b8, lerp_lt ht₀ ht₁ a9 b9⟩
  by_cases hp : p.2 < canon y₀ n
  · have hp' := hside.1 hp
    have hq : canon y₀ n < q.2 := by
      rcases a5 with a5 | a5
      · exact a5.2
      · exact absurd (a5.2.trans hp) (lt_irrefl _)
    have hq' : canon y₀ n < q'.2 := by
      rcases b5 with b5 | b5
      · exact b5.2
      · exact absurd (b5.2.trans hp') (lt_irrefl _)
    exact Or.inl ⟨lerp_lt ht₀ ht₁ hp hp', lt_lerp ht₀ ht₁ hq hq'⟩
  · have hp' : ¬ p'.2 < canon y₀ n := fun hh => hp (hside.2 hh)
    have hq : q.2 < canon y₀ n ∧ canon y₀ n < p.2 := by
      rcases a5 with a5 | a5
      · exact absurd a5.1 hp
      · exact a5
    have hq' : q'.2 < canon y₀ n ∧ canon y₀ n < p'.2 := by
      rcases b5 with b5 | b5
      · exact absurd b5.1 hp'
      · exact b5
    exact Or.inr ⟨lerp_lt ht₀ ht₁ hq.1 hq'.1, lt_lerp ht₀ ht₁ hq.2 hq'.2⟩

/-- The two points of the zig-zag may be moved, the first staying on its side of the height of
the wire; the sides of the diagram are kept fixed. -/
theorem zzs_movesRel (h : ZZSOK x x₂ y₀ l.length p q) (h' : ZZSOK x x₂ y₀ l.length p' q')
    (hside : p.2 < canon y₀ l.length ↔ p'.2 < canon y₀ l.length) (w : S.wordSig.Label)
    (r : List S.wordSig.Label) :
    (zzs x x₂ y₀ l w r p q).MovesRel (zzs x x₂ y₀ l w r p' q') := by
  have hlt := h.left_lt_right
  have hOK : ∀ t : ℝ, ZZSOK x x₂ y₀ l.length
      ((1 - clamp01 t) * p.1 + clamp01 t * p'.1, (1 - clamp01 t) * p.2 + clamp01 t * p'.2)
      ((1 - clamp01 t) * q.1 + clamp01 t * q'.1, (1 - clamp01 t) * q.2 + clamp01 t * q'.2) :=
    fun t => h.lerp (clamp01_nonneg t) (clamp01_le_one t) h' hside
  have hc := continuous_clamp01
  have hP : Continuous fun t : ℝ =>
      ((1 - clamp01 t) * p.1 + clamp01 t * p'.1, (1 - clamp01 t) * p.2 + clamp01 t * p'.2) := by
    fun_prop
  have hQ : Continuous fun t : ℝ =>
      ((1 - clamp01 t) * q.1 + clamp01 t * q'.1, (1 - clamp01 t) * q.2 + clamp01 t * q'.2) := by
    fun_prop
  have hZ : IsContFamily fun t : ℝ => (zz x x₂ w (canon y₀ l.length)
      ((1 - clamp01 t) * p.1 + clamp01 t * p'.1, (1 - clamp01 t) * p.2 + clamp01 t * p'.2)
      ((1 - clamp01 t) * q.1 + clamp01 t * q'.1, (1 - clamp01 t) * q.2 + clamp01 t * q'.2) :
        Diagram S) :=
    isContFamily_zz w continuous_const continuous_const continuous_const hP hQ fun t => (hOK t).1
  have hZW := hZ.stack
    (IsContFamily.const (strip x x₂ r (fun i => canon y₀ (i + (l.length + 1)))
      fun i => canon y₀ (i + (l.length + 1)) : Diagram S))
    (fun t => (zz_left (hOK t).1).trans (strip_left hlt).symm)
    (fun t => (zz_right (hOK t).1).trans (strip_right hlt).symm)
    fun t => (hOK t).exists_separated_lower w r
  have hF := (IsContFamily.const (strip x x₂ l (canon y₀) (canon y₀) : Diagram S)).stack hZW
    (fun t => (strip_left hlt).trans ((hOK t).lower_data w r).1.symm)
    (fun t => (strip_right hlt).trans ((hOK t).lower_data w r).2.1.symm)
    fun t => (hOK t).exists_separated_upper l rfl w r
  have hfr := fun t : ℝ => zzs_frame (hOK t) w r
  have key := movesRel_of_isContFamily (F := fun t : ℝ => zzs x x₂ y₀ l w r
      ((1 - clamp01 t) * p.1 + clamp01 t * p'.1, (1 - clamp01 t) * p.2 + clamp01 t * p'.2)
      ((1 - clamp01 t) * q.1 + clamp01 t * q'.1, (1 - clamp01 t) * q.2 + clamp01 t * q'.2)) hF
    fun t => ⟨(hfr t).1.trans (hfr 0).1.symm, (hfr t).2.1.trans (hfr 0).2.1.symm,
      (hfr t).2.2.1.trans (hfr 0).2.2.1.symm, (hfr t).2.2.2.trans (hfr 0).2.2.2.symm⟩
  simpa using key

/-- An interior end point of an edge of `zzs` is one of the two points of the zig-zag, and the
edge is one of the three edges of the zig-zag. -/
theorem ZZSOK.eq_of_endsAt {l : List (S.Obj × ℤ)} (h : ZZSOK x x₂ y₀ l.length p q)
    (w : S.Obj × ℤ) (r : List (S.Obj × ℤ)) {e : Edge S.Obj}
    (he : e ∈ (zzs x x₂ y₀ l w r p q).edges) {v : ℝ × ℝ} (hv : e.EndsAt v) (h₁ : x < v.1)
    (h₂ : v.1 < x₂) :
    (v = p ∨ v = q) ∧
      e ∈ [mkEdge w (x, canon y₀ l.length) p, zzMid w p q, mkEdge w q (x₂, canon y₀ l.length)] := by
  rw [(h.data w r).2.2.1] at he
  have hwire : ∀ (X : List (S.Obj × ℤ)) (a b : ℕ → ℝ), e ∈ wires x x₂ X a b → False := by
    intro X a b he'
    obtain ⟨i, hi, rfl⟩ := mem_wires.1 he'
    rcases (mkEdge_endsAt_iff _ _ _).1 hv with rfl | rfl
    · exact lt_irrefl _ h₁
    · exact lt_irrefl _ h₂
  rcases List.mem_append.1 he with he | he
  · exact (hwire _ _ _ he).elim
  rcases List.mem_append.1 he with he | he
  · refine ⟨?_, he⟩
    rcases zz_endsAt_cases h.1 w (by rw [zz_edges h.1]; exact he) hv with rfl | hv' | hv' | rfl
    · exact absurd h₁ (lt_irrefl _)
    · exact Or.inl hv'
    · exact Or.inr hv'
    · exact absurd h₂ (lt_irrefl _)
  · exact (hwire _ _ _ he).elim

/-- When the first point lies to the left of the second one, the wire does not turn back and
the diagram is isotopic, with its sides kept fixed, to a strip of horizontal wires. -/
theorem zzs_isoRel_strip (h : ZZSOK x x₂ y₀ l.length p q) (hpq : p.1 < q.1)
    (w : S.wordSig.Label) (r : List S.wordSig.Label) :
    (zzs x x₂ y₀ l w r p q).IsoRel (strip x x₂ (l ++ w :: r) (canon y₀) (canon y₀)) := by
  revert l w r
  intro (l : List (S.Obj × ℤ)) h (w : S.Obj × ℤ) (r : List (S.Obj × ℤ))
  obtain ⟨d1, d2, -, d4, d5, d6⟩ := h.data w r
  have hdom : (zzs x x₂ y₀ l w r p q).dom = l ++ w :: r := by
    show (zzs x x₂ y₀ l w r p q).ins.map Prod.snd = _
    rw [d5, hts_map_snd]
  have hg : (zzs x x₂ y₀ l w r p q).IsGeneric := by
    have hv : ∀ v ∈ (zzs x x₂ y₀ l w r p q).vertices, v = p ∨ v = q := by
      rintro v ⟨hv₁, hv₂, ⟨e, he, hev⟩ | hb⟩
      · rw [d1] at hv₁
        rw [d2] at hv₂
        exact (h.eq_of_endsAt w r he hev hv₁ hv₂).1
      · rw [d4] at hb
        exact absurd hb List.not_mem_nil
    intro v hv₁ v' hv₂ hvv
    rcases hv v hv₁ with rfl | rfl <;> rcases hv v' hv₂ with rfl | rfl
    · rfl
    · exact absurd hvv hpq.ne
    · exact absurd hvv hpq.ne'
    · rfl
  have hnum : ∀ e ∈ [mkEdge w (x, canon y₀ l.length) p, zzMid w p q,
      mkEdge w q (x₂, canon y₀ l.length)], e.num = w.2 := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact mkEdge_num _ _ _
    · rw [zzMid_num, if_neg (not_or.2 ⟨not_lt.2 hpq.le, fun hh => hpq.ne' hh.1⟩)]
    · exact mkEdge_num _ _ _
  have ht : ∀ v, ¬ (zzs x x₂ y₀ l w r p q).IsTurn v := by
    rintro v ⟨-, e, he, e', he', h1, h2, hne⟩
    have hj := (zzs x x₂ y₀ l w r p q).joint_mem e he e' he' (h1.trans h2.symm)
    rw [d1, d2] at hj
    have m1 := (h.eq_of_endsAt w r he (Or.inr rfl : e.EndsAt e.tgt) hj.1 hj.2).2
    have hj' : x < e'.src.1 ∧ e'.src.1 < x₂ := by
      rw [h2, ← h1]
      exact hj
    have m2 := (h.eq_of_endsAt w r he' (Or.inl rfl : e'.EndsAt e'.src) hj'.1 hj'.2).2
    exact hne ((hnum e m1).trans (hnum e' m2).symm)
  have key := isoRel_strip_of_no_turn (zzs x x₂ y₀ l w r p q) hg d4 ht (a := canon y₀)
    (b := canon y₀) (by rw [hdom, d5]) (by rw [hdom, d6])
  rwa [d1, d2, hdom] at key

/-- A zig-zag alone is pulled straight.  Between the sides `x = 0` and `x = 1`, let the point
`p` lie above the height `0` and the point `q` below it, both less than one unit away from it,
with `q` to the left of `p`.  The wire `(a, 0)` through `(0, 0)`, `p`, `q` and `(1, 0)` turns
clockwise at `p` and counterclockwise at `q`, and its middle edge runs to the left with the
winding number `-1`.  This diagram is planar isotopic to every diagram that consists of the
straight wire `(a, 0)` from `(0, 0)` to `(1, 0)`. -/
theorem exists_planarIsotopic_zag (a : S.Obj) {p q : ℝ × ℝ} (hq₀ : 0 < q.1) (hqp : q.1 < p.1)
    (hp₁ : p.1 < 1) (hp : 0 < p.2) (hp' : p.2 < 1) (hq : q.2 < 0) (hq' : -1 < q.2) :
    ∃ Z : Diagram S, Z.left = 0 ∧ Z.right = 1 ∧
      Z.edges = [((0, 0), p, a, 0), (p, q, a, -1), (q, (1, 0), a, 0)] ∧ Z.boxes = [] ∧
      Z.ins = [(0, a, 0)] ∧ Z.outs = [(0, a, 0)] ∧
      ∀ W : Diagram S, W.left = 0 → W.right = 1 → W.edges = [((0, 0), (1, 0), a, 0)] →
        W.boxes = [] → W.ins = [(0, a, 0)] → W.outs = [(0, a, 0)] → Z.PlanarIsotopic W := by
  have hc : canon 1 0 = 0 := by simp [canon]
  have hc' : canon 1 (([] : List (S.Obj × ℤ)).length) = 0 := hc
  have he : ∀ u v : ℝ × ℝ, mkEdge ((a, 0) : S.Obj × ℤ) u v = (u, v, a, 0) := fun u v => by
    simp [mkEdge]
  have hm : zzMid ((a, 0) : S.Obj × ℤ) p q = (p, q, a, -1) := by
    have h1 : ¬ p.2 < q.2 := not_lt.2 (hq.trans hp).le
    rw [zzMid, if_pos (Or.inl hqp), if_neg h1]
    simp [mkEdge]
  have hh : hts ([(a, 0)] : List (S.Obj × ℤ)) (canon 1) = [(0, a, 0)] := by
    rw [hts, hc]
    rfl
  have h : ZZSOK 0 1 1 ([] : List (S.Obj × ℤ)).length p q := by
    refine ⟨⟨hq₀.trans hqp, hp₁, hq₀, hqp.trans hp₁, Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩ <;>
      rw [hc'] <;> linarith
  have h' : ZZSOK 0 1 1 ([] : List (S.Obj × ℤ)).length ((1 / 4, 1 / 2) : ℝ × ℝ)
      ((3 / 4, -1 / 2) : ℝ × ℝ) := by
    refine ⟨⟨?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩ <;> (try rw [hc']) <;> norm_num
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.data (S := S) (a, 0) []
  refine ⟨zzs 0 1 1 [] (a, 0) [] p q, d1, d2, d3.trans ?_, d4, d5.trans hh, d6.trans hh, ?_⟩
  · show [] ++ ([mkEdge ((a, 0) : S.Obj × ℤ) (0, canon 1 0) p, zzMid (a, 0) p q,
      mkEdge (a, 0) q (1, canon 1 0)] ++ []) = _
    rw [hc, hm, he, he]
    rfl
  · intro W w1 w2 w3 w4 w5 w6
    -- the two points are moved until the first lies to the left of the second
    have m1 := (zzs_movesRel h h' (by
      change p.2 < canon 1 0 ↔ ((1 / 4, 1 / 2) : ℝ × ℝ).2 < canon 1 0
      rw [hc]
      constructor
      · intro hh
        exact absurd hh (not_lt.2 hp.le)
      · intro hh
        norm_num at hh) (a, 0) []).isoRel
    -- then the wire does not turn back
    have m2 := zzs_isoRel_strip h' (by norm_num) (a, 0) []
    have hS : StripOK 0 1 ([(a, 0)] : List (S.Obj × ℤ)).length (canon 1) (canon 1) :=
      ⟨zero_lt_one, canon_decr 1 _, canon_decr 1 _⟩
    have m3 : (strip 0 1 ([] ++ (a, 0) :: []) (canon 1) (canon 1) : Diagram S).SamePicture W := by
      refine SamePicture.of_mem_iff ((strip_left zero_lt_one).trans w1.symm)
        ((strip_right zero_lt_one).trans w2.symm) ((strip_ins hS).trans (hh.trans w5.symm))
        ((strip_outs hS).trans (hh.trans w6.symm)) (fun b => ?_) (fun e => ?_)
      · rw [strip_boxes, w4]
      · have h3 : (strip 0 1 ([] ++ (a, 0) :: []) (canon 1) (canon 1) : Diagram S).edges =
            [mkEdge ((a, 0) : S.Obj × ℤ) (0, canon 1 0) (1, canon 1 0)] := strip_edges hS
        rw [h3, w3, hc, he]
    exact (IsoRel.trans (IsoRel.trans m1 m2) m3.isoRel).planarIsotopic

end Diagram

end Autonomous
