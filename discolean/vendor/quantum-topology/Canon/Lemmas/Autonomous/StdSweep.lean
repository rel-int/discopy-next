/-
The sweep of a standard diagram.
-/
import Canon.Lemmas.Autonomous.Chain
import Canon.Lemmas.Autonomous.Sweep.Comp

/-!
# The sweep of a standard diagram

The sweep of the standard diagram of a word of slabs is that word: a strip has the empty
sweep, a slab with a generator at its node has the one slab of that generator, and the sweep of
a chain is the concatenation of the sweeps of its slabs.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

open WordCat

/-- A strip has the empty sweep. -/
theorem strip_sweep {x₀ x₁ : ℝ} {X : List (S.Obj × ℤ)} {a b : ℕ → ℝ}
    (h : StripOK x₀ x₁ X.length a b) : (strip x₀ x₁ X a b : Diagram S).sweep = [] :=
  sweep_eq_nil _ strip_boxes (strip_not_isTurn h)

/-- A straight edge between the two sides passes above a point between the sides exactly when
the point lies below its line. -/
theorem passesAbove_mkEdge_iff {x₀ ξ x₁ : ℝ} (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (w : S.Obj × ℤ)
    (a b η : ℝ) :
    (mkEdge w (x₀, a) (x₁, b)).PassesAbove 0 (ξ, η) ↔
      η * (x₁ - x₀) < a * (x₁ - ξ) + b * (ξ - x₀) := by
  have hb₀ : Before 0 (x₀, a) (ξ, η) := before_zero.2 (Or.inl h₀)
  have hb₁ : Before 0 (ξ, η) (x₁, b) := before_zero.2 (Or.inl h₁)
  have hc : cross ((x₁, b) - (x₀, a)) ((ξ, η) - (x₀, a)) < 0 ↔
      η * (x₁ - x₀) < a * (x₁ - ξ) + b * (ξ - x₀) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro h <;> linarith
  by_cases hw : Even w.2
  · rw [Edge.PassesAbove, mkEdge_src_of_even _ _ _ hw, mkEdge_tgt_of_even _ _ _ hw]
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h, -, -⟩)
      · exact hc.1 h
      · exact absurd h hb₁.asymm
    · exact fun h => Or.inl ⟨hb₀, hb₁, hc.2 h⟩
  · rw [Edge.PassesAbove, mkEdge_src_of_not_even _ _ _ hw, mkEdge_tgt_of_not_even _ _ _ hw]
    constructor
    · rintro (⟨h, -, -⟩ | ⟨-, -, h⟩)
      · exact absurd h hb₁.asymm
      · exact hc.1 h
    · exact fun h => Or.inr ⟨hb₀, hb₁, hc.2 h⟩

/-- An edge does not pass above its end points. -/
theorem not_passesAbove_of_endsAt {e : Edge S.Obj} {p : ℝ × ℝ} (h : e.EndsAt p) :
    ¬ e.PassesAbove 0 p := by
  rcases h with h | h
  · rw [← h]
    rintro (⟨h, -, -⟩ | ⟨-, h, -⟩) <;> exact Before.irrefl 0 _ h
  · rw [← h]
    rintro (⟨-, h, -⟩ | ⟨h, -, -⟩) <;> exact Before.irrefl 0 _ h

open Classical in
/-- In a slab, the edges that pass above the node are the wires above it. -/
theorem tslab_above {x₀ ξ x₁ : ℝ} {l : List (S.Obj × ℤ)} {k : Kind S} {r : List (S.Obj × ℤ)}
    {a b : ℕ → ℝ} {η : ℝ} (h : TSlabOK x₀ ξ x₁ l k r a b η) :
    (tslab x₀ ξ x₁ l k r a b η).above (ξ, η) = l.length := by
  have h1 : (wires x₀ x₁ l a b).countP (fun e => decide (e.PassesAbove 0 (ξ, η))) =
      (wires x₀ x₁ l a b).length := by
    refine List.countP_eq_length.2 fun e he => ?_
    obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
    simpa using (passesAbove_mkEdge_iff h.1 h.2.1 _ _ _ _).2 (h.2.2.2.2.1 i hi)
  have h2 : (nodeEdges x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
      (legs k.cod fun i => b (i + l.length))).countP
        (fun e => decide (e.PassesAbove 0 (ξ, η))) = 0 := by
    refine List.countP_eq_zero.2 fun e he => ?_
    simpa using not_passesAbove_of_endsAt (endsAt_node_of_mem_nodeEdges he)
  have h3 : (wires x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
      fun i => b (i + (l.length + k.cod.length))).countP
        (fun e => decide (e.PassesAbove 0 (ξ, η))) = 0 := by
    refine List.countP_eq_zero.2 fun e he => ?_
    obtain ⟨i, hi, rfl⟩ := mem_wires.1 he
    have := h.2.2.2.2.2 i hi
    simpa using fun hP => absurd ((passesAbove_mkEdge_iff h.1 h.2.1 _ _ _ _).1 hP)
      (not_lt.2 this.le)
  have hlen : (wires x₀ x₁ l a b).length = l.length := by
    clear h h1 h2 h3
    induction l generalizing a b with
    | nil => rfl
    | cons w l ih => simp [wires, ih]
  unfold above Autonomous.above
  rw [tslab_edges h, List.countP_append, List.countP_append, h1, h2, h3, hlen]
  rfl

/-- The generator at the node of a slab. -/
theorem tslab_genAt {x₀ ξ x₁ : ℝ} {l : List (S.Obj × ℤ)} {g : Gen S.wordSig}
    {r : List (S.Obj × ℤ)} {a b : ℕ → ℝ} {η : ℝ} (h : TSlabOK x₀ ξ x₁ l (.gen g) r a b η) :
    (tslab x₀ ξ x₁ l (.gen g) r a b η).genAt (ξ, η) = some g := by
  have hnode : ∀ e, e ∈ nodeEdges x₀ x₁ (ξ, η) (legs (Kind.gen g).dom fun i => a (i + l.length))
      (legs (Kind.gen g).cod fun i => b (i + l.length)) →
      e ∈ (tslab x₀ ξ x₁ l (.gen g) r a b η).edges := by
    intro e he
    rw [tslab_edges h]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  cases g with
  | box f =>
    have hb : ((ξ, η), f) ∈ (tslab x₀ ξ x₁ l (.gen (.box f)) r a b η).boxes := by
      rw [tslab_boxes h]
      exact List.mem_singleton_self _
    exact genAt_box _ hb
  | cup x' =>
    obtain ⟨x, rfl⟩ : ∃ x : S.Obj × ℤ, x = x' := ⟨x', rfl⟩
    have hp : (ξ, η) ∉ (tslab x₀ ξ x₁ l (.gen (.cup x)) r a b η).boxes.map Prod.fst := by
      rw [tslab_boxes h]
      simp [Kind.boxes]
    have h1 : mkEdge x (ξ, η) (x₁, b (0 + l.length)) ∈
        (tslab x₀ ξ x₁ l (.gen (.cup x)) r a b η).edges :=
      hnode _ (by simp [nodeEdges, Kind.dom, Kind.cod, Gen.dom, Gen.cod, legs])
    have h2 : mkEdge (α := S.Obj) (x.1, x.2 + 1) (ξ, η) (x₁, b (1 + l.length)) ∈
        (tslab x₀ ξ x₁ l (.gen (.cup x)) r a b η).edges :=
      hnode _ (by
        simp only [nodeEdges, Kind.dom, Kind.cod, Gen.dom, Gen.cod, legs, List.map_nil,
          List.map_cons, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr rfl)
    by_cases hx : Even x.2
    · have hx' : ¬ Even (x.2 + 1) := by
        rw [Int.even_add_one]
        exact not_not.2 hx
      rw [genAt_of_mem_edges _ hp h2 h1 (mkEdge_tgt_of_not_even (α := S.Obj) (x.1, x.2 + 1) _ _ hx')
        (mkEdge_src_of_even x _ _ hx)]
      simp only [mkEdge_num, mkEdge_obj]
      rw [if_neg (by omega), if_neg hx', min_eq_right (by omega)]
    · have hx' : Even (x.2 + 1) := by
        rw [Int.even_add_one]
        exact hx
      rw [genAt_of_mem_edges _ hp h1 h2 (mkEdge_tgt_of_not_even x _ _ hx)
        (mkEdge_src_of_even (α := S.Obj) (x.1, x.2 + 1) _ _ hx')]
      simp only [mkEdge_num, mkEdge_obj]
      rw [if_neg (by omega), if_neg hx, min_eq_left (by omega)]
  | cap x' =>
    obtain ⟨x, rfl⟩ : ∃ x : S.Obj × ℤ, x = x' := ⟨x', rfl⟩
    have hp : (ξ, η) ∉ (tslab x₀ ξ x₁ l (.gen (.cap x)) r a b η).boxes.map Prod.fst := by
      rw [tslab_boxes h]
      simp [Kind.boxes]
    have h1 : mkEdge (α := S.Obj) (x.1, x.2 + 1) (x₀, a (0 + l.length)) (ξ, η) ∈
        (tslab x₀ ξ x₁ l (.gen (.cap x)) r a b η).edges :=
      hnode _ (by
        simp only [nodeEdges, Kind.dom, Kind.cod, Gen.dom, Gen.cod, legs, List.map_nil,
          List.map_cons, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl rfl)
    have h2 : mkEdge x (x₀, a (1 + l.length)) (ξ, η) ∈
        (tslab x₀ ξ x₁ l (.gen (.cap x)) r a b η).edges :=
      hnode _ (by
        simp only [nodeEdges, Kind.dom, Kind.cod, Gen.dom, Gen.cod, legs, List.map_nil,
          List.map_cons, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr trivial)
    by_cases hx : Even x.2
    · have hx' : ¬ Even (x.2 + 1) := by
        rw [Int.even_add_one]
        exact not_not.2 hx
      rw [genAt_of_mem_edges _ hp h2 h1 (mkEdge_tgt_of_even x _ _ hx)
        (mkEdge_src_of_not_even (α := S.Obj) (x.1, x.2 + 1) _ _ hx')]
      simp only [mkEdge_num, mkEdge_obj]
      rw [if_neg (by omega), if_pos hx, min_eq_left (by omega)]
    · have hx' : Even (x.2 + 1) := by
        rw [Int.even_add_one]
        exact hx
      rw [genAt_of_mem_edges _ hp h1 h2 (mkEdge_tgt_of_even (α := S.Obj) (x.1, x.2 + 1) _ _ hx')
        (mkEdge_src_of_not_even x _ _ hx)]
      simp only [mkEdge_num, mkEdge_obj]
      rw [if_neg (by omega), if_pos hx', min_eq_right (by omega)]

/-- The sweep of a slab with a generator at its node is the slab of that generator. -/
theorem tslab_sweep {x₀ ξ x₁ : ℝ} {l : List (S.Obj × ℤ)} {g : Gen S.wordSig}
    {r : List (S.Obj × ℤ)} {a b : ℕ → ℝ} {η : ℝ} (h : TSlabOK x₀ ξ x₁ l (.gen g) r a b η) :
    (tslab x₀ ξ x₁ l (.gen g) r a b η).sweep = [⟨l, g, r⟩] := by
  have hone : ∀ q, q ∈ (tslab x₀ ξ x₁ l (.gen g) r a b η).boxes.map Prod.fst ∨
      (tslab x₀ ξ x₁ l (.gen g) r a b η).IsTurn q ↔ q = (ξ, η) := by
    intro q
    rw [tslab_isTurn h, tslab_boxes h]
    cases g with
    | box f => simp [Kind.boxes]
    | cup x => simp [Kind.boxes]
    | cap x => simp [Kind.boxes]
  obtain ⟨g', hg', hs⟩ := sweep_eq_singleton _ hone
  rw [tslab_genAt h] at hg'
  obtain rfl : g = g' := Option.some.inj hg'
  have hdom : (tslab x₀ ξ x₁ l (.gen g) r a b η).dom = l ++ ((Kind.gen g).dom ++ r) := by
    unfold dom
    rw [tslab_ins h]
    exact hts_map_snd _ _
  have h1 : (l ++ ((Kind.gen g).dom ++ r)).take l.length = l := List.take_left
  have h2 : (l ++ ((Kind.gen g).dom ++ r)).drop (l.length + g.dom.length) = r := by
    show (l ++ ((Kind.gen g).dom ++ r)).drop (l.length + (Kind.gen g).dom.length) = r
    rw [← List.append_assoc, ← List.length_append, List.drop_left]
  rw [hs, tslab_above h, hdom]
  exact congrArg₂ (fun x y => [(⟨x, g, y⟩ : Slab S.wordSig)]) h1 h2

/-- The sweep of a standard slab is its slab. -/
theorem cslab_sweep {x₀ ξ x₁ : ℝ} (h₀ : x₀ < ξ) (h₁ : ξ < x₁) (y₀ : ℝ) (s : Slab S.wordSig) :
    (cslab x₀ ξ x₁ y₀ s).sweep = [s] :=
  tslab_sweep (tslabOK_cslab h₀ h₁ y₀ s)

/-- The sweep of a chain is its word. -/
theorem chain_sweep {c : ℕ → ℝ} (hc : StrictMono c) {X Y : List (S.Obj × ℤ)}
    {w : List (Slab S.wordSig)} (hw : IsPath X w Y) {b : ℕ → ℝ}
    (hb : ∀ i j, i < j → j < Y.length → b j < b i) (y₀ : ℝ) :
    (chain y₀ c X w b).sweep = w := by
  induction w generalizing c X with
  | nil =>
    have hXY : X = Y := hw
    subst hXY
    exact strip_sweep ⟨hc Nat.zero_lt_one, canon_decr y₀ _, hb⟩
  | cons s w ih =>
    have hc' : StrictMono fun i => c (i + 2) := fun i j hij => hc (Nat.add_lt_add_right hij 2)
    have h01 : c 0 < c 1 := hc Nat.zero_lt_one
    have h12 : c 1 < c 2 := hc (by norm_num)
    have hfr := chain_frame hc' hw.2 hb y₀
    have e₁ : (cslab (c 0) (c 1) (c 2) y₀ s).right =
        (chain y₀ (fun i => c (i + 2)) s.tgt w b).left :=
      (cslab_right h01 h12 y₀ s).trans hfr.1.symm
    have e₂ : (cslab (c 0) (c 1) (c 2) y₀ s).outs =
        (chain y₀ (fun i => c (i + 2)) s.tgt w b).ins :=
      (cslab_outs h01 h12 y₀ s).trans hfr.2.2.1.symm
    have hD : IsPath (cslab (c 0) (c 1) (c 2) y₀ s).dom (cslab (c 0) (c 1) (c 2) y₀ s).sweep
        (cslab (c 0) (c 1) (c 2) y₀ s).cod := by
      have hd : (cslab (c 0) (c 1) (c 2) y₀ s).dom = s.src := by
        unfold dom
        rw [cslab_ins h01 h12]
        exact hts_map_snd _ _
      have hcd : (cslab (c 0) (c 1) (c 2) y₀ s).cod = s.tgt := by
        unfold cod
        rw [cslab_outs h01 h12]
        exact hts_map_snd _ _
      rw [cslab_sweep h01 h12, hd, hcd]
      exact ⟨rfl, rfl⟩
    show ((cslab (c 0) (c 1) (c 2) y₀ s).comp (chain y₀ (fun i => c (i + 2)) s.tgt w b)).sweep =
      s :: w
    rw [comp_eq _ _ e₁ e₂, (hcomp_isComp _ _ e₁ e₂).sweep_eq hD, cslab_sweep h01 h12,
      ih hc' hw.2]
    rfl

/-- The domain of the standard diagram of a word. -/
theorem std_dom {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)} (hw : IsPath X w Y) :
    (std X w).dom = X := by
  have h := (chain_frame (strictMono_std w.length) hw (canon_decr 0 _) 0).2.2.1
  show (std X w).ins.map Prod.snd = X
  rw [std, h, hts_map_snd]

/-- The codomain of the standard diagram of a word. -/
theorem std_cod {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)} (hw : IsPath X w Y) :
    (std X w).cod = Y := by
  have h := (chain_frame (strictMono_std w.length) hw (canon_decr 0 _) 0).2.2.2
  show (std X w).outs.map Prod.snd = Y
  rw [std, h, hts_map_snd]

/-- The sweep of the standard diagram of a word is that word. -/
theorem std_sweep {X Y : List (S.Obj × ℤ)} {w : List (Slab S.wordSig)} (hw : IsPath X w Y) :
    (std X w).sweep = w :=
  chain_sweep (strictMono_std w.length) hw (canon_decr 0 _) 0

end Diagram

end Autonomous
