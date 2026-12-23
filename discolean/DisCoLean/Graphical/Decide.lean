import DisCoLean.Graphical.Coherence

/-!
# Deciding equations of symmetric traced categories

By coherence (`follows_iff_iso`), an equation between two given terms can be
proved by computing their diagrams. `Term.check` does it for terms that have each
box at most once and no closed loop, the case of an equation that is linear in
its variables, and `eval_eq_of_check` reads the answer in every symmetric traced
category, e.g. for `by decide +kernel`.
-/

namespace DisCoLean.Graphical

open CategoryTheory

universe u v

namespace Obj

  variable {α : Type u}

  /-- The wires of an object term, in order. -/
  def wires : (X : Obj α) → List X.Wire
    | .of _ => [()]
    | .unit => []
    | .tensor X Y => X.wires.map .inl ++ Y.wires.map .inr

  theorem mem_wires : ∀ (X : Obj α) (w : X.Wire), w ∈ X.wires
    | .of _, ⟨⟩ => List.mem_singleton.2 rfl
    | .unit, w => w.elim
    | .tensor X _, .inl w => List.mem_append_left _ (List.mem_map_of_mem (X.mem_wires w))
    | .tensor _ Y, .inr w => List.mem_append_right _ (List.mem_map_of_mem (Y.mem_wires w))

  /-- The position of a wire. -/
  def index : (X : Obj α) → X.Wire → ℕ
    | .of _, _ => 0
    | .unit, _ => 0
    | .tensor X _, .inl w => X.index w
    | .tensor X Y, .inr w => X.size + Y.index w

  theorem index_lt : ∀ (X : Obj α) (w : X.Wire), X.index w < X.size
    | .of _, _ => Nat.one_pos
    | .unit, w => w.elim
    | .tensor X _, .inl w => Nat.lt_add_right _ (X.index_lt w)
    | .tensor _ Y, .inr w => Nat.add_lt_add_left (Y.index_lt w) _

  theorem index_injective : ∀ X : Obj α, Function.Injective X.index
    | .of _, _, _, _ => rfl
    | .unit, w, _, _ => w.elim
    | .tensor X _, .inl _, .inl _, h => congrArg Sum.inl (X.index_injective h)
    | .tensor X _, .inl w, .inr _, h =>
      absurd (X.index_lt w) (Nat.not_lt.2 (h ▸ Nat.le_add_right _ _))
    | .tensor X _, .inr _, .inl w, h =>
      absurd (X.index_lt w) (Nat.not_lt.2 (h ▸ Nat.le_add_right _ _))
    | .tensor _ Y, .inr _, .inr _, h => congrArg Sum.inr (Y.index_injective (Nat.add_left_cancel h))

end Obj

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-- A number for one end of a wire: that of its box, if any, and its position. -/
def endCode {N : Type} (k : S.Box → Obj S.Ob) (code : S.Box → ℕ) (b : N → S.Box) :
    X.Wire ⊕ (Σ n, (k (b n)).Wire) → ℕ × ℕ
  | .inl w => (0, X.index w)
  | .inr ⟨n, w⟩ => (code (b n) + 1, (k (b n)).index w)

/-- The boxes of a term. -/
def Term.boxes : {X Y : Obj S.Ob} → (t : Term S X Y) → List t.diagram.N
  | _, _, .comp f g => f.boxes.map .inl ++ g.boxes.map .inr
  | _, _, .tensor f g => f.boxes.map .inl ++ g.boxes.map .inr
  | _, _, .box _ => [()]
  | _, _, .trace _ f => f.boxes
  | _, _, .id _ | _, _, .assoc _ _ _ | _, _, .assocInv _ _ _ | _, _, .leftUnitor _
  | _, _, .leftUnitorInv _ | _, _, .rightUnitor _ | _, _, .rightUnitorInv _ | _, _, .braid _ _ => []

theorem Term.mem_boxes {X Y : Obj S.Ob} (t : Term S X Y) : ∀ n, n ∈ t.boxes := by
  induction t with
  | comp f g ihf ihg | tensor f g ihf ihg =>
    rintro (n | n)
    · exact List.mem_append_left _ (List.mem_map_of_mem (ihf n))
    · exact List.mem_append_right _ (List.mem_map_of_mem (ihg n))
  | box b => exact fun _ => List.mem_singleton.2 rfl
  | trace X f ih => exact ih
  | _ => exact fun n => n.elim

theorem Term.boxes_nodup {X Y : Obj S.Ob} (t : Term S X Y) : t.boxes.Nodup := by
  have key : ∀ {N N' : Type} {a : List N} {b : List N'}, a.Nodup → b.Nodup →
      (a.map Sum.inl ++ b.map Sum.inr : List (N ⊕ N')).Nodup := by
    intro N N' a b ha hb
    refine List.nodup_append.2 ⟨ha.map Sum.inl_injective, hb.map Sum.inr_injective, ?_⟩
    rintro _ h _ h' rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, _, e⟩ := List.mem_map.1 h'
    exact Sum.inr_ne_inl e
  induction t with
  | comp f g ihf ihg | tensor f g ihf ihg => exact key ihf ihg
  | box b => exact List.nodup_singleton _
  | trace X f ih => exact ih
  | _ => exact List.nodup_nil

/-- Where the wires of a term start. -/
def Term.starts (t : Term S X Y) : List (X.Wire ⊕ Out S t.diagram.box) :=
  X.wires.map .inl ++ t.boxes.flatMap fun n => (S.cod (t.diagram.box n)).wires.map fun w => .inr ⟨n, w⟩

theorem Term.mem_starts (t : Term S X Y) : ∀ p, p ∈ t.starts
  | .inl w => List.mem_append_left _ (List.mem_map_of_mem (X.mem_wires w))
  | .inr ⟨n, w⟩ => List.mem_append_right _ (List.mem_flatMap.2
      ⟨n, t.mem_boxes n, List.mem_map.2 ⟨w, Obj.mem_wires _ w, rfl⟩⟩)

/-- Whether two terms have the same diagram, each box at most once and no closed loop. -/
def Term.check (code : S.Box → ℕ) (t s : Term S X Y) : Bool :=
  let boxes (r : Term S X Y) : List ℕ := r.boxes.map fun n => code (r.diagram.box n)
  decide ((boxes t).Nodup ∧ (boxes s).Nodup ∧ boxes t ⊆ boxes s ∧ boxes s ⊆ boxes t) &&
  decide (t.diagram.loops.card = 0 ∧ s.diagram.loops.card = 0) &&
  t.starts.all fun p => s.starts.any fun q =>
    decide (endCode S.cod code t.diagram.box p = endCode S.cod code s.diagram.box q) &&
    decide (endCode S.dom code t.diagram.box (t.diagram.wire p) =
      endCode S.dom code s.diagram.box (s.diagram.wire q))

/-- Rename the boxes of the ends of wires, as `mapOut` and `mapIn` do. -/
def carry {N N' : Type} (k : S.Box → Obj S.Ob) {b : N → S.Box} {b' : N' → S.Box} (σ : N → N')
    (h : ∀ n, b n = b' (σ n)) : X.Wire ⊕ (Σ n, (k (b n)).Wire) → X.Wire ⊕ (Σ n, (k (b' n)).Wire)
  | .inl x => .inl x
  | .inr ⟨n, w⟩ => .inr ⟨σ n, h n ▸ w⟩

theorem endCode_eq {N N' : Type} (k : S.Box → Obj S.Ob) {code : S.Box → ℕ}
    (hc : Function.Injective code) {b : N → S.Box} {b' : N' → S.Box} (hb : Function.Injective b')
    (σ : N → N') (h : ∀ n, b n = b' (σ n)) {p : X.Wire ⊕ (Σ n, (k (b n)).Wire)}
    {q : X.Wire ⊕ (Σ n, (k (b' n)).Wire)} (e : endCode k code b p = endCode k code b' q) :
    q = carry k σ h p := by
  rcases p with x | ⟨n, w⟩ <;> rcases q with y | ⟨m, z⟩
  · exact congrArg Sum.inl (X.index_injective (congrArg Prod.snd e)).symm
  · exact absurd (congrArg Prod.fst e) (Nat.succ_ne_zero _).symm
  · exact absurd (congrArg Prod.fst e) (Nat.succ_ne_zero _)
  · obtain rfl : σ n = m := hb ((h n).symm.trans (hc (Nat.succ_injective (congrArg Prod.fst e))))
    have e2 : (k (b n)).index w = (k (b' (σ n))).index z := congrArg Prod.snd e
    have cast : ∀ {a a' : S.Box} (h : a = a') (w : (k a).Wire),
        (k a').index (h ▸ w) = (k a).index w := by rintro _ _ rfl _; rfl
    exact congrArg (fun w => (Sum.inr ⟨σ n, w⟩ : X.Wire ⊕ (Σ n, (k (b' n)).Wire)))
      (Obj.index_injective _ ((cast (h n) w).trans e2)).symm

/-- When the check succeeds, the diagrams are isomorphic. -/
theorem iso_of_check {code : S.Box → ℕ} (hc : Function.Injective code) {t s : Term S X Y}
    (h : t.check code s = true) : t.diagram.Iso s.diagram := by
  simp only [Term.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨ht, hs, hts, hst⟩, lt, ls⟩, hw⟩ := h
  have inj : ∀ r : Term S X Y, (r.boxes.map fun n => code (r.diagram.box n)).Nodup →
      Function.Injective r.diagram.box := fun r hr m n e =>
    List.inj_on_of_nodup_map hr (r.mem_boxes m) (r.mem_boxes n) (congrArg code e)
  have find : ∀ {r r' : Term S X Y}, (r.boxes.map fun n => code (r.diagram.box n)) ⊆
      (r'.boxes.map fun n => code (r'.diagram.box n)) →
      ∀ n, ∃ m, r.diagram.box n = r'.diagram.box m := fun {r r'} hr n => by
    obtain ⟨m, _, hm⟩ := List.mem_map.1 (hr (List.mem_map_of_mem (r.mem_boxes n)))
    exact ⟨m, hc hm.symm⟩
  choose σ hσ using find hts
  have bij : Function.Bijective σ := by
    refine ⟨fun m n e => inj t ht ((hσ m).trans ((congrArg _ e).trans (hσ n).symm)), fun m => ?_⟩
    obtain ⟨n, hn⟩ := find hst m
    exact ⟨n, inj s hs ((hσ n).symm.trans hn.symm)⟩
  refine ⟨.ofBijective σ bij, hσ, (Multiset.card_eq_zero.1 lt).trans (Multiset.card_eq_zero.1 ls).symm,
    fun p => ?_⟩
  obtain ⟨q, _, h1, h2⟩ := hw p (t.mem_starts p)
  have e1 := endCode_eq S.cod hc (inj s hs) σ hσ h1
  have e2 := endCode_eq S.dom hc (inj s hs) σ hσ h2
  have h1 : Diagram.mapOut σ hσ p = q := by
    refine Eq.trans ?_ e1.symm
    rcases p with _ | ⟨_, _⟩ <;> rfl
  have h2 : ∀ r, carry (X := Y) S.dom σ hσ r = Diagram.mapIn σ hσ r := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  exact (congrArg _ h1).trans (e2.trans (h2 _))

/-- When the check succeeds, the equation holds in every symmetric traced category. -/
theorem eval_eq_of_check {code : S.Box → ℕ} (hc : Function.Injective code) {D : Type*}
    [Category* D] [MonoidalCategory D] [SymmetricCategory D] [Traced D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) (t s : Term S X Y)
    (h : t.check code s = true) : t.eval F G = s.eval F G :=
  eval_eq_of_iso F G (iso_of_check hc h)

end DisCoLean.Graphical
