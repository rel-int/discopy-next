import DisCoLean.Pivotal.Diagram

/-!
# The fewest cups and caps of a pivotal diagram

The lower bound behind `discopy.pivotal.Diagram.straighten`. A reading of a
diagram labels each wire between two layers by `-1`, `0` or `1`, what the
region on its right is above the region on its left: a box keeps the sum of
the labels and a cup or a cap has opposite labels on its two wires. Its weight
adds, for each cup and cap, the label of its first wire, i.e. how far the
region inside it is above the region outside.

The readings of a diagram, with their weights, are the same for all the
diagrams equal to it in the free pivotal category, `Diagram.eqv_reads`, since the
weighted relations they form are a pivotal category where every box is its
own transpose. No cup or cap weighs more than one, `Diagram.weight_le`, so a
diagram with a reading that weighs its number of cups and caps has the fewest
among its equals, `Diagram.optimal`. Such a reading is what the colouring of
the regions in `test/pivotal.py` gives for each output of `straighten`: that
every output has one is tested there, not proved.
-/

namespace DisCoLean.Pivotal

open DisCoLean.Monoidal (Signature Layer Composable codFrom)

/-- What the region on the right of a wire is above that on its left. -/
abbrev Flow := { a : Int // -1 ≤ a ∧ a ≤ 1 }

namespace Flow

instance : Neg Flow := ⟨fun a => ⟨-a.1, by have := a.2; omega⟩⟩

@[simp] theorem val_neg (a : Flow) : (-a).1 = -a.1 := rfl

@[simp] theorem neg_neg (a : Flow) : - -a = a := Subtype.ext (Int.neg_neg _)

end Flow

/-- The sum of the labels of a list of wires. -/
def total (xs : List Flow) : Int := (xs.map Subtype.val).sum

/-- The labels of the dual wires: the opposite ones in the reverse order. -/
def flip (xs : List Flow) : List Flow := (xs.map fun a => -a).reverse

@[simp] theorem total_nil : total [] = 0 := rfl

@[simp] theorem total_cons (a : Flow) (xs : List Flow) :
    total (a :: xs) = a.1 + total xs := by simp [total]

@[simp] theorem total_append (xs ys : List Flow) :
    total (xs ++ ys) = total xs + total ys := by simp [total]

@[simp] theorem flip_flip (xs : List Flow) : flip (flip xs) = xs := by
  simp [flip, Function.comp_def]

@[simp] theorem length_flip (xs : List Flow) :
    (flip xs).length = xs.length := by simp [flip]

theorem flip_cons (a : Flow) (xs : List Flow) :
    flip (a :: xs) = flip xs ++ [-a] := by simp [flip]

@[simp] theorem total_flip (xs : List Flow) : total (flip xs) = -total xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [flip_cons, ih]; omega

variable {S : Signature}

/-- What a box, a cup or a cap relates: labels of its domain and codomain,
with a weight. -/
inductive BoxReads : Box S → List Flow → List Flow → Int → Prop where
  | box (f : S.Box) (t : Bool) {x y : List Flow} :
      x.length = (Box.box f t).dom.length →
      y.length = (Box.box f t).cod.length →
      total x = total y → BoxReads (.box f t) x y 0
  | cup (x : Wire S) (a : Flow) : BoxReads (.cup x) [a, -a] [] a.1
  | cap (x : Wire S) (a : Flow) : BoxReads (.cap x) [] [a, -a] a.1

theorem BoxReads.length {b : Box S} {x y : List Flow} {w : Int}
    (h : BoxReads b x y w) :
    x.length = b.dom.length ∧ y.length = b.cod.length := by
  cases h with
  | box f t hx hy => exact ⟨hx, hy⟩
  | cup => exact ⟨rfl, rfl⟩
  | cap => exact ⟨rfl, rfl⟩

theorem BoxReads.weight_le {b : Box S} {x y : List Flow} {w : Int}
    (h : BoxReads b x y w) : w ≤ if Diagram.isBend b then 1 else 0 := by
  cases h with
  | box => simp [Diagram.isBend]
  | cup _ a => simpa [Diagram.isBend] using a.2.2
  | cap _ a => simpa [Diagram.isBend] using a.2.2

/-- A layer keeps the labels on either side of its box. -/
def LayerReads (l : Layer (signature S)) (u v : List Flow) (w : Int) : Prop :=
  ∃ p x y q, u = p ++ x ++ q ∧ v = p ++ y ++ q ∧ p.length = l.left.length
    ∧ q.length = l.right.length ∧ BoxReads (S := S) l.box x y w

/-- Readings of layers, composed, with their weights added. -/
def Path : List (Layer (signature S)) → List Flow → List Flow → Int → Prop
  | [], u, v, w => v = u ∧ w = 0
  | l :: ls, u, v, w =>
    ∃ m a b, LayerReads l u m a ∧ Path ls m v b ∧ w = a + b

/-- A reading of a diagram, from labels of its domain to labels of its
codomain, with its weight. -/
def Diagram.Reads (f : Diagram S) (u v : List Flow) (w : Int) : Prop :=
  u.length = f.dom.length ∧ Path f.inside u v w

theorem path_append {ls ms : List (Layer (signature S))} {u v : List Flow}
    {w : Int} : Path (ls ++ ms) u v w
      ↔ ∃ m a b, Path ls u m a ∧ Path ms m v b ∧ w = a + b := by
  induction ls generalizing u w with
  | nil =>
    constructor
    · intro h
      exact ⟨u, 0, w, ⟨rfl, rfl⟩, h, by omega⟩
    · rintro ⟨_, _, b, ⟨rfl, rfl⟩, h, e⟩
      rwa [show w = b by omega]
  | cons l ls ih =>
    simp only [List.cons_append, Path, ih]
    constructor
    · rintro ⟨m, a, b, hl, ⟨n, c, d, h₁, h₂, rfl⟩, rfl⟩
      exact ⟨n, a + c, d, ⟨m, a, c, hl, h₁, rfl⟩, h₂, by omega⟩
    · rintro ⟨n, a, b, ⟨m, c, d, hl, h₁, rfl⟩, h₂, rfl⟩
      exact ⟨m, c, d + b, hl, ⟨n, d, b, h₁, h₂, rfl⟩, by omega⟩

theorem LayerReads.length {l : Layer (signature S)} {u v : List Flow}
    {w : Int} (h : LayerReads l u v w) :
    u.length = l.dom.length ∧ v.length = l.cod.length := by
  obtain ⟨p, x, y, q, rfl, rfl, hp, hq, hb⟩ := h
  obtain ⟨hx, hy⟩ := hb.length
  simp [Layer.dom, Layer.cod, hp, hq, hx, hy]

theorem path_length {ls : List (Layer (signature S))} {u v : List Flow}
    {w : Int} {X : List (Wire S)} (h : Path ls u v w)
    (composable : Composable (S := signature S) X ls)
    (hu : u.length = X.length) :
    v.length = (codFrom (S := signature S) X ls).length := by
  induction ls generalizing u w X with
  | nil => obtain ⟨rfl, -⟩ := h; exact hu
  | cons l ls ih =>
    obtain ⟨m, a, b, hl, hp, -⟩ := h
    exact ih hp composable.2 hl.length.2

theorem Diagram.Reads.length {f : Diagram S} {u v : List Flow} {w : Int}
    (h : Reads f u v w) :
    u.length = f.dom.length ∧ v.length = f.cod.length :=
  ⟨h.1, path_length h.2 f.composable h.1⟩

theorem path_whiskerLeft (Z : List (Wire S))
    {ls : List (Layer (signature S))} {p u v : List Flow} {w : Int}
    (hp : p.length = Z.length) :
    Path (ls.map (Layer.whiskerLeft (S := signature S) Z)) (p ++ u) v w
      ↔ ∃ v', v = p ++ v' ∧ Path ls u v' w := by
  induction ls generalizing u w with
  | nil =>
    constructor
    · rintro ⟨h, hw⟩
      exact ⟨u, h, rfl, hw⟩
    · rintro ⟨_, h, rfl, hw⟩
      exact ⟨h, hw⟩
  | cons l ls ih =>
    have layer : ∀ m a, LayerReads (Layer.whiskerLeft (S := signature S) Z l)
        (p ++ u) m a ↔ ∃ m', m = p ++ m' ∧ LayerReads l u m' a := by
      intro m a
      constructor
      · rintro ⟨q, x, y, r, hu, rfl, hq, hr, hb⟩
        simp only [Layer.whiskerLeft, List.length_append] at hq hr
        have split : q = p ++ q.drop p.length ∧ u = q.drop p.length ++ x ++ r := by
          rw [List.append_assoc, List.append_eq_append_iff] at hu
          rcases hu with ⟨c, rfl, rfl⟩ | ⟨c, hc, h⟩
          · simp
          · have : c = [] := List.eq_nil_of_length_eq_zero (by
              have := congrArg List.length hc
              simp at this; omega)
            subst this
            simp at hc h
            simp [hc, h]
        refine ⟨q.drop p.length ++ y ++ r, ?_,
          q.drop p.length, x, y, r, split.2, rfl, by simp; omega, hr, hb⟩
        conv => lhs; rw [split.1]
        simp [List.append_assoc]
      · rintro ⟨m', rfl, q, x, y, r, rfl, rfl, hq, hr, hb⟩
        exact ⟨p ++ q, x, y, r, by simp, by simp,
          by simp [Layer.whiskerLeft, hp, hq], hr, hb⟩
    simp only [List.map_cons, Path, layer]
    constructor
    · rintro ⟨_, a, b, ⟨m', rfl, hl⟩, rest, rfl⟩
      obtain ⟨v', rfl, hv⟩ := ih.1 rest
      exact ⟨v', rfl, m', a, b, hl, hv, rfl⟩
    · rintro ⟨v', rfl, m', a, b, hl, rest, rfl⟩
      exact ⟨p ++ m', a, b, ⟨m', rfl, hl⟩, ih.2 ⟨v', rfl, rest⟩, rfl⟩

theorem path_whiskerRight (Z : List (Wire S))
    {ls : List (Layer (signature S))} {p u v : List Flow} {w : Int}
    (hp : p.length = Z.length) :
    Path (ls.map (Layer.whiskerRight (S := signature S) · Z)) (u ++ p) v w
      ↔ ∃ v', v = v' ++ p ∧ Path ls u v' w := by
  induction ls generalizing u w with
  | nil =>
    constructor
    · rintro ⟨h, hw⟩
      exact ⟨u, h, rfl, hw⟩
    · rintro ⟨_, h, rfl, hw⟩
      exact ⟨h, hw⟩
  | cons l ls ih =>
    have layer : ∀ m a, LayerReads (Layer.whiskerRight (S := signature S) l Z)
        (u ++ p) m a ↔ ∃ m', m = m' ++ p ∧ LayerReads l u m' a := by
      intro m a
      constructor
      · rintro ⟨q, x, y, r, hu, rfl, hq, hr, hb⟩
        simp only [Layer.whiskerRight, List.length_append] at hq hr
        have hlen : p.length ≤ r.length := by omega
        have split : r = r.take (r.length - p.length) ++ p
            ∧ u = q ++ x ++ r.take (r.length - p.length) := by
          rcases List.append_eq_append_iff.1 hu with ⟨c, h, rfl⟩ | ⟨c, rfl, rfl⟩
          · have : c = [] := List.eq_nil_of_length_eq_zero (by
              have := congrArg List.length h
              simp at this hlen; omega)
            subst this
            simp at h ⊢
            exact h.symm
          · simp
        refine ⟨q ++ y ++ r.take (r.length - p.length), ?_,
          q, x, y, _, split.2, rfl, hq, by simp; omega, hb⟩
        conv => lhs; rw [split.1]
        simp [List.append_assoc]
      · rintro ⟨m', rfl, q, x, y, r, rfl, rfl, hq, hr, hb⟩
        exact ⟨q, x, y, r ++ p, by simp, by simp, hq,
          by simp [Layer.whiskerRight, hp, hr], hb⟩
    simp only [List.map_cons, Path, layer]
    constructor
    · rintro ⟨_, a, b, ⟨m', rfl, hl⟩, rest, rfl⟩
      obtain ⟨v', rfl, hv⟩ := ih.1 rest
      exact ⟨v', rfl, m', a, b, hl, hv, rfl⟩
    · rintro ⟨v', rfl, m', a, b, hl, rest, rfl⟩
      exact ⟨m' ++ p, a, b, ⟨m', rfl, hl⟩, ih.2 ⟨v', rfl, rest⟩, rfl⟩

namespace Diagram

open Monoidal.Diagram (id comp whiskerLeft whiskerRight box)

variable [DecidableEq S.Ob]

omit [DecidableEq S.Ob] in
theorem reads_wires {X : List (Wire S)} {u v : List Flow} {w : Int} :
    Reads (wires X) u v w ↔ u.length = X.length ∧ v = u ∧ w = 0 := Iff.rfl

omit [DecidableEq S.Ob] in
theorem reads_of {b : Box S} {u v : List Flow} {w : Int} :
    Reads (of b) u v w ↔ BoxReads b u v w := by
  constructor
  · rintro ⟨-, m, a, c, ⟨p, x, y, q, rfl, rfl, hp, hq, hb⟩, ⟨rfl, rfl⟩, rfl⟩
    have hp' : p = [] := List.eq_nil_of_length_eq_zero hp
    have hq' : q = [] := List.eq_nil_of_length_eq_zero hq
    subst hp' hq'
    simpa using hb
  · intro h
    exact ⟨h.length.1, v, w, 0, ⟨[], u, v, [], by simp, by simp, rfl, rfl, h⟩,
      ⟨rfl, rfl⟩, by simp⟩

theorem reads_comp {f g : Diagram S} (h : f.cod = g.dom) {u v : List Flow}
    {w : Int} : Reads (comp f g) u v w
      ↔ ∃ m a b, Reads f u m a ∧ Reads g m v b ∧ w = a + b := by
  unfold Reads
  rw [Monoidal.Diagram.dom_comp h, Monoidal.Diagram.inside_comp h, path_append]
  constructor
  · rintro ⟨hu, m, a, b, hf, hg, rfl⟩
    have hm := Reads.length (f := f) ⟨hu, hf⟩
    exact ⟨m, a, b, ⟨hu, hf⟩, ⟨h ▸ hm.2, hg⟩, rfl⟩
  · rintro ⟨m, a, b, ⟨hu, hf⟩, ⟨-, hg⟩, rfl⟩
    exact ⟨hu, m, a, b, hf, hg, rfl⟩

omit [DecidableEq S.Ob] in
theorem reads_whiskerLeft (Z : List (Wire S)) (f : Diagram S)
    {u v : List Flow} {w : Int} :
    Reads (whiskerLeft (S := signature S) Z f) u v w
      ↔ ∃ p u' v', p.length = Z.length ∧ u = p ++ u' ∧ v = p ++ v'
        ∧ Reads f u' v' w := by
  constructor
  · rintro ⟨hu, path⟩
    have hu' : u.length = Z.length + f.dom.length := by
      simpa [Monoidal.Diagram.whiskerLeft] using hu
    have hp : (u.take Z.length).length = Z.length := by simp; omega
    rw [show u = u.take Z.length ++ u.drop Z.length by simp] at path
    obtain ⟨v', hv, rest⟩ := (path_whiskerLeft Z hp).1 path
    exact ⟨_, _, v', hp, (List.take_append_drop _ _).symm, hv,
      by simp; omega, rest⟩
  · rintro ⟨p, u', v', hp, rfl, rfl, hu, path⟩
    refine ⟨?_, (path_whiskerLeft Z hp).2 ⟨v', rfl, path⟩⟩
    show (p ++ u').length = (Z ++ f.dom).length
    rw [List.length_append, List.length_append, hp, hu]

omit [DecidableEq S.Ob] in
theorem reads_whiskerRight (Z : List (Wire S)) (f : Diagram S)
    {u v : List Flow} {w : Int} :
    Reads (whiskerRight (S := signature S) f Z) u v w
      ↔ ∃ p u' v', p.length = Z.length ∧ u = u' ++ p ∧ v = v' ++ p
        ∧ Reads f u' v' w := by
  constructor
  · rintro ⟨hu, path⟩
    have hu' : u.length = f.dom.length + Z.length := by
      simpa [Monoidal.Diagram.whiskerRight] using hu
    have hp : (u.drop f.dom.length).length = Z.length := by simp; omega
    rw [show u = u.take f.dom.length ++ u.drop f.dom.length by simp] at path
    obtain ⟨v', hv, rest⟩ := (path_whiskerRight Z hp).1 path
    exact ⟨_, _, v', hp, (List.take_append_drop _ _).symm, hv,
      by simp; omega, rest⟩
  · rintro ⟨p, u', v', hp, rfl, rfl, hu, path⟩
    refine ⟨?_, (path_whiskerRight Z hp).2 ⟨v', rfl, path⟩⟩
    show (u' ++ p).length = (f.dom ++ Z).length
    rw [List.length_append, List.length_append, hu, hp]

/-! ## The nested cups and caps -/

theorem cups_boundary (xs : List (Wire S)) :
    (cups xs).dom = xs ++ duals xs ∧ (cups xs).cod = [] := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have h : (whiskerLeft (S := signature S) [x]
        (whiskerRight (S := signature S) (cups xs) [x.dual])).cod
        = (of (.cup x)).dom := by
      rw [Monoidal.Diagram.cod_whiskerLeft,
        Monoidal.Diagram.cod_whiskerRight, ih.2]
      rfl
    constructor
    · rw [cups, Monoidal.Diagram.dom_comp h]
      show [x] ++ ((cups xs).dom ++ [x.dual]) = _
      rw [ih.1]
      simp [duals]
    · rw [cups, Monoidal.Diagram.cod_comp h]
      rfl

theorem caps_boundary (xs : List (Wire S)) :
    (caps xs).dom = [] ∧ (caps xs).cod = xs ++ duals xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have h : (of (.cap x)).cod = (whiskerLeft (S := signature S) [x]
        (whiskerRight (S := signature S) (caps xs) [x.dual])).dom := by
      show _ = [x] ++ ((caps xs).dom ++ [x.dual])
      rw [ih.1]
      rfl
    constructor
    · rw [caps, Monoidal.Diagram.dom_comp h]
      rfl
    · rw [caps, Monoidal.Diagram.cod_comp h, Monoidal.Diagram.cod_whiskerLeft,
        Monoidal.Diagram.cod_whiskerRight, ih.2]
      simp [duals]

/-- The nested cups read opposite labels, and weigh those of the first half. -/
theorem reads_cups (xs : List (Wire S)) {u v : List Flow} {w : Int} :
    Reads (cups xs) u v w ↔ v = []
      ∧ ∃ a, a.length = xs.length ∧ u = a ++ flip a ∧ w = total a := by
  induction xs generalizing u v w with
  | nil =>
    rw [cups, reads_wires]
    constructor
    · rintro ⟨hu, rfl, rfl⟩
      have : v = [] := List.eq_nil_of_length_eq_zero hu
      subst this
      exact ⟨rfl, [], rfl, rfl, rfl⟩
    · rintro ⟨rfl, a, ha, rfl, rfl⟩
      have : a = [] := List.eq_nil_of_length_eq_zero ha
      subst this
      exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    have h : (whiskerLeft (S := signature S) [x]
        (whiskerRight (S := signature S) (cups xs) [x.dual])).cod
        = (of (.cup x)).dom := by
      rw [Monoidal.Diagram.cod_whiskerLeft,
        Monoidal.Diagram.cod_whiskerRight, (cups_boundary xs).2]
      rfl
    rw [cups, reads_comp h]
    constructor
    · rintro ⟨m, c, d, first, second, rfl⟩
      obtain ⟨p, u', v', hp, rfl, rfl, mid⟩ := (reads_whiskerLeft _ _).1 first
      obtain ⟨q, u'', v'', hq, rfl, rfl, inner⟩ :=
        (reads_whiskerRight _ _).1 mid
      obtain ⟨rfl, a, ha, rfl, rfl⟩ := ih.1 inner
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hp
      obtain ⟨b', rfl⟩ := List.length_eq_one_iff.1 hq
      rw [reads_of] at second
      generalize e : [b] ++ ([] ++ [b']) = z at second
      cases second with
      | cup _ z =>
        simp at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨rfl, b :: a, by simp [ha], by simp [flip_cons], ?_⟩
        simp
        omega
    · rintro ⟨rfl, a, ha, rfl, rfl⟩
      obtain ⟨b, a, rfl⟩ := List.exists_cons_of_length_eq_add_one ha
      have ha' : a.length = xs.length := by simpa using ha
      refine ⟨[b, -b], total a, b.1, ?_, ?_, by simp; omega⟩
      · refine (reads_whiskerLeft _ _).2
          ⟨[b], a ++ flip a ++ [-b], [-b], rfl, by simp [flip_cons],
            rfl, ?_⟩
        exact (reads_whiskerRight _ _).2 ⟨[-b], a ++ flip a, [], rfl, rfl, rfl,
          ih.2 ⟨rfl, a, ha', rfl, rfl⟩⟩
      · exact reads_of.2 (.cup x b)

/-- The nested caps read opposite labels, and weigh those of the first half. -/
theorem reads_caps (xs : List (Wire S)) {u v : List Flow} {w : Int} :
    Reads (caps xs) u v w ↔ u = []
      ∧ ∃ a, a.length = xs.length ∧ v = a ++ flip a ∧ w = total a := by
  induction xs generalizing u v w with
  | nil =>
    rw [caps, reads_wires]
    constructor
    · rintro ⟨hu, rfl, rfl⟩
      have : v = [] := List.eq_nil_of_length_eq_zero hu
      subst this
      exact ⟨rfl, [], rfl, rfl, rfl⟩
    · rintro ⟨rfl, a, ha, rfl, rfl⟩
      have : a = [] := List.eq_nil_of_length_eq_zero ha
      subst this
      exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    have h : (of (.cap x)).cod = (whiskerLeft (S := signature S) [x]
        (whiskerRight (S := signature S) (caps xs) [x.dual])).dom := by
      show _ = [x] ++ ((caps xs).dom ++ [x.dual])
      rw [(caps_boundary xs).1]
      rfl
    rw [caps, reads_comp h]
    constructor
    · rintro ⟨m, c, d, first, second, rfl⟩
      rw [reads_of] at first
      cases first with
      | cap _ b =>
        obtain ⟨p, u', v', hp, e, rfl, mid⟩ := (reads_whiskerLeft _ _).1 second
        obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hp
        simp at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨q, u'', v'', hq, e, rfl, inner⟩ :=
          (reads_whiskerRight _ _).1 mid
        obtain ⟨rfl, a, ha, rfl, rfl⟩ := ih.1 inner
        simp at e
        subst e
        refine ⟨rfl, b :: a, by simp [ha], by simp [flip_cons], by simp⟩
    · rintro ⟨rfl, a, ha, rfl, rfl⟩
      obtain ⟨b, a, rfl⟩ := List.exists_cons_of_length_eq_add_one ha
      have ha' : a.length = xs.length := by simpa using ha
      refine ⟨[b, -b], b.1, total a, reads_of.2 (.cap x b), ?_, by simp⟩
      refine (reads_whiskerLeft _ _).2
        ⟨[b], [-b], a ++ flip a ++ [-b], rfl, rfl, by simp [flip_cons], ?_⟩
      exact (reads_whiskerRight _ _).2 ⟨[-b], [], a ++ flip a, rfl, rfl, rfl,
        ih.2 ⟨rfl, a, ha', rfl, rfl⟩⟩

/-! ## Two diagrams side by side, and the transposes -/

/-- The readings of two diagrams side by side. -/
def Beside (f g : Diagram S) (u v : List Flow) (w : Int) : Prop :=
  ∃ u₁ u₂ v₁ v₂ a b, u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧ Reads f u₁ v₁ a
    ∧ Reads g u₂ v₂ b ∧ w = a + b

theorem reads_first_left (f g : Diagram S) {u v : List Flow} {w : Int} :
    Reads (comp (whiskerRight (S := signature S) f g.dom)
      (whiskerLeft (S := signature S) f.cod g)) u v w ↔ Beside f g u v w := by
  have h : (whiskerRight (S := signature S) f g.dom).cod
      = (whiskerLeft (S := signature S) f.cod g).dom :=
    Monoidal.Diagram.cod_whiskerRight _ _
  rw [reads_comp h]
  constructor
  · rintro ⟨m, a, b, first, second, rfl⟩
    obtain ⟨p, u', v', hp, rfl, rfl, hf⟩ := (reads_whiskerRight _ _).1 first
    obtain ⟨q, u'', v'', hq, e, rfl, hg⟩ := (reads_whiskerLeft _ _).1 second
    obtain ⟨rfl, rfl⟩ := List.append_inj e (hf.length.2.trans hq.symm)
    exact ⟨_, _, _, _, a, b, rfl, rfl, hf, hg, rfl⟩
  · rintro ⟨u₁, u₂, v₁, v₂, a, b, rfl, rfl, hf, hg, rfl⟩
    exact ⟨v₁ ++ u₂, a, b,
      (reads_whiskerRight _ _).2 ⟨u₂, u₁, v₁, hg.length.1, rfl, rfl, hf⟩,
      (reads_whiskerLeft _ _).2 ⟨v₁, u₂, v₂, hf.length.2, rfl, rfl, hg⟩, rfl⟩

theorem reads_first_right (f g : Diagram S) {u v : List Flow} {w : Int} :
    Reads (comp (whiskerLeft (S := signature S) f.dom g)
      (whiskerRight (S := signature S) f g.cod)) u v w ↔ Beside f g u v w := by
  have h : (whiskerLeft (S := signature S) f.dom g).cod
      = (whiskerRight (S := signature S) f g.cod).dom :=
    Monoidal.Diagram.cod_whiskerLeft _ _
  rw [reads_comp h]
  constructor
  · rintro ⟨m, a, b, first, second, rfl⟩
    obtain ⟨p, u', v', hp, rfl, rfl, hg⟩ := (reads_whiskerLeft _ _).1 first
    obtain ⟨q, u'', v'', hq, e, rfl, hf⟩ := (reads_whiskerRight _ _).1 second
    obtain ⟨rfl, rfl⟩ := List.append_inj e (hp.trans hf.length.1.symm)
    exact ⟨_, _, _, _, b, a, rfl, rfl, hf, hg, by omega⟩
  · rintro ⟨u₁, u₂, v₁, v₂, a, b, rfl, rfl, hf, hg, rfl⟩
    exact ⟨u₁ ++ v₂, b, a,
      (reads_whiskerLeft _ _).2 ⟨u₁, u₂, v₂, hf.length.1, rfl, rfl, hg⟩,
      (reads_whiskerRight _ _).2 ⟨v₂, u₁, v₁, hg.length.2, rfl, rfl, hf⟩,
      by omega⟩

theorem leftTranspose_boundary {X Y : List (Wire S)} {f : Diagram S}
    (hX : f.dom = X) (hY : f.cod = Y) :
    (leftTranspose X Y f).dom = duals Y
      ∧ (leftTranspose X Y f).cod = duals X := by
  have h₁ : (whiskerRight (S := signature S) (caps (duals X)) (duals Y)).cod
      = (whiskerRight (S := signature S)
        (whiskerLeft (S := signature S) (duals X) f) (duals Y)).dom := by
    rw [Monoidal.Diagram.cod_whiskerRight, (caps_boundary _).2, duals_duals,
      ← hX]
    rfl
  have h₂ : (comp (whiskerRight (S := signature S) (caps (duals X)) (duals Y))
      (whiskerRight (S := signature S)
        (whiskerLeft (S := signature S) (duals X) f) (duals Y))).cod
      = (whiskerLeft (S := signature S) (duals X) (cups Y)).dom := by
    rw [Monoidal.Diagram.cod_comp h₁, Monoidal.Diagram.cod_whiskerRight,
      Monoidal.Diagram.cod_whiskerLeft, hY]
    show _ = duals X ++ (cups Y).dom
    rw [(cups_boundary _).1]
    exact List.append_assoc _ _ _
  constructor
  · rw [leftTranspose, Monoidal.Diagram.dom_comp h₂,
      Monoidal.Diagram.dom_comp h₁]
    show (caps (duals X)).dom ++ duals Y = _
    rw [(caps_boundary _).1]
    rfl
  · rw [leftTranspose, Monoidal.Diagram.cod_comp h₂,
      Monoidal.Diagram.cod_whiskerLeft, (cups_boundary _).2]
    exact List.append_nil _

theorem rightTranspose_boundary {X Y : List (Wire S)} {f : Diagram S}
    (hX : f.dom = X) (hY : f.cod = Y) :
    (rightTranspose X Y f).dom = duals Y
      ∧ (rightTranspose X Y f).cod = duals X := by
  have h₁ : (whiskerLeft (S := signature S) (duals Y) (caps X)).cod
      = (whiskerLeft (S := signature S) (duals Y)
        (whiskerRight (S := signature S) f (duals X))).dom := by
    rw [Monoidal.Diagram.cod_whiskerLeft, (caps_boundary _).2, ← hX]
    rfl
  have h₂ : (comp (whiskerLeft (S := signature S) (duals Y) (caps X))
      (whiskerLeft (S := signature S) (duals Y)
        (whiskerRight (S := signature S) f (duals X)))).cod
      = (whiskerRight (S := signature S) (cups (duals Y)) (duals X)).dom := by
    rw [Monoidal.Diagram.cod_comp h₁, Monoidal.Diagram.cod_whiskerLeft,
      Monoidal.Diagram.cod_whiskerRight, hY]
    show _ = (cups (duals Y)).dom ++ duals X
    rw [(cups_boundary _).1, duals_duals]
    exact (List.append_assoc _ _ _).symm
  constructor
  · rw [rightTranspose, Monoidal.Diagram.dom_comp h₂,
      Monoidal.Diagram.dom_comp h₁]
    show duals Y ++ (caps X).dom = _
    rw [(caps_boundary _).1]
    exact List.append_nil _
  · rw [rightTranspose, Monoidal.Diagram.cod_comp h₂,
      Monoidal.Diagram.cod_whiskerRight, (cups_boundary _).2]
    rfl

/-- A transpose reads the opposite labels in the reverse order. -/
theorem reads_leftTranspose {X Y : List (Wire S)} {f : Diagram S}
    (hX : f.dom = X) (hY : f.cod = Y) {u v : List Flow} {w : Int} :
    Reads (leftTranspose X Y f) u v w ↔ ∃ x y c, Reads f x y c ∧ u = flip y
      ∧ v = flip x ∧ w = c + total y - total x := by
  have h₁ : (whiskerRight (S := signature S) (caps (duals X)) (duals Y)).cod
      = (whiskerRight (S := signature S)
        (whiskerLeft (S := signature S) (duals X) f) (duals Y)).dom := by
    rw [Monoidal.Diagram.cod_whiskerRight, (caps_boundary _).2, duals_duals,
      ← hX]
    rfl
  have h₂ : (comp (whiskerRight (S := signature S) (caps (duals X)) (duals Y))
      (whiskerRight (S := signature S)
        (whiskerLeft (S := signature S) (duals X) f) (duals Y))).cod
      = (whiskerLeft (S := signature S) (duals X) (cups Y)).dom := by
    rw [Monoidal.Diagram.cod_comp h₁, Monoidal.Diagram.cod_whiskerRight,
      Monoidal.Diagram.cod_whiskerLeft, hY]
    show _ = duals X ++ (cups Y).dom
    rw [(cups_boundary _).1]
    exact List.append_assoc _ _ _
  rw [leftTranspose, reads_comp h₂]
  constructor
  · rintro ⟨m, ab, d, start, finish, rfl⟩
    rw [reads_comp h₁] at start
    obtain ⟨n, a, c, opened, middle, rfl⟩ := start
    obtain ⟨p, u', v', hp, rfl, rfl, capped⟩ :=
      (reads_whiskerRight _ _).1 opened
    obtain ⟨rfl, e, he, rfl, rfl⟩ := (reads_caps _).1 capped
    obtain ⟨q, x', y', hq, ex, rfl, inner⟩ := (reads_whiskerRight _ _).1 middle
    obtain ⟨r, x, y, hr, rfl, rfl, hf⟩ := (reads_whiskerLeft _ _).1 inner
    have hx : (flip e).length = x.length := by
      rw [length_flip, he, hf.length.1, hX, length_duals]
    obtain ⟨ex₁, rfl⟩ := List.append_inj' ex (hp.trans hq.symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := e) ex₁
      (by rw [he, hr])
    obtain ⟨s, y'', v'', hs, es, rfl, cupped⟩ :=
      (reads_whiskerLeft _ _).1 finish
    rw [List.append_assoc] at es
    obtain ⟨rfl, es'⟩ := List.append_inj es (by rw [hs, he])
    obtain ⟨rfl, b, hb, eb, rfl⟩ := (reads_cups _).1 cupped
    rw [← es'] at eb
    obtain ⟨rfl, rfl⟩ := List.append_inj eb
      (by rw [hf.length.2, hY, hb])
    refine ⟨_, _, _, hf, rfl, ?_, by simp; omega⟩
    simp
  · rintro ⟨x, y, c, hf, rfl, rfl, rfl⟩
    have hx : x.length = X.length := hX ▸ hf.length.1
    have hy : y.length = Y.length := hY ▸ hf.length.2
    refine ⟨flip x ++ y ++ flip y, total (flip x) + c, total y, ?_, ?_,
      by simp; omega⟩
    · rw [reads_comp h₁]
      refine ⟨flip x ++ x ++ flip y, total (flip x), c, ?_, ?_, rfl⟩
      · refine (reads_whiskerRight _ _).2
          ⟨flip y, [], flip x ++ x, by simp [hy], rfl, rfl, ?_⟩
        exact (reads_caps _).2
          ⟨rfl, flip x, by simp [hx], by simp, rfl⟩
      · refine (reads_whiskerRight _ _).2
          ⟨flip y, flip x ++ x, flip x ++ y, by simp [hy], rfl, rfl, ?_⟩
        exact (reads_whiskerLeft _ _).2
          ⟨flip x, x, y, by simp [hx], rfl, rfl, hf⟩
    · refine (reads_whiskerLeft _ _).2
        ⟨flip x, y ++ flip y, [], by simp [hx], by simp, by simp, ?_⟩
      exact (reads_cups _).2 ⟨rfl, y, hy, rfl, rfl⟩

theorem reads_rightTranspose {X Y : List (Wire S)} {f : Diagram S}
    (hX : f.dom = X) (hY : f.cod = Y) {u v : List Flow} {w : Int} :
    Reads (rightTranspose X Y f) u v w ↔ ∃ x y c, Reads f x y c ∧ u = flip y
      ∧ v = flip x ∧ w = c + total x - total y := by
  have h₁ : (whiskerLeft (S := signature S) (duals Y) (caps X)).cod
      = (whiskerLeft (S := signature S) (duals Y)
        (whiskerRight (S := signature S) f (duals X))).dom := by
    rw [Monoidal.Diagram.cod_whiskerLeft, (caps_boundary _).2, ← hX]
    rfl
  have h₂ : (comp (whiskerLeft (S := signature S) (duals Y) (caps X))
      (whiskerLeft (S := signature S) (duals Y)
        (whiskerRight (S := signature S) f (duals X)))).cod
      = (whiskerRight (S := signature S) (cups (duals Y)) (duals X)).dom := by
    rw [Monoidal.Diagram.cod_comp h₁, Monoidal.Diagram.cod_whiskerLeft,
      Monoidal.Diagram.cod_whiskerRight, hY]
    show _ = (cups (duals Y)).dom ++ duals X
    rw [(cups_boundary _).1, duals_duals]
    exact (List.append_assoc _ _ _).symm
  rw [rightTranspose, reads_comp h₂]
  constructor
  · rintro ⟨m, ab, d, start, finish, rfl⟩
    rw [reads_comp h₁] at start
    obtain ⟨n, a, c, opened, middle, rfl⟩ := start
    obtain ⟨p, u', v', hp, rfl, rfl, capped⟩ :=
      (reads_whiskerLeft _ _).1 opened
    obtain ⟨rfl, e, he, rfl, rfl⟩ := (reads_caps _).1 capped
    obtain ⟨q, x', y', hq, ex, rfl, inner⟩ := (reads_whiskerLeft _ _).1 middle
    obtain ⟨r, x, y, hr, rfl, rfl, hf⟩ := (reads_whiskerRight _ _).1 inner
    have hx : e.length = x.length := by rw [he, hf.length.1, hX]
    obtain ⟨rfl, ex₁⟩ := List.append_inj ex (hp.trans hq.symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := e) ex₁ hx
    obtain ⟨s, y'', v'', hs, es, rfl, cupped⟩ :=
      (reads_whiskerRight _ _).1 finish
    rw [← List.append_assoc] at es
    obtain ⟨es', rfl⟩ := List.append_inj' es (by rw [hs, hr])
    obtain ⟨rfl, b, hb, eb, rfl⟩ := (reads_cups _).1 cupped
    rw [← es'] at eb
    obtain ⟨rfl, rfl⟩ := List.append_inj
      (show p ++ y = b ++ flip b by simpa using eb) (by rw [hp, hb])
    refine ⟨_, _, _, hf, by simp, rfl, by simp; omega⟩
  · rintro ⟨x, y, c, hf, rfl, rfl, rfl⟩
    have hx : x.length = X.length := hX ▸ hf.length.1
    have hy : y.length = Y.length := hY ▸ hf.length.2
    refine ⟨flip y ++ y ++ flip x, total x + c, total (flip y), ?_, ?_,
      by simp; omega⟩
    · rw [reads_comp h₁]
      refine ⟨flip y ++ x ++ flip x, total x, c, ?_, ?_, rfl⟩
      · refine (reads_whiskerLeft _ _).2
          ⟨flip y, [], x ++ flip x, by simp [hy], by simp, by simp, ?_⟩
        exact (reads_caps _).2 ⟨rfl, x, hx, rfl, rfl⟩
      · refine (reads_whiskerLeft _ _).2
          ⟨flip y, x ++ flip x, y ++ flip x, by simp [hy], by simp, by simp,
            ?_⟩
        exact (reads_whiskerRight _ _).2
          ⟨flip x, x, y, by simp [hx], rfl, rfl, hf⟩
    · refine (reads_whiskerRight _ _).2
        ⟨flip x, flip y ++ y, [], by simp [hx], rfl, rfl, ?_⟩
      exact (reads_cups _).2
        ⟨rfl, flip y, by simp [hy], by simp, rfl⟩

/-! ## The readings are an invariant of the free pivotal category -/

omit [DecidableEq S.Ob] in
theorem cod_of (b : Box S) : (of b).cod = b.cod := List.append_nil _

omit [DecidableEq S.Ob] in
/-- A turned box reads as the transposes of the box it turns. -/
theorem reads_turned (f : S.Box) (t : Bool) {u v : List Flow} {w : Int} :
    BoxReads (.box f (!t)) u v w ↔ ∃ x y, BoxReads (.box f t) x y 0
      ∧ u = flip y ∧ v = flip x ∧ w = 0 := by
  have dom : (Box.box f (!t)).dom.length = (Box.box f t).cod.length := by
    cases t <;> simp [Box.dom, Box.cod]
  have cod : (Box.box f (!t)).cod.length = (Box.box f t).dom.length := by
    cases t <;> simp [Box.dom, Box.cod]
  constructor
  · intro h
    cases h with
    | box _ _ hu hv h =>
      exact ⟨flip v, flip u,
        .box f t (by simp [hv, cod]) (by simp [hu, dom]) (by simp [h]),
        by simp, by simp, rfl⟩
  · rintro ⟨x, y, h, rfl, rfl, rfl⟩
    cases h with
    | box _ _ hx hy h =>
      exact .box f (!t) (by simp [hy, dom]) (by simp [hx, cod]) (by simp [h])

omit [DecidableEq S.Ob] in
theorem turned_boundary (f : S.Box) (t : Bool) :
    (Box.box f (!t)).dom = duals (Box.box f t).cod
      ∧ (Box.box f (!t)).cod = duals (Box.box f t).dom := by
  cases t <;> simp [Box.dom, Box.cod]

/-- Equal diagrams of the free pivotal category have the same boundary and the
same readings with the same weights. -/
theorem eqv_reads {f g : Diagram S} (h : Eqv f g) :
    f.dom = g.dom ∧ f.cod = g.cod
      ∧ ∀ u v w, Reads f u v w ↔ Reads g u v w := by
  induction h with
  | refl => exact ⟨rfl, rfl, fun _ _ _ => Iff.rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, fun u v w => (ih.2.2 u v w).symm⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1,
      fun u v w => (ih₁.2.2 u v w).trans (ih₂.2.2 u v w)⟩
  | @comp f f' g g' _ _ h ih₁ ih₂ =>
    have h' : f'.cod = g'.dom := by rw [← ih₁.2.1, ← ih₂.1, h]
    refine ⟨?_, ?_, fun u v w => ?_⟩
    · rw [Monoidal.Diagram.dom_comp h, Monoidal.Diagram.dom_comp h', ih₁.1]
    · rw [Monoidal.Diagram.cod_comp h, Monoidal.Diagram.cod_comp h', ih₂.2.1]
    · simp only [reads_comp h, reads_comp h', ih₁.2.2, ih₂.2.2]
  | @whiskerLeft Z f g _ ih =>
    refine ⟨congrArg (Z ++ ·) ih.1, ?_, fun u v w => ?_⟩
    · rw [Monoidal.Diagram.cod_whiskerLeft, Monoidal.Diagram.cod_whiskerLeft,
        ih.2.1]
    · simp only [reads_whiskerLeft, ih.2.2]
  | @whiskerRight Z f g _ ih =>
    refine ⟨congrArg (· ++ Z) ih.1, ?_, fun u v w => ?_⟩
    · rw [Monoidal.Diagram.cod_whiskerRight, Monoidal.Diagram.cod_whiskerRight,
        ih.2.1]
    · simp only [reads_whiskerRight, ih.2.2]
  | interchange f g =>
    have h₁ : (whiskerRight (S := signature S) f g.dom).cod
        = (whiskerLeft (S := signature S) f.cod g).dom :=
      Monoidal.Diagram.cod_whiskerRight _ _
    have h₂ : (whiskerLeft (S := signature S) f.dom g).cod
        = (whiskerRight (S := signature S) f g.cod).dom :=
      Monoidal.Diagram.cod_whiskerLeft _ _
    refine ⟨?_, ?_, fun u v w => ?_⟩
    · rw [Monoidal.Diagram.dom_comp h₁, Monoidal.Diagram.dom_comp h₂]
      rfl
    · rw [Monoidal.Diagram.cod_comp h₁, Monoidal.Diagram.cod_comp h₂,
        Monoidal.Diagram.cod_whiskerLeft, Monoidal.Diagram.cod_whiskerRight]
    · rw [reads_first_left, reads_first_right]
  | snake_left x =>
    have h : (whiskerRight (S := signature S) (of (.cap x)) [x]).cod
        = (whiskerLeft (S := signature S) [x] (of (.cup x.dual))).dom := by
      rw [Monoidal.Diagram.cod_whiskerRight]
      show [x, x.dual] ++ [x] = [x] ++ [x.dual, x.dual.dual]
      simp
    refine ⟨?_, ?_, fun u v w => ?_⟩
    · rw [Monoidal.Diagram.dom_comp h]; rfl
    · rw [Monoidal.Diagram.cod_comp h, Monoidal.Diagram.cod_whiskerLeft]; rfl
    rw [reads_comp h, reads_wires]
    constructor
    · rintro ⟨m, a, b, first, second, rfl⟩
      obtain ⟨p, u', v', hp, rfl, rfl, capped⟩ :=
        (reads_whiskerRight _ _).1 first
      rw [reads_of] at capped
      generalize eu : ([] : List Flow) = u'' at capped
      cases capped with
      | cap _ c =>
        subst eu
        obtain ⟨q, x', y', hq, e, rfl, cupped⟩ :=
          (reads_whiskerLeft _ _).1 second
        rw [reads_of] at cupped
        generalize ey : y' = y'' at cupped
        cases cupped with
        | cup _ d =>
          obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hq
          obtain ⟨d', rfl⟩ := List.length_eq_one_iff.1 hp
          simp at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          subst ey
          exact ⟨rfl, by simp, by simp; omega⟩
    · rintro ⟨hu, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hu
      refine ⟨[a, -a, a], a.1, (-a).1, ?_, ?_, by simp; omega⟩
      · exact (reads_whiskerRight _ _).2
          ⟨[a], [], [a, -a], rfl, rfl, rfl, reads_of.2 (.cap x a)⟩
      · refine (reads_whiskerLeft _ _).2
          ⟨[a], [-a, a], [], rfl, rfl, rfl, reads_of.2 ?_⟩
        simpa using BoxReads.cup (S := S) x.dual (-a)
  | snake_right x =>
    have h : (whiskerLeft (S := signature S) [x.dual] (of (.cap x))).cod
        = (whiskerRight (S := signature S) (of (.cup x.dual)) [x.dual]).dom := by
      rw [Monoidal.Diagram.cod_whiskerLeft]
      show [x.dual] ++ [x, x.dual] = [x.dual, x.dual.dual] ++ [x.dual]
      simp
    refine ⟨?_, ?_, fun u v w => ?_⟩
    · rw [Monoidal.Diagram.dom_comp h]; rfl
    · rw [Monoidal.Diagram.cod_comp h, Monoidal.Diagram.cod_whiskerRight]; rfl
    rw [reads_comp h, reads_wires]
    constructor
    · rintro ⟨m, a, b, first, second, rfl⟩
      obtain ⟨p, u', v', hp, rfl, rfl, capped⟩ :=
        (reads_whiskerLeft _ _).1 first
      rw [reads_of] at capped
      generalize eu : ([] : List Flow) = u'' at capped
      cases capped with
      | cap _ c =>
        subst eu
        obtain ⟨q, x', y', hq, e, rfl, cupped⟩ :=
          (reads_whiskerRight _ _).1 second
        rw [reads_of] at cupped
        generalize ey : y' = y'' at cupped
        cases cupped with
        | cup _ d =>
          obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hq
          obtain ⟨d', rfl⟩ := List.length_eq_one_iff.1 hp
          simp at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          subst ey
          exact ⟨rfl, by simp, by simp; omega⟩
    · rintro ⟨hu, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hu
      refine ⟨[a, -a, a], (-a).1, a.1, ?_, ?_, by simp; omega⟩
      · refine (reads_whiskerLeft _ _).2
          ⟨[a], [], [-a, a], rfl, rfl, rfl, reads_of.2 ?_⟩
        simpa using BoxReads.cap (S := S) x (-a)
      · refine (reads_whiskerRight _ _).2
          ⟨[a], [a, -a], [], rfl, rfl, rfl, reads_of.2 (.cup x.dual a)⟩
  | rotate_left f t =>
    have boundary := leftTranspose_boundary (X := (Box.box f t).dom)
      (f := of (.box f t)) rfl
      (cod_of (.box f t))
    refine ⟨(turned_boundary f t).1.trans boundary.1.symm,
      (cod_of (.box f (!t))).trans
        ((turned_boundary f t).2.trans boundary.2.symm), fun u v w => ?_⟩
    rw [reads_of, reads_turned,
      reads_leftTranspose (X := (Box.box f t).dom)
        (f := of (.box f t)) rfl (cod_of (.box f t))]
    constructor
    · rintro ⟨x, y, h, rfl, rfl, rfl⟩
      refine ⟨x, y, 0, reads_of.2 h, rfl, rfl, ?_⟩
      cases h with
      | box _ _ _ _ h => omega
    · rintro ⟨x, y, c, h, rfl, rfl, rfl⟩
      rw [reads_of] at h
      cases h with
      | box _ _ hx hy h =>
        exact ⟨x, y, .box f t hx hy h, rfl, rfl, by omega⟩
  | rotate_right f t =>
    have boundary := rightTranspose_boundary (X := (Box.box f t).dom)
      (f := of (.box f t)) rfl
      (cod_of (.box f t))
    refine ⟨(turned_boundary f t).1.trans boundary.1.symm,
      (cod_of (.box f (!t))).trans
        ((turned_boundary f t).2.trans boundary.2.symm), fun u v w => ?_⟩
    rw [reads_of, reads_turned,
      reads_rightTranspose (X := (Box.box f t).dom)
        (f := of (.box f t)) rfl (cod_of (.box f t))]
    constructor
    · rintro ⟨x, y, h, rfl, rfl, rfl⟩
      refine ⟨x, y, 0, reads_of.2 h, rfl, rfl, ?_⟩
      cases h with
      | box _ _ _ _ h => omega
    · rintro ⟨x, y, c, h, rfl, rfl, rfl⟩
      rw [reads_of] at h
      cases h with
      | box _ _ hx hy h =>
        exact ⟨x, y, .box f t hx hy h, rfl, rfl, by omega⟩

/-! ## The lower bound -/

omit [DecidableEq S.Ob] in
/-- No reading weighs more than the number of cups and caps. -/
theorem weight_le {f : Diagram S} {u v : List Flow} {w : Int}
    (h : Reads f u v w) : w ≤ f.bends := by
  have path : ∀ (ls : List (Layer (signature S))) u v w, Path ls u v w →
      w ≤ (ls.countP fun l => isBend (S := S) l.box : Nat) := by
    intro ls
    induction ls with
    | nil => intro u v w h; simp [h.2]
    | cons l ls ih =>
      rintro u v w ⟨m, a, b, ⟨_, _, _, _, _, _, _, _, box⟩, rest, rfl⟩
      have ha := box.weight_le
      have hb := ih _ _ _ rest
      rw [List.countP_cons]
      cases bend : isBend (S := S) l.box <;> simp [bend] at ha ⊢ <;> omega
  exact path _ _ _ _ h.2

/-- A diagram with a reading that weighs its number of cups and caps has the
fewest among the diagrams equal to it in the free pivotal category. -/
theorem optimal {f g : Diagram S} (h : Eqv f g) {u v : List Flow}
    (tight : Reads f u v f.bends) : f.bends ≤ g.bends := by
  exact_mod_cast weight_le (((eqv_reads h).2.2 u v _).1 tight)

end Diagram

end DisCoLean.Pivotal
