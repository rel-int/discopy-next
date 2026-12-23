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
diagrams equal to it in the free pivotal category, `Eqv.reads`, since the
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
  | nil => simp [Path]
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
  simp only [List.length_append, Layer.dom, Layer.cod, hp, hq, hx, hy]
  exact ⟨rfl, rfl⟩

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
    (h : f.Reads u v w) :
    u.length = f.dom.length ∧ v.length = f.cod.length :=
  ⟨h.1, path_length h.2 f.composable h.1⟩

theorem path_whiskerLeft (Z : List (Wire S))
    {ls : List (Layer (signature S))} {p u v : List Flow} {w : Int}
    (hp : p.length = Z.length) :
    Path (ls.map (Layer.whiskerLeft (S := signature S) Z)) (p ++ u) v w
      ↔ ∃ v', v = p ++ v' ∧ Path ls u v' w := by
  induction ls generalizing u w with
  | nil => simp [Path]
  | cons l ls ih =>
    have layer : ∀ m a, LayerReads (Layer.whiskerLeft (S := signature S) Z l)
        (p ++ u) m a ↔ ∃ m', m = p ++ m' ∧ LayerReads l u m' a := by
      intro m a
      constructor
      · rintro ⟨q, x, y, r, hu, rfl, hq, hr, hb⟩
        simp only [Layer.whiskerLeft, List.length_append] at hq hr
        have split : q = p ++ q.drop p.length ∧ u = q.drop p.length ++ x ++ r := by
          rw [List.append_assoc, List.append_eq_append_iff] at hu
          rcases hu with ⟨c, rfl, rfl⟩ | ⟨c, rfl, h⟩
          · simp
          · have : c = [] := List.eq_nil_of_length_eq_zero (by
              simp at hq; omega)
            subst this
            simp at h ⊢
            exact h.symm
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
  | nil => simp [Path]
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

theorem reads_wires {X : List (Wire S)} {u v : List Flow} {w : Int} :
    (wires X).Reads u v w ↔ u.length = X.length ∧ v = u ∧ w = 0 := Iff.rfl

theorem reads_of {b : Box S} {u v : List Flow} {w : Int} :
    (of b).Reads u v w ↔ BoxReads b u v w := by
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
    {w : Int} : (comp f g).Reads u v w
      ↔ ∃ m a b, f.Reads u m a ∧ g.Reads m v b ∧ w = a + b := by
  unfold Reads
  rw [Monoidal.Diagram.dom_comp h, Monoidal.Diagram.inside_comp h, path_append]
  constructor
  · rintro ⟨hu, m, a, b, hf, hg, rfl⟩
    have hm := Reads.length (f := f) ⟨hu, hf⟩
    exact ⟨m, a, b, ⟨hu, hf⟩, ⟨h ▸ hm.2, hg⟩, rfl⟩
  · rintro ⟨m, a, b, ⟨hu, hf⟩, ⟨-, hg⟩, rfl⟩
    exact ⟨hu, m, a, b, hf, hg, rfl⟩

theorem reads_whiskerLeft (Z : List (Wire S)) (f : Diagram S)
    {u v : List Flow} {w : Int} :
    (whiskerLeft (S := signature S) Z f).Reads u v w
      ↔ ∃ p u' v', p.length = Z.length ∧ u = p ++ u' ∧ v = p ++ v'
        ∧ f.Reads u' v' w := by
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
    rw [List.length_append, List.length_append]
    exact congrArg₂ _ hp hu

theorem reads_whiskerRight (Z : List (Wire S)) (f : Diagram S)
    {u v : List Flow} {w : Int} :
    (whiskerRight (S := signature S) f Z).Reads u v w
      ↔ ∃ p u' v', p.length = Z.length ∧ u = u' ++ p ∧ v = v' ++ p
        ∧ f.Reads u' v' w := by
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
    rw [List.length_append, List.length_append]
    exact congrArg₂ _ hu hp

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
    (cups xs).Reads u v w ↔ v = []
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
    (caps xs).Reads u v w ↔ u = []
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

end Diagram

end DisCoLean.Pivotal
