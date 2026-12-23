/-!
# A model of `Partial.decompose`

`discopy.double.monoidal.Partial.decompose` takes a staircase apart into its
boxes and identities: each step returns two staircases and an offset, and
`str` prints the diagram as the tree of these steps. This file transcribes it
at the level of the Python, on lists of wires with integer offsets, and
proves that it terminates and that each step recomposes to the same layers,
so that the tree evaluates back to the diagram, on the nose.

- A staircase `Stair` is a source and a list of layers, each one box with
  wires on its left and on its right, as the Python has after
  `to_staircases`. `whisker`, `fit`, `margins` and `strip` are the functions
  of the same names.
- `fit_split`: cutting the layers in two, stripping wires that no layer of
  each half touches, and fitting the halves back at the offset `c - a` gives
  the same staircase, when the strips leave no wire out. Every cut that
  `cuts` and `last_square` return is one of these, the margin cuts being
  splits before the first layer or after the last.
- `decompose` follows the Python's order of cuts. Whether two pieces are
  squares that share a full side, and whether a staircase is a square, are
  arguments `ok` and `sq`: the theorems hold for all of them, so they do not
  depend on how the Python tests squares, nor on the order it tries cuts in.
  The offset is kept even when it is that of a full side, which the Python
  prints as `>>` or `@` without one.
- `eval_decompose`: the tree evaluates back to the staircase, where
  `tensor` along `NW_SE` fits the second piece first, as in the Python.

The parsing of the string is not modelled, and neither are colours: a wire
is a label with a kind, horizontal or not, which only `cuts` reads.
-/

namespace DisCoLean.Double.Print

universe u

/-- The cut `w[a:len(w) - b]` of a list. -/
def cut {α : Type u} (w : List α) (a b : Nat) : List α := (w.take (w.length - b)).drop a

section Lists

variable {α : Type u}

theorem take_append_left (x m : List α) (a : Nat) (ha : a ≤ x.length) :
    (x ++ m).take a = x.take a := by
  rw [List.take_append, Nat.sub_eq_zero_of_le ha, List.take_zero, List.append_nil]

theorem drop_append_right (m y : List α) (b : Nat) (hb : b ≤ y.length) :
    (m ++ y).drop ((m ++ y).length - b) = y.drop (y.length - b) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
  congr 1; simp; omega

theorem cut_append (x m y : List α) (a b : Nat) (ha : a ≤ x.length) (hb : b ≤ y.length) :
    cut (x ++ m ++ y) a b = x.drop a ++ m ++ y.take (y.length - b) := by
  have e : (x ++ m ++ y).take ((x ++ m ++ y).length - b) = x ++ m ++ y.take (y.length - b) := by
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    congr 2; simp; omega
  unfold cut; rw [e, List.append_assoc, List.drop_append_of_le_length ha, List.append_assoc]

theorem length_cut (w : List α) (a b : Nat) : (cut w a b).length = w.length - b - a := by
  simp [cut]

theorem getElem_cut (w : List α) (a b i : Nat) (h : i < (cut w a b).length) :
    (cut w a b)[i] = w[a + i]'(by rw [length_cut] at h; omega) := by
  simp [cut, List.getElem_drop, List.getElem_take]

theorem take_cut_drop (w : List α) (a b : Nat) (h : a + b ≤ w.length) :
    w.take a ++ cut w a b ++ w.drop (w.length - b) = w := by
  unfold cut
  have e : w.take a = (w.take (w.length - b)).take a := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [e, List.take_append_drop, List.take_append_drop]

theorem cut_take (w : List α) (a c d : Nat) (h : a = 0 ∨ c = 0) (h1 : a + d ≤ w.length)
    (h2 : c + d ≤ w.length) : (cut w c d).take a = w.take a := by
  apply List.ext_getElem
  · simp [length_cut]; omega
  · intro i h3 h4
    rw [List.getElem_take, getElem_cut, List.getElem_take]
    rcases h with h | h <;> subst h
    · simp at h3
    · simp

theorem cut_drop (w : List α) (a b c d : Nat) (h : a = 0 ∨ c = 0) (h' : b = 0 ∨ d = 0)
    (h1 : a + d ≤ w.length) (h2 : b + c ≤ w.length) (h3 : a + b ≤ w.length)
    (h4 : c + d ≤ w.length) :
    (cut w c d).drop (a + min ((cut w c d).length - a) ((cut w a b).length - c))
      = w.drop (w.length - b) := by
  apply List.ext_getElem
  · simp only [List.length_drop, length_cut]; omega
  · intro i h5 h6
    rw [List.getElem_drop, getElem_cut, List.getElem_drop]
    congr 1; simp only [length_cut] at *; simp only [List.length_drop, length_cut] at h5; omega

end Lists

/-- Wires with a kind, horizontal or not, and boxes with a list of wires as
domain and as codomain. -/
structure Sig where
  Wire : Type u
  Box : Type u
  dom : Box → List Wire
  cod : Box → List Wire
  horizontal : Wire → Bool

variable {S : Sig.{u}}

variable (S) in
/-- A layer: one box, with wires on its left and on its right. -/
structure Layer where
  left : List S.Wire
  box : S.Box
  right : List S.Wire

namespace Layer

def src (l : Layer S) : List S.Wire := l.left ++ S.dom l.box ++ l.right
def tgt (l : Layer S) : List S.Wire := l.left ++ S.cod l.box ++ l.right

/-- More wires on either side. -/
def whisker (u v : List S.Wire) (l : Layer S) : Layer S := ⟨u ++ l.left, l.box, l.right ++ v⟩

/-- The layer without its first `a` and last `b` wires. -/
def strip (a b : Nat) (l : Layer S) : Layer S :=
  ⟨l.left.drop a, l.box, l.right.take (l.right.length - b)⟩

/-- The first `a` and the last `b` wires of a layer that its box does not
touch are those of its source, and of its target. -/
theorem take_drop {l : Layer S} {a b : Nat} (h : a ≤ l.left.length ∧ b ≤ l.right.length)
    (m : List S.Wire) :
    (l.left ++ m ++ l.right).take a = l.left.take a
      ∧ (l.left ++ m ++ l.right).drop ((l.left ++ m ++ l.right).length - b)
        = l.right.drop (l.right.length - b) :=
  ⟨by rw [List.append_assoc]; exact take_append_left _ _ _ h.1, drop_append_right _ _ _ h.2⟩

theorem whisker_strip (l : Layer S) {a b : Nat} (h : a ≤ l.left.length ∧ b ≤ l.right.length) :
    whisker (l.left.take a) (l.right.drop (l.right.length - b)) (strip a b l) = l := by
  cases l; simp [whisker, strip, List.take_append_drop]

theorem src_strip (l : Layer S) {a b : Nat} (h : a ≤ l.left.length ∧ b ≤ l.right.length) :
    (strip a b l).src = cut l.src a b := (cut_append _ _ _ a b h.1 h.2).symm

theorem tgt_strip (l : Layer S) {a b : Nat} (h : a ≤ l.left.length ∧ b ≤ l.right.length) :
    (strip a b l).tgt = cut l.tgt a b := (cut_append _ _ _ a b h.1 h.2).symm

end Layer

/-- The wires after a list of layers that starts at `w`. -/
def endOf : List S.Wire → List (Layer S) → List S.Wire
  | w, [] => w
  | _, l :: L => endOf l.tgt L

/-- The target of each layer is the source of the next. -/
def Chain : List S.Wire → List (Layer S) → Prop
  | _, [] => True
  | w, l :: L => l.src = w ∧ Chain l.tgt L

variable (S) in
/-- A staircase: a source and a list of layers, `Staircase` in the Python
once each layer has one box. -/
structure Stair where
  dom : List S.Wire
  layers : List (Layer S)

namespace Stair

def cod (s : Stair S) : List S.Wire := endOf s.dom s.layers

/-- The layers compose. -/
def Wf (s : Stair S) : Prop := Chain s.dom s.layers

/-- The identity, with no layer. -/
def id (w : List S.Wire) : Stair S := ⟨w, []⟩

/-- The layers of one then the other, `>>` of staircases. -/
def comp (s t : Stair S) : Stair S := ⟨s.dom, s.layers ++ t.layers⟩

/-- The first `k` layers, `inside[:k]`. -/
def take (k : Nat) (s : Stair S) : Stair S := ⟨s.dom, s.layers.take k⟩

/-- The layers after the first `k`, `inside[k:]`. -/
def drop (k : Nat) (s : Stair S) : Stair S := ⟨endOf s.dom (s.layers.take k), s.layers.drop k⟩

theorem comp_take_drop (s : Stair S) (k : Nat) : (s.take k).comp (s.drop k) = s := by
  cases s; simp [comp, take, drop]

theorem wf_take_drop {s : Stair S} (hs : s.Wf) (k : Nat) : (s.take k).Wf ∧ (s.drop k).Wf := by
  obtain ⟨w, L⟩ := s
  unfold Wf at *; simp only [take, drop]
  induction L generalizing w k with
  | nil => simp [Chain]
  | cons l L ih =>
    cases k with
    | zero => exact ⟨trivial, hs⟩
    | succ k =>
      have := ih (w := l.tgt) (k := k) hs.2
      exact ⟨⟨hs.1, this.1⟩, this.2⟩

end Stair

/-- `whisker(u, s, v)`: wires on either side of a staircase. -/
def whisker (u : List S.Wire) (s : Stair S) (v : List S.Wire) : Stair S :=
  ⟨u ++ s.dom ++ v, s.layers.map (Layer.whisker u v)⟩

/-- `strip(s, a, b)`: the staircase without its first `a` and last `b`
wires, the inverse of `whisker` when no layer touches them. -/
def strip (s : Stair S) (a b : Nat) : Stair S :=
  ⟨cut s.dom a b, s.layers.map (Layer.strip a b)⟩

/-- `fit(first, second, start)`: `second` below `first`, starting `start`
wires along the target of `first`, or `-start` wires before it, each
whiskered by the wires of the other that stick out. -/
def fit (first second : Stair S) (start : Int) : Stair S :=
  let above := first.cod
  let below := second.dom
  let i := (-start).toNat
  let j := start.toNat
  let n := min (below.length - i) (above.length - j)
  (whisker (below.take i) first (below.drop (i + n))).comp
    (whisker (above.take j) second (above.drop (j + n)))

/-- The least of a list, `d` when it is empty. -/
def minOr (d : Nat) : List Nat → Nat
  | [] => d
  | [x] => x
  | x :: xs => min x (minOr d xs)

theorem minOr_le (d : Nat) : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → minOr d xs ≤ x
  | [_], _, h => by simp at h; subst h; simp [minOr]
  | y :: z :: zs, x, h => by
    simp only [minOr]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minOr_le d h)

/-- `margins(s)`: how many wires on the left and on the right no layer
touches, all of them for an identity. -/
def margins (s : Stair S) : Nat × Nat :=
  (minOr s.dom.length (s.layers.map (·.left.length)),
    minOr s.dom.length (s.layers.map (·.right.length)))

/-- No layer touches the first `a` nor the last `b` wires, and there are as
many. -/
def Margin (s : Stair S) (a b : Nat) : Prop :=
  (∀ l ∈ s.layers, a ≤ l.left.length ∧ b ≤ l.right.length) ∧ a + b ≤ s.dom.length

theorem margin_le {s : Stair S} {a b a' b' : Nat} (h : Margin s a b) (ha : a' ≤ a)
    (hb : b' ≤ b) : Margin s a' b' :=
  ⟨fun l hl => ⟨Nat.le_trans ha (h.1 l hl).1, Nat.le_trans hb (h.1 l hl).2⟩, by have := h.2; omega⟩

section Strip

variable {a b : Nat}

/-- Down a chain of layers that do not touch them, the first `a` and last
`b` wires stay the same, and stripping them commutes with the chain. -/
theorem chain_strip : ∀ (L : List (Layer S)) (w : List S.Wire), Chain w L →
    (∀ l ∈ L, a ≤ l.left.length ∧ b ≤ l.right.length) → a + b ≤ w.length →
    Chain (cut w a b) (L.map (Layer.strip a b))
      ∧ endOf (cut w a b) (L.map (Layer.strip a b)) = cut (endOf w L) a b
      ∧ (endOf w L).take a = w.take a
      ∧ (endOf w L).drop ((endOf w L).length - b) = w.drop (w.length - b)
      ∧ a + b ≤ (endOf w L).length
      ∧ (L.map (Layer.strip a b)).map (Layer.whisker (w.take a) (w.drop (w.length - b))) = L
  | [], w, _, _, h => ⟨trivial, rfl, rfl, rfl, h, rfl⟩
  | l :: L, w, hc, hL, _ => by
    have hl := hL l (List.mem_cons_self ..)
    have hs := Layer.take_drop hl (S.dom l.box)
    have ht := Layer.take_drop hl (S.cod l.box)
    have hw : w = l.left ++ S.dom l.box ++ l.right := hc.1.symm
    have hlen : a + b ≤ l.tgt.length := by
      simp only [Layer.tgt, List.length_append]; omega
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ :=
      chain_strip L l.tgt hc.2 (fun l' h => hL l' (List.mem_cons_of_mem _ h)) hlen
    subst hw
    refine ⟨⟨(Layer.src_strip l hl).trans rfl, ?_⟩, ?_, ?_, ?_, c5, ?_⟩
    · rw [Layer.tgt_strip l hl]; exact c1
    · show endOf (Layer.strip a b l).tgt _ = _
      rw [Layer.tgt_strip l hl]; exact c2
    · show (endOf l.tgt L).take a = _
      rw [c3]; exact ht.1.trans hs.1.symm
    · show (endOf l.tgt L).drop ((endOf l.tgt L).length - b) = _
      rw [c4]; exact ht.2.trans hs.2.symm
    · simp only [List.map_cons]
      congr 1
      · rw [hs.1, hs.2]; exact Layer.whisker_strip l hl
      · have e1 : l.tgt.take a = (l.left ++ S.dom l.box ++ l.right).take a := ht.1.trans hs.1.symm
        have e2 : l.tgt.drop (l.tgt.length - b)
            = (l.left ++ S.dom l.box ++ l.right).drop
              ((l.left ++ S.dom l.box ++ l.right).length - b) := ht.2.trans hs.2.symm
        rw [← e1, ← e2]; exact c6

/-- Whiskering undoes `strip`. -/
theorem whisker_strip {s : Stair S} (hs : s.Wf) (hm : Margin s a b) :
    whisker (s.dom.take a) (strip s a b) (s.dom.drop (s.dom.length - b)) = s := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := chain_strip s.layers s.dom hs hm.1 hm.2
  cases s
  simp only [whisker, strip, Stair.mk.injEq]
  exact ⟨take_cut_drop _ _ _ hm.2, c6⟩

theorem strip_wf {s : Stair S} (hs : s.Wf) (hm : Margin s a b) : (strip s a b).Wf :=
  (chain_strip s.layers s.dom hs hm.1 hm.2).1

theorem cod_strip {s : Stair S} (hs : s.Wf) (hm : Margin s a b) :
    (strip s a b).cod = cut s.cod a b :=
  (chain_strip s.layers s.dom hs hm.1 hm.2).2.1

theorem cod_take {s : Stair S} (hs : s.Wf) (hm : Margin s a b) : s.cod.take a = s.dom.take a :=
  (chain_strip s.layers s.dom hs hm.1 hm.2).2.2.1

theorem cod_drop {s : Stair S} (hs : s.Wf) (hm : Margin s a b) :
    s.cod.drop (s.cod.length - b) = s.dom.drop (s.dom.length - b) :=
  (chain_strip s.layers s.dom hs hm.1 hm.2).2.2.2.1

theorem cod_length {s : Stair S} (hs : s.Wf) (hm : Margin s a b) : a + b ≤ s.cod.length :=
  (chain_strip s.layers s.dom hs hm.1 hm.2).2.2.2.2.1

end Strip

/-- Cutting the layers in two, stripping wires that no layer of each half
touches, and fitting the halves back at the offset `c - a` gives the same
staircase, when the strips leave no wire out: one of `a` and `c` is zero, one
of `b` and `d` is, and the strips of the two halves do not overlap. -/
theorem fit_split {s : Stair S} (hs : s.Wf) (k : Nat) {a b c d : Nat}
    (hF : Margin (s.take k) a b) (hG : Margin (s.drop k) c d)
    (h : a = 0 ∨ c = 0) (h' : b = 0 ∨ d = 0)
    (h1 : a + d ≤ (s.take k).cod.length) (h2 : b + c ≤ (s.take k).cod.length) :
    fit (strip (s.take k) a b) (strip (s.drop k) c d) ((c : Int) - a) = s := by
  obtain ⟨wF, wG⟩ := Stair.wf_take_drop hs k
  have hab : a + b ≤ (s.take k).cod.length := cod_length wF hF
  have hcd : c + d ≤ (s.take k).cod.length := hG.2
  have hi : (-((c : Int) - a)).toNat = a := by rcases h with h | h <;> subst h <;> simp
  have hj : ((c : Int) - a).toNat = c := by rcases h with h | h <;> subst h <;> simp
  have e1 : (cut (s.take k).cod c d).take a = (s.take k).dom.take a :=
    (cut_take _ a c d h h1 hcd).trans (cod_take wF hF)
  have e2 : (cut (s.take k).cod c d).drop
      (a + min ((cut (s.take k).cod c d).length - a) ((cut (s.take k).cod a b).length - c))
      = (s.take k).dom.drop ((s.take k).dom.length - b) :=
    (cut_drop _ a b c d h h' h1 h2 hab hcd).trans (cod_drop wF hF)
  have e3 : (cut (s.take k).cod a b).take c = (s.drop k).dom.take c :=
    cut_take _ c a b h.symm (by omega) hab
  have e4 : (cut (s.take k).cod a b).drop
      (c + min ((cut (s.take k).cod c d).length - a) ((cut (s.take k).cod a b).length - c))
      = (s.drop k).dom.drop ((s.drop k).dom.length - d) := by
    rw [Nat.min_comm]; exact cut_drop _ c d a b h.symm h'.symm (by omega) (by omega) hcd hab
  unfold fit
  have hd : (strip (s.drop k) c d).dom = cut (s.take k).cod c d := rfl
  rw [cod_strip wF hF, hi, hj, hd]
  simp only []
  rw [e1, e2, e3, e4, whisker_strip wF hF, whisker_strip wG hG, Stair.comp_take_drop]

end DisCoLean.Double.Print
