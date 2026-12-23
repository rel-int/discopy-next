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
- `fits_decompose`: every fit of the tree is defined in the Python, its
  offset in range and its two pieces agreeing on the seam, so evaluating the
  printed string raises no `AxiomError`.
- Two `#guard`s check that the model prints the Python's trees on
  `f @ g >> h` and `W @ f` when every wire is vertical.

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

/-- The Python's `fit(first, second, start)` raises unless the offset is
between `-len(second.dom)` and `len(first.cod)`, and `>>` raises unless the
two whiskered staircases agree on the seam. -/
def Fits (first second : Stair S) (start : Int) : Prop :=
  -(second.dom.length : Int) ≤ start ∧ start ≤ first.cod.length ∧
    let above := first.cod
    let below := second.dom
    let i := (-start).toNat
    let j := start.toNat
    let n := min (below.length - i) (above.length - j)
    (whisker (below.take i) first (below.drop (i + n))).cod
      = (whisker (above.take j) second (above.drop (j + n))).dom

theorem endOf_whisker (u v : List S.Wire) : ∀ (w : List S.Wire) (L : List (Layer S)),
    endOf (u ++ w ++ v) (L.map (Layer.whisker u v)) = u ++ endOf w L ++ v
  | _, [] => rfl
  | _, l :: L => by
    have e : (Layer.whisker u v l).tgt = u ++ l.tgt ++ v := by
      simp [Layer.whisker, Layer.tgt, List.append_assoc]
    simp only [List.map_cons, endOf, e]
    exact endOf_whisker u v l.tgt L

theorem cod_whisker (u : List S.Wire) (s : Stair S) (v : List S.Wire) :
    (whisker u s v).cod = u ++ s.cod ++ v :=
  endOf_whisker u v s.dom s.layers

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

/-- The fit of `fit_split` is defined in the Python: its offset is in
range and the two halves agree on the seam, which is the target of the first
half. -/
theorem fits_split {s : Stair S} (hs : s.Wf) (k : Nat) {a b c d : Nat}
    (hF : Margin (s.take k) a b) (hG : Margin (s.drop k) c d)
    (h : a = 0 ∨ c = 0) (h' : b = 0 ∨ d = 0)
    (h1 : a + d ≤ (s.take k).cod.length) (h2 : b + c ≤ (s.take k).cod.length) :
    Fits (strip (s.take k) a b) (strip (s.drop k) c d) ((c : Int) - a) := by
  obtain ⟨wF, wG⟩ := Stair.wf_take_drop hs k
  have hab : a + b ≤ (s.take k).cod.length := cod_length wF hF
  have hcd : c + d ≤ (s.take k).cod.length := hG.2
  have hi : (-((c : Int) - a)).toNat = a := by rcases h with h | h <;> subst h <;> simp
  have hj : ((c : Int) - a).toNat = c := by rcases h with h | h <;> subst h <;> simp
  have hd : (strip (s.drop k) c d).dom = cut (s.take k).cod c d := rfl
  unfold Fits
  rw [cod_strip wF hF, hi, hj, hd, length_cut, length_cut]
  refine ⟨by rcases h with h | h <;> subst h <;> omega,
    by rcases h with h | h <;> subst h <;> omega, ?_⟩
  simp only []
  rw [cod_whisker, cod_strip wF hF, cut_take _ a c d h h1 hcd,
    cut_drop _ a b c d h h' h1 h2 hab hcd, take_cut_drop _ _ _ hab]
  show _ = _ ++ cut (s.take k).cod c d ++ _
  rw [cut_take _ c a b h.symm (by omega) hab, Nat.min_comm,
    cut_drop _ c d a b h.symm h'.symm (by omega) (by omega) hcd hab, take_cut_drop _ _ _ hcd]

section Margins

theorem minOr_mem (d : Nat) : ∀ {xs : List Nat}, xs ≠ [] → minOr d xs ∈ xs
  | [_], _ => by simp [minOr]
  | x :: y :: zs, _ => by
    simp only [minOr]
    rcases Nat.le_total x (minOr d (y :: zs)) with h | h
    · rw [Nat.min_eq_left h]; exact List.mem_cons_self ..
    · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem _ (minOr_mem d (List.cons_ne_nil _ _))

theorem margins_le {s : Stair S} {l : Layer S} (h : l ∈ s.layers) :
    (margins s).1 ≤ l.left.length ∧ (margins s).2 ≤ l.right.length :=
  ⟨minOr_le _ (List.mem_map_of_mem h), minOr_le _ (List.mem_map_of_mem (f := (·.right.length)) h)⟩

/-- The margins of a staircase with layers are margins. -/
theorem margins_spec {s : Stair S} (hs : s.Wf) (h : s.layers ≠ []) :
    Margin s (margins s).1 (margins s).2 := by
  refine ⟨fun l hl => margins_le hl, ?_⟩
  obtain ⟨w, L⟩ := s
  cases L with
  | nil => exact absurd rfl h
  | cons l L =>
    have h1 := margins_le (s := ⟨w, l :: L⟩) (List.mem_cons_self ..)
    have hw : w.length = l.left.length + (S.dom l.box).length + l.right.length := by
      have e : l.src = w := hs.1
      rw [← e]; simp [Layer.src]; omega
    show _ ≤ w.length
    omega

/-- A layer that touches the first wire when the margins are zero. -/
theorem margins_zero {s : Stair S} (h : s.layers ≠ []) :
    (∃ l ∈ s.layers, (margins s).1 = l.left.length)
      ∧ ∃ l ∈ s.layers, (margins s).2 = l.right.length := by
  have h1 := minOr_mem s.dom.length (xs := s.layers.map (·.left.length)) (by simpa using h)
  have h2 := minOr_mem s.dom.length (xs := s.layers.map (·.right.length)) (by simpa using h)
  obtain ⟨l, hl, e⟩ := List.mem_map.1 h1
  obtain ⟨l', hl', e'⟩ := List.mem_map.1 h2
  exact ⟨⟨l, hl, e.symm⟩, ⟨l', hl', e'.symm⟩⟩

end Margins

/-! ## The decomposition -/

/-- The wires on the sides of the layers, which `strip` takes away. -/
def width (s : Stair S) : Nat := (s.layers.map fun l => l.left.length + l.right.length).sum

theorem width_strip {s : Stair S} {a b : Nat}
    (h : ∀ l ∈ s.layers, a ≤ l.left.length ∧ b ≤ l.right.length) :
    width (strip s a b) + (a + b) * s.layers.length = width s := by
  obtain ⟨w, L⟩ := s
  simp only [width, strip] at *
  induction L with
  | nil => simp
  | cons l L ih =>
    have hl := h l (List.mem_cons_self ..)
    have := ih (fun l' h' => h l' (List.mem_cons_of_mem _ h'))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Layer.strip, List.length_drop,
      List.length_take, Nat.mul_succ] at *
    omega

/-- The order `decompose` goes down: fewer layers, or as many and fewer wires
on their sides. -/
def Smaller (f s : Stair S) : Prop :=
  Prod.Lex (· < ·) (· < ·) (f.layers.length, width f) (s.layers.length, width s)

theorem smaller_of_length {f s : Stair S} (h : f.layers.length < s.layers.length) : Smaller f s :=
  Prod.Lex.left _ _ h

theorem smaller_strip {s : Stair S} {a b : Nat}
    (h : ∀ l ∈ s.layers, a ≤ l.left.length ∧ b ≤ l.right.length) (hne : s.layers ≠ [])
    (hab : a + b ≠ 0) : Smaller (strip s a b) s := by
  have e := width_strip h
  have hlen : (strip s a b).layers.length = s.layers.length := by simp [strip]
  have : 0 < s.layers.length := List.length_pos_iff.2 hne
  unfold Smaller; rw [hlen]
  exact Prod.Lex.right _ (by
    have : 0 < (a + b) * s.layers.length := Nat.mul_pos (by omega) this
    omega)

theorem smaller_strip_take {s : Stair S} {k : Nat} (a b : Nat) (hk : k < s.layers.length) :
    Smaller (strip (s.take k) a b) s :=
  smaller_of_length (by simp [strip, Stair.take]; omega)

theorem smaller_strip_drop {s : Stair S} {k : Nat} (a b : Nat) (hk : 0 < k)
    (hs : 0 < s.layers.length) : Smaller (strip (s.drop k) a b) s :=
  smaller_of_length (by simp [strip, Stair.drop]; omega)

theorem smaller_id {s : Stair S} (w : List S.Wire) (hs : 0 < s.layers.length) :
    Smaller (Stair.id w) s :=
  smaller_of_length hs

/-- A cut, as arguments of `fit`, is good for `s` when its two pieces are
well formed, smaller, and fit back to `s`. -/
def Good (s : Stair S) (c : Stair S × Stair S × Int) : Prop :=
  c.1.Wf ∧ c.2.1.Wf ∧ fit c.1 c.2.1 c.2.2 = s ∧ Fits c.1 c.2.1 c.2.2

/-- `fit_split` with the pieces given by equations. -/
theorem good_split {s : Stair S} (hs : s.Wf) (k : Nat) {a b c d : Nat} {f g : Stair S}
    {start : Int} (hF : Margin (s.take k) a b) (hG : Margin (s.drop k) c d)
    (h : a = 0 ∨ c = 0) (h' : b = 0 ∨ d = 0)
    (h1 : a + d ≤ (s.take k).cod.length) (h2 : b + c ≤ (s.take k).cod.length)
    (ef : f = strip (s.take k) a b) (eg : g = strip (s.drop k) c d)
    (es : start = (c : Int) - a) : Good s (f, g, start) := by
  obtain ⟨wF, wG⟩ := Stair.wf_take_drop hs k
  subst ef eg es
  exact ⟨strip_wf wF hF, strip_wf wG hG, fit_split hs k hF hG h h' h1 h2,
    fits_split hs k hF hG h h' h1 h2⟩

theorem take_zero (s : Stair S) : s.take 0 = Stair.id s.dom := by simp [Stair.take, Stair.id]
theorem drop_zero (s : Stair S) : s.drop 0 = s := by cases s; simp [Stair.drop, endOf]
theorem take_length (s : Stair S) : s.take s.layers.length = s := by cases s; simp [Stair.take]
theorem drop_length (s : Stair S) : s.drop s.layers.length = Stair.id s.cod := by
  cases s; simp [Stair.drop, Stair.id, Stair.cod]

theorem strip_id (w : List S.Wire) (a b : Nat) : strip (Stair.id w) a b = Stair.id (cut w a b) :=
  rfl

theorem cut_zero_left {α : Type u} (w : List α) (b : Nat) (h : b ≤ w.length) :
    cut w 0 (w.length - b) = w.take b := by
  simp only [cut, List.drop_zero]; congr 1; omega

theorem cut_zero_right {α : Type u} (w : List α) (a : Nat) : cut w a 0 = w.drop a := by
  simp [cut]

/-- A cut is valid for `s` when its pieces are smaller, and good when `s` is
well formed. -/
def Valid (s : Stair S) (c : Stair S × Stair S × Int) : Prop :=
  Smaller c.1 s ∧ Smaller c.2.1 s ∧ (s.Wf → Good s c)

/-- The cuts along wires that no layer touches, which `cuts` yields first. -/
def marginCuts (s : Stair S) : List (Stair S × Stair S × Int) :=
  if (margins s).1 ≠ 0 then
    [(Stair.id (s.dom.take (margins s).1), strip s (margins s).1 0, ((margins s).1 : Int)),
      (strip s (margins s).1 0, Stair.id (s.dom.take (margins s).1), -((margins s).1 : Int))]
  else if (margins s).2 ≠ 0 then
    [(strip s 0 (margins s).2, Stair.id (s.dom.drop (s.dom.length - (margins s).2)),
        ((strip s 0 (margins s).2).cod.length : Int)),
      (Stair.id (s.dom.drop (s.dom.length - (margins s).2)), strip s 0 (margins s).2,
        -((strip s 0 (margins s).2).dom.length : Int))]
  else []

theorem marginCuts_valid {s : Stair S} (hne : s.layers ≠ []) {c : Stair S × Stair S × Int}
    (hc : c ∈ marginCuts s) : Valid s c := by
  have hpos : 0 < s.layers.length := List.length_pos_iff.2 hne
  have hle : ∀ l ∈ s.layers, (margins s).1 ≤ l.left.length ∧ (margins s).2 ≤ l.right.length :=
    fun l hl => margins_le hl
  have hL : ∀ l ∈ s.layers, (margins s).1 ≤ l.left.length ∧ 0 ≤ l.right.length :=
    fun l hl => ⟨(hle l hl).1, Nat.zero_le _⟩
  have hR : ∀ l ∈ s.layers, 0 ≤ l.left.length ∧ (margins s).2 ≤ l.right.length :=
    fun l hl => ⟨Nat.zero_le _, (hle l hl).2⟩
  unfold marginCuts at hc
  split at hc
  · rename_i h0
    have hsm := smaller_strip hL hne (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with hc | hc <;> subst hc
    · refine ⟨smaller_id _ hpos, hsm, fun hs => ?_⟩
      have hm := margins_spec hs hne
      have := hm.2
      refine good_split hs 0 (a := 0) (b := s.dom.length - (margins s).1) (c := (margins s).1)
        (d := 0) ⟨by simp [Stair.take], by simp [Stair.take]⟩
        (by rw [drop_zero]; exact margin_le hm (Nat.le_refl _) (Nat.zero_le _))
        (Or.inl rfl) (Or.inr rfl) (by simp) (by simp [Stair.take, Stair.cod, endOf]; omega)
        ?_ (by rw [drop_zero]) (by simp)
      rw [take_zero, strip_id, cut_zero_left _ _ (by have := hm.2; omega)]
    · refine ⟨hsm, smaller_id _ hpos, fun hs => ?_⟩
      have hm := margins_spec hs hne
      have hm0 : Margin s (margins s).1 0 := margin_le hm (Nat.le_refl _) (Nat.zero_le _)
      have hc := cod_length hs hm0
      refine good_split hs s.layers.length (a := (margins s).1) (b := 0) (c := 0)
        (d := s.cod.length - (margins s).1) (by rw [take_length]; exact hm0)
        ⟨by simp [drop_length, Stair.id], by simp [drop_length, Stair.id]⟩
        (Or.inr rfl) (Or.inl rfl) (by rw [take_length]; omega) (by simp)
        (by rw [take_length]) ?_ (by simp)
      rw [drop_length, strip_id, cut_zero_left _ _ (by omega), cod_take hs hm0]
  · rename_i h0
    split at hc
    · rename_i h1
      have hsm := smaller_strip hR hne (by omega)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with hc | hc <;> subst hc
      · refine ⟨hsm, smaller_id _ hpos, fun hs => ?_⟩
        have hm := margins_spec hs hne
        have hm0 : Margin s 0 (margins s).2 := margin_le hm (Nat.zero_le _) (Nat.le_refl _)
        have hc := cod_length hs hm0
        refine good_split hs s.layers.length (a := 0) (b := (margins s).2)
          (c := s.cod.length - (margins s).2) (d := 0) (by rw [take_length]; exact hm0)
          ⟨by simp [drop_length, Stair.id], by simp [drop_length, Stair.id]⟩
          (Or.inl rfl) (Or.inr rfl) (by simp) (by rw [take_length]; omega)
          (by rw [take_length]) ?_ ?_
        · rw [drop_length, strip_id, cut_zero_right, cod_drop hs hm0]
        · rw [cod_strip hs hm0, length_cut]; omega
      · refine ⟨smaller_id _ hpos, hsm, fun hs => ?_⟩
        have hm := margins_spec hs hne
        have hm0 : Margin s 0 (margins s).2 := margin_le hm (Nat.zero_le _) (Nat.le_refl _)
        refine good_split hs 0 (a := s.dom.length - (margins s).2) (b := 0) (c := 0)
          (d := (margins s).2) ⟨by simp [Stair.take], by simp [Stair.take]⟩
          (by rw [drop_zero]; exact hm0)
          (Or.inr rfl) (Or.inl rfl) (by simp [Stair.take, Stair.cod, endOf]; have := hm.2; omega)
          (by simp) ?_ (by rw [drop_zero]) ?_
        · rw [take_zero, strip_id, cut_zero_right]
        · show -((cut s.dom 0 (margins s).2).length : Int) = _
          rw [length_cut]; have := hm.2; omega
    · simp at hc

/-- A cut after the `i`th layer, along the wires of one kind, as `cuts`
yields it: `none` when it gives no full side. -/
def layerCut (up horizontal : Bool) (s : Stair S) (i : Nat) : Option (Stair S × Stair S × Int) :=
  let first := s.take i
  let second := s.drop i
  let forward := horizontal != up
  let before := if forward then second else first
  let after := if forward then first else second
  let kinds := first.cod.map fun x => S.horizontal x == horizontal
  let n := min (margins before).1 (kinds.findIdx fun k => !k)
  let m := kinds.length - (n + (kinds.drop n).findIdx fun k => k)
  if (kinds.drop (kinds.length - m)).all (fun k => k) && decide (m ≤ (margins after).2) then
    some (if forward then (strip first 0 m, strip second n 0, (n : Int))
      else (strip first n 0, strip second 0 m, -(n : Int)))
  else none

theorem layerCut_valid {up horizontal : Bool} {s : Stair S} {i : Nat} (h0 : 0 < i)
    (h1 : i < s.layers.length) {c : Stair S × Stair S × Int}
    (hc : layerCut up horizontal s i = some c) : Valid s c := by
  have hpos : 0 < s.layers.length := by omega
  have neF : (s.take i).layers ≠ [] := List.ne_nil_of_length_pos (by simp [Stair.take]; omega)
  have neG : (s.drop i).layers ≠ [] := List.ne_nil_of_length_pos (by simp [Stair.drop]; omega)
  unfold layerCut at hc
  dsimp only at hc
  generalize (horizontal != up) = fw at hc
  have k1 := List.findIdx_le_length (p := fun k => !k)
    (xs := (s.take i).cod.map fun x => S.horizontal x == horizontal)
  have sm1 : ∀ a b, Smaller (strip (s.take i) a b) s := fun a b => smaller_strip_take a b h1
  have sm2 : ∀ a b, Smaller (strip (s.drop i) a b) s := fun a b => smaller_strip_drop a b h0 hpos
  cases fw
  · simp only [Bool.false_eq_true, ite_false] at hc
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [Option.some.injEq] at hc
      subst hc
      refine ⟨sm1 _ _, sm2 _ _, fun hs => ?_⟩
      obtain ⟨wF, wG⟩ := Stair.wf_take_drop hs i
      have fF := margins_spec wF neF
      have fG := margins_spec wG neG
      refine good_split hs i (margin_le fF (Nat.min_le_left _ _) (Nat.zero_le _))
        (margin_le fG (Nat.zero_le _) hcond.2) (Or.inr rfl) (Or.inl rfl) ?_ (by simp) rfl rfl
        (by simp)
      simp only [List.length_map] at *; omega
    · cases hc
  · simp only [ite_true] at hc
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [Option.some.injEq] at hc
      subst hc
      refine ⟨sm1 _ _, sm2 _ _, fun hs => ?_⟩
      obtain ⟨wF, wG⟩ := Stair.wf_take_drop hs i
      have fF := margins_spec wF neF
      have fG := margins_spec wG neG
      refine good_split hs i (margin_le fF (Nat.zero_le _) hcond.2)
        (margin_le fG (Nat.min_le_left _ _) (Nat.zero_le _)) (Or.inl rfl) (Or.inr rfl) (by simp)
        ?_ rfl rfl (by simp)
      simp only [List.length_map] at *; omega
    · cases hc

/-- `cuts()`: the margin cuts, then after each layer from the last, along the
kind of wire that `@` cuts and then along the one that `>>` does. -/
def cuts (up : Bool) (s : Stair S) : List (Stair S × Stair S × Int) :=
  marginCuts s ++ [false, true].flatMap fun horizontal =>
    ((List.range (s.layers.length - 1)).reverse.map (· + 1)).filterMap (layerCut up horizontal s)

theorem cuts_valid {up : Bool} {s : Stair S} (hne : s.layers ≠ []) {c : Stair S × Stair S × Int}
    (hc : c ∈ cuts up s) : Valid s c := by
  rcases List.mem_append.1 hc with hc | hc
  · exact marginCuts_valid hne hc
  · obtain ⟨horizontal, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨i, hi, hc⟩ := List.mem_filterMap.1 hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have := List.mem_range.1 (List.mem_reverse.1 hj)
    exact layerCut_valid (by omega) (by omega) hc

/-- The least `i` from `1` to `len - 1` that is `len - 1` or whose stripped
rest is a square by `sq`. -/
def findLast (sq : Stair S → Bool) (s : Stair S) : Option Nat :=
  ((List.range (s.layers.length - 1)).map (· + 1)).find? fun i =>
    i == s.layers.length - 1
      || sq (strip (s.drop i) (margins (s.drop i)).1 (margins (s.drop i)).2)

/-- Where `last_square()` cuts: after the first `i` layers, the least
`i ≥ 1` whose stripped rest is a square by `sq`, or before the last layer. -/
def lastIndex (sq : Stair S → Bool) (s : Stair S) : Nat :=
  (findLast sq s).getD (s.layers.length - 1)

theorem lastIndex_range (sq : Stair S → Bool) {s : Stair S} (h2 : 2 ≤ s.layers.length) :
    0 < lastIndex sq s ∧ lastIndex sq s < s.layers.length := by
  unfold lastIndex
  cases hi : findLast sq s with
  | some i =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hi)
    have := List.mem_range.1 hj; simp; omega
  | none => simp; omega

/-- `last_square()`: the longest run of last layers whose stripped part is a
square, by `sq`, or the last layer, with the wires between the two that
neither touches going with the first. -/
def lastSquare (sq : Stair S → Bool) (s : Stair S) : Stair S × Stair S × Int :=
  let i := lastIndex sq s
  let first := s.take i
  let second := s.drop i
  let size := first.cod.length
  let a := min (margins first).1 (size - (margins second).2)
  let b := min (margins first).2 (size - (margins second).1)
  (strip first a b, strip second (margins second).1 (margins second).2,
    ((margins second).1 : Int) - a)

theorem lastSquare_valid (sq : Stair S → Bool) {s : Stair S} (h2 : 2 ≤ s.layers.length)
    (h0 : margins s = (0, 0)) : Valid s (lastSquare sq s) := by
  have hrange := lastIndex_range sq h2
  unfold lastSquare
  dsimp only
  generalize lastIndex sq s = i at hrange ⊢
  have hpos : 0 < s.layers.length := by omega
  refine ⟨smaller_strip_take _ _ hrange.2, smaller_strip_drop _ _ hrange.1 hpos, fun hs => ?_⟩
  have neF : (s.take i).layers ≠ [] := List.ne_nil_of_length_pos (by simp [Stair.take]; omega)
  have neG : (s.drop i).layers ≠ [] := List.ne_nil_of_length_pos (by simp [Stair.drop]; omega)
  obtain ⟨wF, wG⟩ := Stair.wf_take_drop hs i
  have fF := margins_spec wF neF
  have fG := margins_spec wG neG
  have hG2 : (margins (s.drop i)).1 + (margins (s.drop i)).2 ≤ (s.take i).cod.length := fG.2
  obtain ⟨⟨l, hl, el⟩, ⟨l', hl', el'⟩⟩ := margins_zero (s := s) (List.ne_nil_of_length_pos hpos)
  rw [h0] at el el'
  simp only at el el'
  have hmem : ∀ {x : Layer S}, x ∈ s.layers → x ∈ (s.take i).layers ∨ x ∈ (s.drop i).layers :=
    fun hx => List.mem_append.1 (by
      show _ ∈ s.layers.take i ++ s.layers.drop i
      rw [List.take_append_drop]; exact hx)
  have hz : (margins (s.take i)).1 = 0 ∨ (margins (s.drop i)).1 = 0 := by
    rcases hmem hl with h | h
    · exact Or.inl (by have := (margins_le h).1; omega)
    · exact Or.inr (by have := (margins_le h).1; omega)
  have hz' : (margins (s.take i)).2 = 0 ∨ (margins (s.drop i)).2 = 0 := by
    rcases hmem hl' with h | h
    · exact Or.inl (by have := (margins_le h).2; omega)
    · exact Or.inr (by have := (margins_le h).2; omega)
  refine good_split hs i (margin_le fF (Nat.min_le_left _ _) (Nat.min_le_left _ _)) fG ?_ ?_ ?_ ?_
    rfl rfl rfl
  · rcases hz with h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr h
  · rcases hz' with h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr h
  · omega
  · omega

/-- The two methods that print a step, `>>` and `@`, with an offset. -/
inductive Method
  | «then»
  | tensor

/-- `arrange(method, first, second, start)`: the arguments for which `method`
gives the fit of `first` and `second`; `tensor` along `NW_SE`, when `up` is
false, has the first piece on the right. -/
def arrange (up : Bool) : Method → Stair S × Stair S × Int → Stair S × Stair S × Int
  | .«then», c => c
  | .tensor, c => if up then c else (c.2.1, c.1, -c.2.2)

/-- `f.then(g, offset)` and `f.tensor(g, offset)` on staircases. -/
def apply (up : Bool) : Method → Stair S → Stair S → Int → Stair S
  | .«then», f, g, o => fit f g o
  | .tensor, f, g, o => if up then fit f g o else fit g f (-o)

theorem apply_arrange (up : Bool) (m : Method) (c : Stair S × Stair S × Int) :
    apply up m (arrange up m c).1 (arrange up m c).2.1 (arrange up m c).2.2
      = fit c.1 c.2.1 c.2.2 := by
  cases m <;> cases up <;> simp [arrange, apply]

/-- `f.then(g, offset)` and `f.tensor(g, offset)` are defined in the Python. -/
def ApplyFits (up : Bool) : Method → Stair S → Stair S → Int → Prop
  | .«then», f, g, o => Fits f g o
  | .tensor, f, g, o => if up then Fits f g o else Fits g f (-o)

theorem applyFits_arrange (up : Bool) (m : Method) (c : Stair S × Stair S × Int) :
    ApplyFits up m (arrange up m c).1 (arrange up m c).2.1 (arrange up m c).2.2
      ↔ Fits c.1 c.2.1 c.2.2 := by
  cases m <;> cases up <;> simp [arrange, ApplyFits]

theorem arrange_valid {s : Stair S} (up : Bool) (m : Method) {c : Stair S × Stair S × Int}
    (h : Valid s c) :
    Smaller (arrange up m c).1 s ∧ Smaller (arrange up m c).2.1 s
      ∧ (s.Wf → (arrange up m c).1.Wf ∧ (arrange up m c).2.1.Wf
        ∧ apply up m (arrange up m c).1 (arrange up m c).2.1 (arrange up m c).2.2 = s
        ∧ ApplyFits up m (arrange up m c).1 (arrange up m c).2.1 (arrange up m c).2.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun hs => ⟨?_, ?_, (apply_arrange up m c).trans (h3 hs).2.2.1,
    (applyFits_arrange up m c).2 (h3 hs).2.2.2⟩⟩
  · cases m <;> cases up <;> simp [arrange, h1, h2]
  · cases m <;> cases up <;> simp [arrange, h1, h2]
  · cases m <;> cases up <;> simp [arrange, (h3 hs).1, (h3 hs).2.1]
  · cases m <;> cases up <;> simp [arrange, (h3 hs).1, (h3 hs).2.1]

/-- The method that prints a step when no candidate gives a full side:
`tensor` when the wires the two pieces share are all horizontal. -/
def seamMethod (c : Stair S × Stair S × Int) : Method :=
  let n := min (c.2.1.dom.length - (-c.2.2).toNat) (c.1.cod.length - c.2.2.toNat)
  let seam := (c.1.cod.drop c.2.2.toNat).take n
  if !seam.isEmpty && seam.all S.horizontal then .tensor else .«then»

/-- Each cut with each method, `tensor` first, arranged for the method. -/
def tries (up : Bool) (s : Stair S) : List (Method × Stair S × Stair S × Int) :=
  (cuts up s).flatMap fun c => [Method.tensor, .«then»].map fun m => (m, arrange up m c)

/-- The cut when no candidate gives a full side: the first margin cut, or
`last_square()` when there is none. -/
def fallback (sq : Stair S → Bool) (s : Stair S) : Stair S × Stair S × Int :=
  if margins s = (0, 0) then lastSquare sq s else (marginCuts s).headD (lastSquare sq s)

/-- One step of `decompose()`: `none` for an identity or a box, otherwise the
method, the two pieces and the offset. `ok m f g offset` says whether `f`
and `g` are squares that share the full side that `m` composes along at
`offset`, which the Python prints without the offset; `sq` whether a
staircase is a square, which the Python reads off the class of a diagram:
only a square tries the candidates. -/
def step (up : Bool) (ok : Method → Stair S → Stair S → Int → Bool) (sq : Stair S → Bool)
    (s : Stair S) : Option (Method × Stair S × Stair S × Int) :=
  if s.layers.length = 0 ∨ (s.layers.length = 1 ∧ margins s = (0, 0)) then none
  else
    match (if sq s then tries up s else []).find? (fun x => ok x.1 x.2.1 x.2.2.1 x.2.2.2) with
    | some x => some x
    | none => some (seamMethod (fallback sq s), arrange up (seamMethod (fallback sq s)) (fallback sq s))

theorem fallback_valid (sq : Stair S → Bool) {s : Stair S}
    (hlen : ¬(s.layers.length = 0 ∨ (s.layers.length = 1 ∧ margins s = (0, 0)))) :
    Valid s (fallback sq s) := by
  have hne : s.layers ≠ [] := fun e => hlen (Or.inl (by simp [e]))
  unfold fallback
  split
  · rename_i h0
    exact lastSquare_valid sq (by
      have : s.layers.length ≠ 0 := fun e => hlen (Or.inl e)
      have : ¬ (s.layers.length = 1) := fun e => hlen (Or.inr ⟨e, h0⟩)
      omega) h0
  · rename_i h0
    have hmc : marginCuts s ≠ [] := by
      unfold marginCuts
      split
      · simp
      · split
        · simp
        · rename_i h1 h2
          exact absurd (Prod.ext (by simpa using h1) (by simpa using h2)) h0
    obtain ⟨c, L, e⟩ := List.exists_cons_of_ne_nil hmc
    rw [e]
    exact marginCuts_valid hne (by rw [e]; exact List.mem_cons_self ..)

theorem step_valid {up : Bool} {ok : Method → Stair S → Stair S → Int → Bool}
    {sq : Stair S → Bool} {s : Stair S} {m : Method} {f g : Stair S} {o : Int}
    (h : step up ok sq s = some (m, f, g, o)) :
    Smaller f s ∧ Smaller g s
      ∧ (s.Wf → f.Wf ∧ g.Wf ∧ apply up m f g o = s ∧ ApplyFits up m f g o) := by
  unfold step at h
  split at h
  · cases h
  · rename_i hlen
    have hne : s.layers ≠ [] := fun e => hlen (Or.inl (by simp [e]))
    split at h
    · rename_i x hx
      obtain rfl := Option.some.inj h
      have hx : (m, f, g, o) ∈ tries up s := by
        have := List.mem_of_find?_eq_some hx
        split at this
        · exact this
        · simp at this
      obtain ⟨c, hc, hx'⟩ := List.mem_flatMap.1 hx
      obtain ⟨m', -, e⟩ := List.mem_map.1 hx'
      obtain ⟨rfl, e2⟩ := Prod.mk.inj e
      have := arrange_valid up m' (cuts_valid hne hc)
      rw [e2] at this; exact this
    · obtain ⟨rfl, e⟩ := Prod.mk.inj (Option.some.inj h)
      have := arrange_valid up (seamMethod (fallback sq s)) (fallback_valid sq hlen)
      rw [e] at this; exact this

theorem step_none {up : Bool} {ok : Method → Stair S → Stair S → Int → Bool}
    {sq : Stair S → Bool} {s : Stair S} (h : step up ok sq s = none) :
    s.layers = [] ∨ ∃ b, s.layers = [⟨[], b, []⟩] := by
  unfold step at h
  split at h
  · rename_i hlen
    rcases hlen with hlen | ⟨hlen, h0⟩
    · exact Or.inl (List.length_eq_zero_iff.1 hlen)
    · obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 hlen
      refine Or.inr ⟨l.box, ?_⟩
      have e : margins s = (l.left.length, l.right.length) := by simp [margins, hl, minOr]
      rw [e] at h0
      simp only [Prod.mk.injEq, List.length_eq_zero_iff] at h0
      rw [hl]; cases l; simp_all
  · split at h <;> cases h

/-- The tree that `str` prints: identities, boxes, and steps with their
method and offset. -/
inductive Tree (S : Sig.{u}) where
  | id (w : List S.Wire)
  | box (b : S.Box)
  | node (m : Method) (f g : Tree S) (offset : Int)

/-- `eval`: the staircase a tree stands for. -/
def Tree.eval (up : Bool) : Tree S → Stair S
  | .id w => Stair.id w
  | .box b => ⟨S.dom b, [⟨[], b, []⟩]⟩
  | .node m f g o => apply up m (f.eval up) (g.eval up) o

/-- `decompose()`, all the way down. -/
def decompose (up : Bool) (ok : Method → Stair S → Stair S → Int → Bool) (sq : Stair S → Bool)
    (s : Stair S) : Tree S :=
  match h : step up ok sq s with
  | none =>
    match s.layers with
    | [l] => .box l.box
    | _ => .id s.dom
  | some (m, f, g, o) =>
    have := step_valid h
    .node m (decompose up ok sq f) (decompose up ok sq g) o
termination_by (s.layers.length, width s)
decreasing_by
  · exact this.1
  · exact this.2.1

/-- The tree evaluates back to the staircase, on the nose. -/
theorem eval_decompose (up : Bool) (ok : Method → Stair S → Stair S → Int → Bool)
    (sq : Stair S → Bool) (s : Stair S) (hs : s.Wf) : (decompose up ok sq s).eval up = s := by
  rw [decompose]
  split
  · rename_i h
    rcases step_none h with e | ⟨b, e⟩
    · obtain ⟨w, L⟩ := s
      simp only at e; subst e; rfl
    · obtain ⟨w, L⟩ := s
      simp only at e; subst e
      have hw : w = S.dom b := by
        have := hs.1; simp [Layer.src] at this; exact this.symm
      subst hw; rfl
  · rename_i m f g o h
    obtain ⟨-, -, h3⟩ := step_valid h
    obtain ⟨wf, wg, e, -⟩ := h3 hs
    simp only [Tree.eval]
    rw [eval_decompose up ok sq f wf, eval_decompose up ok sq g wg, e]
termination_by (s.layers.length, width s)
decreasing_by
  · exact (step_valid (by assumption)).1
  · exact (step_valid (by assumption)).2.1

/-- Every step of the tree is defined in the Python: evaluating the string
it prints raises no `AxiomError`. -/
def Tree.Fits (up : Bool) : Tree S → Prop
  | .id _ => True
  | .box _ => True
  | .node m f g o => f.Fits up ∧ g.Fits up ∧ ApplyFits up m (f.eval up) (g.eval up) o

/-- Every fit of the tree `decompose` prints is defined. -/
theorem fits_decompose (up : Bool) (ok : Method → Stair S → Stair S → Int → Bool)
    (sq : Stair S → Bool) (s : Stair S) (hs : s.Wf) : (decompose up ok sq s).Fits up := by
  rw [decompose]
  split
  · split <;> trivial
  · rename_i m f g o h
    obtain ⟨-, -, h3⟩ := step_valid h
    obtain ⟨wf, wg, -, hf⟩ := h3 hs
    refine ⟨fits_decompose up ok sq f wf, fits_decompose up ok sq g wg, ?_⟩
    rw [eval_decompose up ok sq f wf, eval_decompose up ok sq g wg]
    exact hf
termination_by (s.layers.length, width s)
decreasing_by
  · exact (step_valid (by assumption)).1
  · exact (step_valid (by assumption)).2.1

/-! ## Two trees the Python prints

When every wire is vertical, every staircase is a square. `>>` shares a full
side when the target of the first is the source of the second, at offset `0`
along `NE_SW`, and `@` always does, at the length of the target of the
first. On `f @ g >> h`, the layers `f @ Y`, `X @ g` and `h`, and on `W @ f`,
the Python's `decompose` (bd219c7) prints
`((f).tensor(g, None)).then(h, None)` and `(id(W)).tensor(f, None)`, where
`None` is the offset of the full side, `1` and `0` here. -/

namespace Example

/-- Wires and boxes named by strings, every wire vertical. -/
abbrev V : Sig.{0} := ⟨String, String × List String × List String, fun b => b.2.1, fun b => b.2.2,
  fun _ => false⟩

/-- The Python's test of a full side when every wire is vertical. -/
def ok : Method → Stair V → Stair V → Int → Bool
  | .«then», f, g, o => f.cod == g.dom && o == 0
  | .tensor, f, _, o => o == (f.cod.length : Int)

def print : Tree V → String
  | .id w => s!"id({w})"
  | .box b => b.1
  | .node .«then» f g o => s!"({print f}).then({print g}, {o})"
  | .node .tensor f g o => s!"({print f}).tensor({print g}, {o})"

def f : V.Box := ("f", ["X"], ["X"])
def g : V.Box := ("g", ["Y"], ["Y"])
def h : V.Box := ("h", ["X", "Y"], ["Z"])

#guard print (decompose true ok (fun _ => true)
  ⟨["X", "Y"], [⟨[], f, ["Y"]⟩, ⟨["X"], g, []⟩, ⟨[], h, []⟩]⟩)
    == "((f).tensor(g, 1)).then(h, 0)"

#guard print (decompose true ok (fun _ => true) ⟨["W", "X"], [⟨["W"], f, []⟩]⟩)
    == "(id([W])).tensor(f, 1)"

end Example

end DisCoLean.Double.Print
