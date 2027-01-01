/-
Strips, slabs and chains: the standard diagrams of the graphical language of autonomous
categories.
-/
import Canon.Lemmas.Autonomous.Family
import Canon.Lemmas.Autonomous.WordFree

/-!
# Strips, slabs and chains

Standard diagrams are assembled from the atomic pieces by the two compositions.

* `Autonomous.Diagram.strip x₀ x₁ X a b`: straight wires with the labels `X`, the `i`-th from
  the height `a i` on the left side to the height `b i` on the right side.
* `Autonomous.Diagram.tslab x₀ ξ x₁ l k r a b η`: one node at `(ξ, η)`, of kind `k` (a generator
  of the word category or a bend of a wire), with straight wires `l` above and `r` below; the
  `i`-th input is at the height `a i` and the `i`-th output at the height `b i`.
* `Autonomous.Diagram.cslab`: a slab with its inputs and outputs at the standard heights.
* `Autonomous.Diagram.chain`: slabs side by side, followed by a strip; `Autonomous.Diagram.std`
  is the standard diagram of a word.

All of them are total functions; they are diagrams of the expected shape when the conditions
`StripOK`, `TSlabOK` hold.
-/

namespace Autonomous

universe u

namespace Diagram

variable {S : Signature.{u}}

/-- The empty diagram between the sides `x₀ < x₁`. -/
noncomputable def blank (S : Signature.{u}) (x₀ x₁ : ℝ) : Diagram S :=
  if h : x₀ < x₁ then emptyD S x₀ x₁ h else emptyD S 0 1 zero_lt_one

/-- A single straight wire between the sides `x₀ < x₁`. -/
noncomputable def wire (x₀ x₁ : ℝ) (w : S.Obj × ℤ) (a b : ℝ) : Diagram S :=
  if h : x₀ < x₁ then wireD x₀ x₁ w a b h else emptyD S 0 1 zero_lt_one

open Classical in
/-- A node piece, when the conditions `NodeOK` hold. -/
noncomputable def node (x₀ x₁ : ℝ) (v : ℝ × ℝ) (L R : List ((S.Obj × ℤ) × ℝ))
    (bx : List ((ℝ × ℝ) × S.Mor)) : Diagram S :=
  if h : NodeOK S x₀ x₁ v L R bx then nodeD x₀ x₁ v L R bx h else emptyD S 0 1 zero_lt_one

/-- The labels `X` at the heights `h 0`, `h 1`, …, as a list of inputs or outputs. -/
def hts : List (S.Obj × ℤ) → (ℕ → ℝ) → List (ℝ × S.Obj × ℤ)
  | [], _ => []
  | w :: X, h => (h 0, w) :: hts X fun i => h (i + 1)

/-- The labels `X` at the heights `h 0`, `h 1`, …, as a list of legs of a node. -/
def legs : List (S.Obj × ℤ) → (ℕ → ℝ) → List ((S.Obj × ℤ) × ℝ)
  | [], _ => []
  | w :: X, h => (w, h 0) :: legs X fun i => h (i + 1)

/-- The straight edges with the labels `X` between the lines `x = x₀` and `x = x₁`, the `i`-th
from the height `a i` to the height `b i`. -/
def wires (x₀ x₁ : ℝ) : List (S.Obj × ℤ) → (ℕ → ℝ) → (ℕ → ℝ) → List (Edge S.Obj)
  | [], _, _ => []
  | w :: X, a, b =>
    mkEdge w (x₀, a 0) (x₁, b 0) :: wires x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1)

/-- A strip: straight wires with the labels `X` between the sides `x₀ < x₁`, the `i`-th from
the height `a i` to the height `b i`. -/
noncomputable def strip (x₀ x₁ : ℝ) : List (S.Obj × ℤ) → (ℕ → ℝ) → (ℕ → ℝ) → Diagram S
  | [], _, _ => blank S x₀ x₁
  | w :: X, a, b =>
    (wire x₀ x₁ w (a 0) (b 0)).stack (strip x₀ x₁ X (fun i => a (i + 1)) fun i => b (i + 1))

/-- The conditions on a strip of `n` wires: the heights decrease on both sides. -/
def StripOK (x₀ x₁ : ℝ) (n : ℕ) (a b : ℕ → ℝ) : Prop :=
  x₀ < x₁ ∧ (∀ i j, i < j → j < n → a j < a i) ∧ ∀ i j, i < j → j < n → b j < b i

/-- The kind of the node of a slab: a generator of the word category (a box, a cup or a cap), or
a bend of a wire. -/
inductive Kind (S : Signature.{u}) : Type u
  | gen (g : WordCat.Gen S.wordSig) : Kind S
  | bend (w : S.Obj × ℤ) : Kind S

/-- The labels of the legs on the left of a node. -/
def Kind.dom : Kind S → List (S.Obj × ℤ)
  | .gen g => g.dom
  | .bend w => [w]

/-- The labels of the legs on the right of a node. -/
def Kind.cod : Kind S → List (S.Obj × ℤ)
  | .gen g => g.cod
  | .bend w => [w]

/-- The box of a node at the point `v`, if the node is a box. -/
def Kind.boxes : Kind S → ℝ × ℝ → List ((ℝ × ℝ) × S.Mor)
  | .gen (.box f), v => [(v, f)]
  | _, _ => []

/-- A slab: a node of kind `k` at the point `(ξ, η)` between the sides `x₀ < ξ < x₁`, with the
straight wires `l` above it and `r` below it.  The `i`-th input of the slab is at the height
`a i` and its `i`-th output at the height `b i`. -/
noncomputable def tslab (x₀ ξ x₁ : ℝ) (l : List (S.Obj × ℤ)) (k : Kind S) (r : List (S.Obj × ℤ))
    (a b : ℕ → ℝ) (η : ℝ) : Diagram S :=
  (strip x₀ x₁ l a b).stack
    ((node x₀ x₁ (ξ, η) (legs k.dom fun i => a (i + l.length))
        (legs k.cod fun i => b (i + l.length)) (k.boxes (ξ, η))).stack
      (strip x₀ x₁ r (fun i => a (i + (l.length + k.dom.length)))
        fun i => b (i + (l.length + k.cod.length))))

/-- The conditions on a slab: the node lies strictly between the sides, the heights of the inputs
and of the outputs decrease, the node lies below the wires above it and above the wires
below it. -/
def TSlabOK (x₀ ξ x₁ : ℝ) (l : List (S.Obj × ℤ)) (k : Kind S) (r : List (S.Obj × ℤ))
    (a b : ℕ → ℝ) (η : ℝ) : Prop :=
  x₀ < ξ ∧ ξ < x₁ ∧
  (∀ i j, i < j → j < l.length + k.dom.length + r.length → a j < a i) ∧
  (∀ i j, i < j → j < l.length + k.cod.length + r.length → b j < b i) ∧
  (∀ i, i < l.length → η * (x₁ - x₀) < a i * (x₁ - ξ) + b i * (ξ - x₀)) ∧
  ∀ i, i < r.length →
    a (i + (l.length + k.dom.length)) * (x₁ - ξ) + b (i + (l.length + k.cod.length)) * (ξ - x₀) <
      η * (x₁ - x₀)

/-- The height at the abscissa `c` of the straight line through `(x₀, a)` and `(x₁, b)`. -/
noncomputable def hAt (x₀ x₁ c a b : ℝ) : ℝ := a + (b - a) * (c - x₀) / (x₁ - x₀)

/-- The heights at which the vertical line `x = c`, to the left of the node, meets the wires and
the left legs of a slab; they are indexed as the inputs. -/
noncomputable def cutL (x₀ ξ x₁ c : ℝ) (nl nd nc : ℕ) (a b : ℕ → ℝ) (η : ℝ) : ℕ → ℝ := fun i =>
  if i < nl then hAt x₀ x₁ c (a i) (b i)
  else if i < nl + nd then hAt x₀ ξ c (a i) η
  else hAt x₀ x₁ c (a i) (b (i - nd + nc))

/-- The heights at which the vertical line `x = c`, to the right of the node, meets the wires and
the right legs of a slab; they are indexed as the outputs. -/
noncomputable def cutR (x₀ ξ x₁ c : ℝ) (nl nd nc : ℕ) (a b : ℕ → ℝ) (η : ℝ) : ℕ → ℝ := fun i =>
  if i < nl then hAt x₀ x₁ c (a i) (b i)
  else if i < nl + nc then hAt ξ x₁ c η (b i)
  else hAt x₀ x₁ c (a (i - nc + nd)) (b i)

/-- The standard heights below the level `y₀`: the `i`-th strand is at the height
`y₀ - (i + 1)`. -/
def canon (y₀ : ℝ) : ℕ → ℝ := fun i => y₀ - (i + 1)

/-- The standard slab of a slab of the word category: inputs and outputs at the standard heights
below the level `y₀`, the node at the abscissa `ξ`, half a unit below the wires above it. -/
noncomputable def cslab (x₀ ξ x₁ y₀ : ℝ) (s : WordCat.Slab S.wordSig) : Diagram S :=
  tslab x₀ ξ x₁ s.left (.gen s.gen) s.right (canon y₀) (canon y₀) (y₀ - s.left.length - 1 / 2)

/-- The end of a word of slabs starting at the object `X`. -/
def endOf : List (S.Obj × ℤ) → List (WordCat.Slab S.wordSig) → List (S.Obj × ℤ)
  | X, [] => X
  | _, s :: w => endOf s.tgt w

/-- A chain: the standard slabs of the word `w` side by side, the `i`-th between the abscissas
`c (2 * i)` and `c (2 * i + 2)` with its node at `c (2 * i + 1)`, followed by a strip from the
standard heights to the heights `b`. -/
noncomputable def chain (y₀ : ℝ) : (ℕ → ℝ) → List (S.Obj × ℤ) → List (WordCat.Slab S.wordSig) →
    (ℕ → ℝ) → Diagram S
  | c, X, [], b => strip (c 0) (c 1) X (canon y₀) b
  | c, _, s :: w, b =>
    (cslab (c 0) (c 1) (c 2) y₀ s).comp (chain y₀ (fun i => c (i + 2)) s.tgt w b)

/-- The standard diagram of a word of slabs starting at the object `X`: the chain between the
sides `0` and `1` with equally spaced abscissas and the standard heights below the level `0`. -/
noncomputable def std (X : List (S.Obj × ℤ)) (w : List (WordCat.Slab S.wordSig)) : Diagram S :=
  chain 0 (fun i => (i : ℝ) / (2 * w.length + 1)) X w (canon 0)

end Diagram

end Autonomous
