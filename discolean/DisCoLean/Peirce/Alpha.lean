import Mathlib.Tactic.Tauto

/-!
# The graphs of `discopy.peirce.alpha`

An alpha diagram is on the unit type, where composition and tensor are both
juxtaposition, so it is the list of its boxes, `alpha.Diagram.boxes`: each one
an atomic proposition or a cut around another graph. A `Region` says the
colour of the page around it.

`Graph.read` is `alpha.Formula.read`, a box a `prop`, a cut a negation and
the boxes the left-nested conjunction `reduce(operator.and_, …)`, `Top` for
none; `fromGraph` negates it in the black region (`Formula.from_diagram`).
`toGraph` is `alpha.Formula.to_diagram`: a conjunction is juxtaposition, a
negation a cut, a disjunction `~(~p & ~q)` and an implication the scroll
`~(p & ~q)`, with no double cut their connectives make (`complement`).

Reading a white graph and compiling it back gives the same graph, and both
translations keep the truth value in every valuation.

The model mirrors `discopy/peirce/alpha.py` as of `fd66a5b27`.
-/

namespace DisCoLean.Peirce.Alpha

mutual
/-- A box of an alpha graph: an atomic proposition, or a cut around a graph. -/
inductive Item (P : Type)
  | box : P → Item P
  | cut : Graph P → Item P

/-- An alpha graph, the list of its boxes. -/
inductive Graph (P : Type)
  | nil : Graph P
  | cons : Item P → Graph P → Graph P
end

/-- The colour of a region. -/
inductive Region
  | white
  | black

/-- The formulae of propositional logic: `alpha.Prop` and the connectives
of `alpha.CONNECTIVES`. -/
inductive Formula (P : Type)
  | prop : P → Formula P
  | top : Formula P
  | bottom : Formula P
  | not : Formula P → Formula P
  | and : Formula P → Formula P → Formula P
  | or : Formula P → Formula P → Formula P
  | implies : Formula P → Formula P → Formula P
  | iff : Formula P → Formula P → Formula P

variable {P : Type}

namespace Graph

/-- Juxtaposition, the tensor and the composition of alpha diagrams. -/
def append : Graph P → Graph P → Graph P
  | nil, h => h
  | cons i g, h => cons i (append g h)

@[simp] theorem nil_append (h : Graph P) : append nil h = h := rfl
@[simp] theorem cons_append (i : Item P) (g h : Graph P) :
    append (cons i g) h = cons i (append g h) := rfl

theorem append_assoc : (f g h : Graph P) → append (append f g) h = append f (append g h)
  | nil, _, _ => rfl
  | cons i f, g, h => by simp [append_assoc f g h]

@[simp] theorem append_nil : (g : Graph P) → append g nil = g
  | nil => rfl
  | cons i g => by simp [append_nil g]

end Graph

open Graph Item

mutual
/-- The formula of a box. -/
def Item.read : Item P → Formula P
  | box p => .prop p
  | cut g => .not g.read

/-- The formula of a graph: `alpha.Formula.read`. -/
def Graph.read : Graph P → Formula P
  | nil => .top
  | cons i g => g.readFrom i.read

/-- The conjunction of a formula then those of the boxes of a graph, left
nested as `functools.reduce` makes it. -/
def Graph.readFrom : Graph P → Formula P → Formula P
  | nil, φ => φ
  | cons i g, φ => g.readFrom (.and φ i.read)
end

/-- The formula of a graph in a region: `alpha.Formula.from_diagram`. -/
def fromGraph : Region → Graph P → Formula P
  | .white, g => g.read
  | .black, g => .not g.read

/-- The complement of a graph, the cut of it, or `g` when it is the cut of
`g`: `alpha.complement`. -/
def complement : Graph P → Graph P
  | cons (cut g) nil => g
  | g => cons (cut g) nil

/-- The graph of a formula: `alpha.Formula.to_diagram`. -/
def toGraph : Formula P → Graph P
  | .prop p => cons (box p) nil
  | .top => nil
  | .bottom => cons (cut nil) nil
  | .not φ => cons (cut (toGraph φ)) nil
  | .and φ ψ => (toGraph φ).append (toGraph ψ)
  | .or φ ψ => cons (cut ((complement (toGraph φ)).append (complement (toGraph ψ)))) nil
  | .implies φ ψ => cons (cut ((toGraph φ).append (complement (toGraph ψ)))) nil
  | .iff φ ψ => (cons (cut ((toGraph φ).append (complement (toGraph ψ)))) nil).append
      (cons (cut ((toGraph ψ).append (complement (toGraph φ)))) nil)

mutual
theorem toGraph_read_item : (i : Item P) → toGraph i.read = cons i nil
  | box _ => rfl
  | cut g => by rw [Item.read, toGraph, toGraph_read g]

theorem toGraph_readFrom : (g : Graph P) → (φ : Formula P) →
    toGraph (g.readFrom φ) = (toGraph φ).append g
  | nil, φ => by rw [Graph.readFrom, append_nil]
  | cons i g, φ => by
    rw [Graph.readFrom, toGraph_readFrom g, toGraph, toGraph_read_item i, append_assoc]
    rfl

/-- Reading a white graph and compiling its formula gives the graph back. -/
theorem toGraph_read : (g : Graph P) → toGraph g.read = g
  | nil => rfl
  | cons i g => by rw [Graph.read, toGraph_readFrom g, toGraph_read_item i]; rfl
end

/-! ## Semantics -/

variable (v : P → Prop)

mutual
/-- The truth of a box in a valuation, a cut the negation of its graph. -/
def Item.eval : Item P → Prop
  | box p => v p
  | cut g => ¬ g.eval

/-- The truth of a white graph, the conjunction of its boxes. -/
def Graph.eval : Graph P → Prop
  | nil => True
  | cons i g => i.eval ∧ g.eval
end

/-- The truth of a graph in a region, `alpha.Model.__call__`: the negation of
the white one in the black region. -/
def eval : Region → Graph P → Prop
  | .white, g => g.eval v
  | .black, g => ¬ g.eval v

/-- The truth of a formula: `alpha.Formula.value`. -/
def Formula.eval : Formula P → Prop
  | .prop p => v p
  | .top => True
  | .bottom => False
  | .not φ => ¬ φ.eval
  | .and φ ψ => φ.eval ∧ ψ.eval
  | .or φ ψ => φ.eval ∨ ψ.eval
  | .implies φ ψ => φ.eval → ψ.eval
  | .iff φ ψ => (φ.eval ↔ ψ.eval)

@[simp] theorem eval_nil : (nil : Graph P).eval v ↔ True := by simp [Graph.eval]
@[simp] theorem eval_cons (i : Item P) (g : Graph P) :
    (cons i g).eval v ↔ i.eval v ∧ g.eval v := by simp [Graph.eval]
@[simp] theorem eval_box (p : P) : (box p).eval v ↔ v p := by simp [Item.eval]
@[simp] theorem eval_cut (g : Graph P) : (cut g).eval v ↔ ¬ g.eval v := by simp [Item.eval]

@[simp] theorem eval_append : (g h : Graph P) →
    ((g.append h).eval v ↔ g.eval v ∧ h.eval v)
  | nil, _ => by simp
  | cons i g, h => by simp [eval_append g h, and_assoc]

@[simp] theorem eval_complement (g : Graph P) : (complement g).eval v ↔ ¬ g.eval v := by
  unfold complement
  split <;> simp_all

/-- The graph of a formula is true when the formula is. -/
theorem eval_toGraph (φ : Formula P) : (toGraph φ).eval v ↔ φ.eval v := by
  induction φ with
  | iff φ ψ ihφ ihψ => simp [toGraph, Formula.eval, ihφ, ihψ]; tauto
  | or φ ψ ihφ ihψ => simp [toGraph, Formula.eval, ihφ, ihψ]; tauto
  | _ => simp_all [toGraph, Formula.eval]

mutual
theorem eval_read_item : (i : Item P) → i.read.eval v ↔ i.eval v
  | box _ => by simp [Item.read, Formula.eval]
  | cut g => by simp [Item.read, Formula.eval, eval_read g]

theorem eval_readFrom : (g : Graph P) → (φ : Formula P) →
    (g.readFrom φ).eval v ↔ φ.eval v ∧ g.eval v
  | nil, φ => by simp [Graph.readFrom]
  | cons i g, φ => by
    simp [Graph.readFrom, eval_readFrom g, Formula.eval, eval_read_item i, and_assoc]

theorem eval_read : (g : Graph P) → g.read.eval v ↔ g.eval v
  | nil => by simp [Graph.read, Formula.eval]
  | cons i g => by simp [Graph.read, eval_readFrom g, eval_read_item i]
end

/-- The formula of a graph in a region is true when the graph is. -/
theorem eval_fromGraph (r : Region) (g : Graph P) : (fromGraph r g).eval v ↔ eval v r g := by
  cases r <;> simp [fromGraph, eval, Formula.eval, eval_read]

end DisCoLean.Peirce.Alpha
