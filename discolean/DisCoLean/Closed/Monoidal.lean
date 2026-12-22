import DisCoLean.Monoidal

/-!
# `discopy.closed.monoidal`

`closed.Ty` adds to the wires of `monoidal` their exponentials `Over` and
`Under`, and `closed.Diagram` adds to its boxes `Eval` and the bubble
`Curry`. Its free category has no axiom of its own: the laws of currying
are those of `abc.ClosedMonoidalCategory` that its diagrams break, so it is
a `Monoidal.Level` with generators and a bubble, and inherits the first
stages of `monoidal`.
-/

namespace DisCoLean.Closed.Monoidal

open CategoryTheory Extrinsic
open DisCoLean.Monoidal (Level)

/-- `closed.Wire`: an object, or an exponential of two types. -/
inductive Wire (Ob : Type)
  | ob (x : Ob)
  /-- `closed.Over(base, exponent)`, i.e. `base << exponent`. -/
  | over (base exponent : List (Wire Ob))
  /-- `closed.Under(base, exponent)`, i.e. `exponent >> base`. -/
  | under (base exponent : List (Wire Ob))

namespace Wire

  variable {Ob : Type}

  mutual

    /-- Wires are compared as Python's are: by their constructor and its
    arguments. -/
    def decEq [DecidableEq Ob] : (x y : Wire Ob) → Decidable (x = y)
      | .ob x, .ob y => decidable_of_iff (x = y) (by simp)
      | .over b e, .over b' e' =>
        @decidable_of_iff _ _ (by simp) (@instDecidableAnd _ _ (decEqList b b') (decEqList e e'))
      | .under b e, .under b' e' =>
        @decidable_of_iff _ _ (by simp) (@instDecidableAnd _ _ (decEqList b b') (decEqList e e'))
      | .ob _, .over .. | .ob _, .under .. | .over .., .ob _ | .over .., .under ..
      | .under .., .ob _ | .under .., .over .. => isFalse nofun

    /-- Types are compared a wire at a time. -/
    def decEqList [DecidableEq Ob] : (X Y : List (Wire Ob)) → Decidable (X = Y)
      | [], [] => isTrue rfl
      | x :: X, y :: Y =>
        @decidable_of_iff _ _ (by simp) (@instDecidableAnd _ _ (decEq x y) (decEqList X Y))
      | [], _ :: _ | _ :: _, [] => isFalse nofun

  end

  instance [DecidableEq Ob] : DecidableEq (Wire Ob) := decEq

  /-- `base << exponent`: the exponential of the unit is its base. -/
  def over' (base : List (Wire Ob)) : List (Wire Ob) → List (Wire Ob)
    | [] => base
    | exponent => [.over base exponent]

  /-- `exponent >> base`: the exponential of the unit is its base. -/
  def under' (base : List (Wire Ob)) : List (Wire Ob) → List (Wire Ob)
    | [] => base
    | exponent => [.under base exponent]

end Wire

variable (S : Monoidal.Signature.Over Wire)

/-- The boxes of `closed.Diagram`: those of the signature and `Eval`. -/
inductive Box
  | box (b : S.Box)
  /-- `Eval(base << exponent)`, on the left, or `Eval(exponent >> base)`, on
  the right. -/
  | eval (base exponent : List (Wire S.Ob)) (left : Bool)

/-- The bubble `Curry(arg, n, left)`, by the type of its arg: the last `n`
wires of its domain curried on the left, or the first `n` on the right. -/
structure Curry where
  dom : List (Wire S.Ob)
  cod : List (Wire S.Ob)
  n : Fin (dom.length + 1)
  left : Bool

instance [DecidableEq S.Ob] [DecidableEq S.Box] : DecidableEq (Box S)
  | .box b, .box b' => decidable_of_iff (b = b') (by simp)
  | .eval b e l, .eval b' e' l' => decidable_of_iff (b = b' ∧ e = e' ∧ l = l') (by simp)
  | .box _, .eval .. | .eval .., .box _ => isFalse nofun

instance [DecidableEq S.Ob] : DecidableEq (Curry S)
  | ⟨d, c, n, l⟩, ⟨d', c', n', l'⟩ =>
    if h : d = d' then by
      subst h
      exact decidable_of_iff (c = c' ∧ n = n' ∧ l = l') (by simp)
    else isFalse fun e => h (congrArg Curry.dom e)

variable {S}

/-- The domain of a box, `Eval` taking the exponential and its exponent. -/
def Box.dom : Box S → List (Wire S.Ob)
  | .box b => S.dom b
  | .eval base exponent true => .over base exponent :: exponent
  | .eval base exponent false => exponent ++ [.under base exponent]

/-- The codomain of a box, the base for `Eval`. -/
def Box.cod : Box S → List (Wire S.Ob)
  | .box b => S.cod b
  | .eval base _ _ => base

/-- The domain of a curry: that of its arg, but the wires it curries. -/
def Curry.bubbleDom (c : Curry S) : List (Wire S.Ob) :=
  if c.left then c.dom.take (c.dom.length - c.n) else c.dom.drop c.n

/-- The codomain of a curry: the exponential of the codomain of its arg by
the wires it curries. -/
def Curry.bubbleCod (c : Curry S) : List (Wire S.Ob) :=
  if c.left then Wire.over' c.cod (c.dom.drop (c.dom.length - c.n))
  else Wire.under' c.cod (c.dom.take c.n)

/-- The monoidal signature of `closed.monoidal`: wires with their
exponentials, the boxes with `Eval`, and `Curry`. -/
def Signature.toMonoidal (S : Monoidal.Signature.Over Wire) : Monoidal.Signature where
  Ob := Wire S.Ob
  Box := Box S
  dom b := FreeMonoid.ofList b.dom
  cod b := FreeMonoid.ofList b.cod
  Bubble := Curry S
  argDom c := FreeMonoid.ofList c.dom
  argCod c := FreeMonoid.ofList c.cod
  bubbleDom c := FreeMonoid.ofList c.bubbleDom
  bubbleCod c := FreeMonoid.ofList c.bubbleCod

/-- `closed.monoidal` adds `Eval` and `Curry` to `monoidal`, and no axiom. -/
instance level : Level (Monoidal.Signature.Over Wire) where
  toMonoidal := Signature.toMonoidal
  axioms _ := Monoidal.Free.Axioms.none

instance signature : Doctrine.Signature (Monoidal.Signature.Over Wire) := Level.signature

/-- The theory: `Monoidal.Free` with `Curry`, and `monoidal.Functor`, which
sends `Curry` to a map on arrows, the currying of its codomain. -/
instance doctrine : Doctrine (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  Level.doctrine

/-- The diagrams: `Monoidal.Diagram` with `Curry` bubbles, up to
interchange, inside the bubbles too. -/
instance diagrams : Doctrine.Diagrams (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  Level.diagrams

/-- Coherence: `Level.coherent`, from its readback, which reads a curry
back as the curry of the reading of its arg. -/
instance coherent : Doctrine.Coherent (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  Level.coherent

/-- Coherence against Mathlib: admitted, as Mathlib's free monoidal category
has no bubble. -/
instance formal : Doctrine.Formal (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  sorry

/-- The normal form: `Diagram.normalising`, whose soundness and
completeness are admitted there. -/
instance normalising : Doctrine.Normalising (Monoidal.Signature.Over Wire)
    Doctrine.Theory.monoidal where
  normalising S _ :=
    letI := Level.decEqOb S
    letI := Level.decEqBox S
    letI := Level.decEqBubble S
    Monoidal.Diagram.normalising (S := Signature.toMonoidal S)

/-- The plumbing of `closed.monoidal` is its types. -/
instance plumbed : Doctrine.Plumbed (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  Doctrine.Plumbed.trivial

/-- `Diagram.normalization`: admitted, as for `monoidal`. -/
def normalization {S : Monoidal.Signature.Over Wire} [Doctrine.Signature.Hashable S]
    (f : Doctrine.Diagrams.Diagram S) (_ : Normalising.Normalisable f) :
    Doctrine.Rewriting.Rewrite S f (Normalising.normalForm f) :=
  sorry

/-- The rewrites: Python's `Interchange` and `Layer.merge`, and each of them
inside a curry. -/
instance rewriting : Doctrine.Rewriting (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  Level.rewriting normalization

/-- The terms of `closed.monoidal`, `closed.Term`: admitted until they are
stated in Lean. -/
instance terms : Doctrine.Terms (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal := sorry

example : Doctrine.Complete (Monoidal.Signature.Over Wire) Doctrine.Theory.monoidal :=
  inferInstance

end DisCoLean.Closed.Monoidal
