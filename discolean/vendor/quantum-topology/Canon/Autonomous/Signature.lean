/-
Autonomous signatures and the object terms of the language of autonomous categories.
-/
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
# Autonomous signatures

An autonomous signature consists of object variables, morphism variables, and a domain and a
codomain for each morphism variable, which are object terms: formal expressions built from the
object variables and a unit by a tensor product, a left dual and a right dual.

In the graphical language an object term is drawn as a sequence of wires, each carrying an
object variable and an integer, its winding number.  `ObjTerm.wires` computes that sequence.
-/

namespace Autonomous

universe u

/-- The object terms over a type `α` of object variables: the absolutely free algebra on `α`
with a constant `unit` (written `I`), a binary operation `tensor` (written `⊗`) and two unary
operations `leftDual` (written `*(−)`) and `rightDual` (written `(−)*`).  No equation holds
between distinct terms.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1 -/
inductive ObjTerm (α : Type u) : Type u
  /-- An object variable. -/
  | var : α → ObjTerm α
  /-- The unit `I`. -/
  | unit : ObjTerm α
  /-- The tensor product `s ⊗ t`. -/
  | tensor : ObjTerm α → ObjTerm α → ObjTerm α
  /-- The left dual `*t`. -/
  | leftDual : ObjTerm α → ObjTerm α
  /-- The right dual `t*`. -/
  | rightDual : ObjTerm α → ObjTerm α

/-- An autonomous signature: a type `Obj` of object variables, a type `Mor` of morphism
variables, and for each morphism variable a domain and a codomain, which are object terms
over `Obj`.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1 -/
structure Signature where
  /-- The object variables. -/
  Obj : Type u
  /-- The morphism variables. -/
  Mor : Type u
  /-- The domain of a morphism variable. -/
  dom : Mor → ObjTerm Obj
  /-- The codomain of a morphism variable. -/
  cod : Mor → ObjTerm Obj

namespace ObjTerm

variable {α : Type u}

/-- The wires of an object term, in the order of the tensor factors: a variable `A` is one
wire `(A, 0)`, the unit has no wire, the wires of `s ⊗ t` are those of `s` followed by those of
`t`, and a dual reverses the order of the wires and shifts every winding number, by `1` for the
right dual and by `-1` for the left dual.  So `A**` is the wire `(A, 2)` and `***B` is the
wire `(B, -3)`.

See more: Selinger (2011), A survey of graphical languages for monoidal categories, Section 4.1

Convention: winding numbers count duals with sign: the right dual raises the number of every wire by 1 and the left dual lowers it by 1, so that the two duals cancel; each dual reverses the order of the wires, as the dual of a tensor product is the tensor product of the duals in the opposite order. -/
def wires : ObjTerm α → List (α × ℤ)
  | var a => [(a, 0)]
  | unit => []
  | tensor s t => wires s ++ wires t
  | leftDual t => (wires t).reverse.map fun w => (w.1, w.2 - 1)
  | rightDual t => (wires t).reverse.map fun w => (w.1, w.2 + 1)

end ObjTerm

end Autonomous
