import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Int.Defs
import DisCoLean.Monoidal.Free

/-!
# Signatures of rigid diagrams

`discopy.rigid` adds the generators `Cup` and `Cap` to `discopy.monoidal`, on
wires that have adjoints: a `rigid.Wire` is an object with a winding number,
which `Wire.r` raises and `Wire.l` lowers. A level below that has cups and
caps says where they are in its signature with a `Structure`.
-/

namespace DisCoLean.Rigid

open Monoidal (Free)
open FreeMonoid (of)

/-- The adjoints of a monoidal signature: the right adjoint of a wire, whose
inverse is the left one, a term for the cup of a wire and one for its cap,
typed as the rules `counit` and `unit` of `abc.RigidCategory` type them. -/
class Structure (S : Monoidal.Signature) where
  /-- `Wire.r`, with `Wire.l` its inverse. -/
  r : S.Ob ≃ S.Ob
  /-- `Diagram.cups(x, x.r)`. -/
  cup : S.Ob → Free S
  /-- `Diagram.caps(x, x.l)`. -/
  cap : S.Ob → Free S
  typing_cup (x : S.Ob) : (cup x).Typing (of x * of (r x)) 1
  typing_cap (x : S.Ob) : (cap x).Typing 1 (of x * of (r.symm x))

/-- `rigid.Wire(name, z)`: an object with a winding number. -/
abbrev Wire (Ob : Type) := Ob × ℤ

/-- `Wire.r`, which raises the winding number, and `Wire.l` its inverse. -/
def Wire.r {Ob : Type} : Wire Ob ≃ Wire Ob := Equiv.prodCongr (Equiv.refl Ob) (Equiv.addRight 1)

/-- The boundaries of the generators `rigid` adds, on wires with adjoints. -/
inductive Structural (Ob : Type)
  /-- `rigid.Cup(left, left.r)`. -/
  | Cup (left : Ob)
  /-- `rigid.Cap(left, left.l)`. -/
  | Cap (left : Ob)

namespace Structural

  variable {Ob : Type}

  def dom (r : Ob ≃ Ob) : Structural Ob → FreeMonoid Ob
    | Cup left => of left * of (r left)
    | Cap _ => 1

  def cod (r : Ob ≃ Ob) : Structural Ob → FreeMonoid Ob
    | Cup _ => 1
    | Cap left => of left * of (r.symm left)

end Structural

/-- The objects and the boxes that generate a free rigid category: a wire
is an object with a winding number. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid (Wire Ob)
  cod : Box → FreeMonoid (Wire Ob)

/-- The monoidal signature of the level: its wires, its boxes, its cups and
its caps. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := Wire S.Ob
  Box := S.Box ⊕ Structural (Wire S.Ob)
  dom := Sum.elim S.dom (Structural.dom Wire.r)
  cod := Sum.elim S.cod (Structural.cod Wire.r)

instance (S : Signature) [DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob :=
  inferInstanceAs (DecidableEq (S.Ob × ℤ))

instance (S : Signature) : Structure S.toMonoidal where
  r := Wire.r
  cup x := .box (.inr (.Cup x))
  cap x := .box (.inr (.Cap x))
  typing_cup x := .box (S := S.toMonoidal) (.inr (.Cup x))
  typing_cap x := .box (S := S.toMonoidal) (.inr (.Cap x))

end DisCoLean.Rigid
