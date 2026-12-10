import Mathlib.Logic.Equiv.Bool
import DisCoLean.Rigid.Signature

/-!
# Signatures of pivotal diagrams

`discopy.pivotal` has the generators of `discopy.rigid`, on wires whose left
and right adjoints coincide: a `pivotal.Wire` is an object that is an adjoint
or not.
-/

namespace DisCoLean.Pivotal

open Monoidal (Free)
open FreeMonoid (of)

/-- The adjoints of a monoidal signature, where the left and the right one
coincide: the axiom `self_dual` of `abc.PivotalCategory`. -/
class Structure (S : Monoidal.Signature) extends Rigid.Structure S where
  r_r (x : S.Ob) : r (r x) = x

/-- `x.l == x.r`. -/
theorem symm_apply {S : Monoidal.Signature} [Structure S] (x : S.Ob) :
    (Rigid.Structure.r (S := S)).symm x = Rigid.Structure.r x := by
  rw [Equiv.symm_apply_eq, Structure.r_r]

/-- `pivotal.Wire(name, z)`: an object, an adjoint or not. -/
abbrev Wire (Ob : Type) := Ob × Bool

/-- `Wire.r`, which is `Wire.l`. -/
def Wire.r {Ob : Type} : Wire Ob ≃ Wire Ob := Equiv.prodCongr (Equiv.refl Ob) Equiv.boolNot

theorem Wire.r_r {Ob : Type} (x : Wire Ob) : Wire.r (Wire.r x) = x := by
  obtain ⟨a, z⟩ := x
  cases z <;> rfl

/-- The objects and the boxes that generate a free pivotal category: a wire
is an object with a flag for its adjoint. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → FreeMonoid (Wire Ob)
  cod : Box → FreeMonoid (Wire Ob)

/-- The monoidal signature of the level: its wires, its boxes, its cups and
its caps. -/
def Signature.toMonoidal (S : Signature) : Monoidal.Signature where
  Ob := Wire S.Ob
  Box := S.Box ⊕ Rigid.Structural (Wire S.Ob)
  dom := Sum.elim S.dom (Rigid.Structural.dom Wire.r)
  cod := Sum.elim S.cod (Rigid.Structural.cod Wire.r)

instance (S : Signature) [DecidableEq S.Ob] : DecidableEq S.toMonoidal.Ob :=
  inferInstanceAs (DecidableEq (S.Ob × Bool))

instance (S : Signature) : Structure S.toMonoidal where
  r := Wire.r
  cup x := .box (.inr (.Cup x))
  cap x := .box (.inr (.Cap x))
  typing_cup x := .box (S := S.toMonoidal) (.inr (.Cup x))
  typing_cap x := .box (S := S.toMonoidal) (.inr (.Cap x))
  r_r := Wire.r_r

end DisCoLean.Pivotal
