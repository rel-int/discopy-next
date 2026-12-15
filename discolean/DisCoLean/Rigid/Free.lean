import DisCoLean.Rigid.Signature

/-!
# The free rigid category, as theory

`abc.RigidCategory` adds to `abc.MonoidalCategory` the cup and the cap of a
wire and the snake equations. The adjoints of a type, its cups and its caps
are defined from those of its wires by the axioms `cups_coherence` and
`caps_coherence`, which hold by construction, and the transposes of a term
from them.

The snake equations are stated of the wires, which generate those of the
types. The adjoints of a box, `Box.r` and `Box.l`, are not generators here: a
term has its transposes.
-/

namespace DisCoLean.Rigid

open Monoidal (Free Ty)
open FreeMonoid (of ofList toList)

variable {S : Monoidal.Signature} [Structure S]

/-- `Ty.r`: the right adjoints of the wires of a type, in reverse. -/
def r (X : Ty S) : Ty S := ofList ((toList X).map Structure.r).reverse

/-- `Ty.l`: the left adjoints of the wires of a type, in reverse. -/
def l (X : Ty S) : Ty S := ofList ((toList X).map Structure.r.symm).reverse

theorem r_of_mul (x : S.Ob) (X : Ty S) : r (of x * X) = r X * of (Structure.r x) := by
  apply FreeMonoid.toList.injective
  simp [r]

theorem l_of_mul (x : S.Ob) (X : Ty S) : l (of x * X) = l X * of (Structure.r.symm x) := by
  apply FreeMonoid.toList.injective
  simp [l]

/-- `X.r.l == X`. -/
theorem l_r (X : Ty S) : l (r X) = X := by
  apply FreeMonoid.toList.injective
  simp [l, r, List.map_reverse]

/-- `X.l.r == X`. -/
theorem r_l (X : Ty S) : r (l X) = X := by
  apply FreeMonoid.toList.injective
  simp [l, r, List.map_reverse]

/-- `Diagram.cups(X, X.r)`, from a type and its right adjoint to the unit, by
the axiom `cups_coherence`. -/
def cups : (X : List S.Ob) → Free.Hom S (ofList X * r (ofList X)) 1
  | [] => (Free.Hom.id 1).cast (by simp [r]) rfl
  | x :: X =>
    ((((Free.Hom.id (of x)).tensor
        ((cups X).tensor (Free.Hom.id (of (Structure.r x))))).cast rfl (by rw [one_mul])).comp
      (Structure.cup x)).cast
      (by rw [show ofList (x :: X) = of x * ofList X from rfl, r_of_mul]; simp only [mul_assoc])
      rfl

/-- `Diagram.caps(X, X.l)`, from the unit to a type and its left adjoint, by
the axiom `caps_coherence`. -/
def caps : (X : List S.Ob) → Free.Hom S 1 (ofList X * l (ofList X))
  | [] => (Free.Hom.id 1).cast rfl (by simp [l])
  | x :: X =>
    ((Structure.cap x).comp
      (((Free.Hom.id (of x)).tensor
        ((caps X).tensor (Free.Hom.id (of (Structure.r.symm x))))).cast (by rw [one_mul])
          rfl)).cast rfl
      (by rw [show ofList (x :: X) = of x * ofList X from rfl, l_of_mul]; simp only [mul_assoc])

/-- `caps(x.r, x)`: the cap of the right adjoint of a wire, whose left
adjoint is the wire. -/
def cap_r (x : S.Ob) : Free.Hom S 1 (of (Structure.r x) * of x) :=
  (Structure.cap (Structure.r x)).cast rfl (by rw [Equiv.symm_apply_apply])

/-- `cups(x.l, x)`: the cup of the left adjoint of a wire, whose right
adjoint is the wire. -/
def cup_l (x : S.Ob) : Free.Hom S (of (Structure.r.symm x) * of x) 1 :=
  (Structure.cup (Structure.r.symm x)).cast (by rw [Equiv.apply_symm_apply]) rfl

/-- `caps(X.r, X)`: the caps of the right adjoint of a type. -/
def caps_r (A : Ty S) : Free.Hom S 1 (r A * A) :=
  (caps (toList (r A))).cast rfl (by rw [FreeMonoid.ofList_toList, l_r])

/-- `cups(X.l, X)`: the cups of the left adjoint of a type. -/
def cups_l (B : Ty S) : Free.Hom S (l B * B) 1 :=
  (cups (toList (l B))).cast (by rw [FreeMonoid.ofList_toList, r_l]) rfl

/-- `Diagram.transpose`, on the right: between the right adjoints, the other
way. -/
def transpose {A B : Ty S} (f : Free.Hom S A B) : Free.Hom S (r B) (r A) :=
  (((caps_r A).tensor (Free.Hom.id (r B))).comp
    ((((Free.Hom.id (r A)).tensor (f.tensor (Free.Hom.id (r B)))).comp
      ((Free.Hom.id (r A)).tensor (cups (toList B)))).cast (mul_assoc _ _ _).symm rfl)).cast
    (one_mul _) (mul_one _)

/-- `Diagram.transpose`, on the left: between the left adjoints, the other
way. -/
def transpose_left {A B : Ty S} (f : Free.Hom S A B) : Free.Hom S (l B) (l A) :=
  (((Free.Hom.id (l B)).tensor (caps (toList A))).comp
    (((((Free.Hom.id (l B)).tensor f).tensor (Free.Hom.id (l A))).comp
      ((cups_l B).tensor (Free.Hom.id (l A)))).cast (mul_assoc _ _ _) rfl)).cast
    (mul_one _) (one_mul _)

/-- `x @ caps(x.r, x) >> cups(x, x.r) @ x`, the snake on the right of a wire. -/
def snake_right (x : S.Ob) : Free.Hom S (of x) (of x) :=
  (((Free.Hom.id (of x)).tensor (cap_r x)).comp
    (((Structure.cup x).tensor (Free.Hom.id (of x))).cast (mul_assoc _ _ _) rfl)).cast
    (mul_one _) (one_mul _)

/-- `caps(x, x.l) @ x >> x @ cups(x.l, x)`, the snake on the left of a wire. -/
def snake_left (x : S.Ob) : Free.Hom S (of x) (of x) :=
  (((Structure.cap x).tensor (Free.Hom.id (of x))).comp
    (((Free.Hom.id (of x)).tensor (cup_l x)).cast (mul_assoc _ _ _).symm rfl)).cast
    (one_mul _) (mul_one _)

/-- A constructor for each side of the axiom `snake_equations` of
`abc.RigidCategory`, between two typed terms of the same boundary. -/
inductive Ax : ∀ {A B : Ty S}, Free.Hom S A B → Free.Hom S A B → Type
  /-- `x @ caps(x.r, x) >> cups(x, x.r) @ x == id(x)`. -/
  | snake_right (x : S.Ob) : Ax (snake_right x) (Free.Hom.id (of x))
  /-- `caps(x, x.l) @ x >> x @ cups(x.l, x) == id(x)`. -/
  | snake_left (x : S.Ob) : Ax (snake_left x) (Free.Hom.id (of x))

/-- The free rigid category: the terms of `abc.MonoidalCategory` on the
boxes, the cups and the caps, up to its axioms and the snake equations. -/
abbrev Free (S : Signature) := Monoidal.Free S.toMonoidal

instance (S : Signature) : Monoidal.Free.Axioms S.toMonoidal := { Ax := Ax }

end DisCoLean.Rigid
