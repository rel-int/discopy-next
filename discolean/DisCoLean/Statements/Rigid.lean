import DisCoLean.Rigid

/-!
# The free rigid category and its diagrams

`Rigid.Free` is the free rigid category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.RigidCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Rigid
open _root_.DisCoLean.Rigid CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Rigid.Signature)

/-- The axiom `snake_equations`, on a wire and on the right.
Rules out: a cup and a cap that do not cancel. -/
theorem snake_right (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (.tensor (.id (of x)) (Structure.cap (Structure.r x)).val)
        (.tensor (Structure.cup x).val (.id (of x)))) (.id (of x)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.snake_right x)
  h

/-- The axiom `snake_equations`, on a wire and on the left. -/
theorem snake_left (x : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      (.comp (.tensor (Structure.cap x).val (.id (of x)))
        (.tensor (.id (of x)) (Structure.cup (Structure.r.symm x)).val)) (.id (of x)) :=
  have h := Monoidal.Free.Rel.ax (S := S.toMonoidal) (Ax.snake_left x)
  h

/-- A wire is the left adjoint of its right adjoint, and a type too.
Rules out: adjoints of a type that do not reverse its wires. -/
theorem l_r (X : Ty S.toMonoidal) : l (r X) = X ∧ r (l X) = X :=
  ⟨_root_.DisCoLean.Rigid.l_r X, _root_.DisCoLean.Rigid.r_l X⟩

end DisCoLean.Statements.Rigid
