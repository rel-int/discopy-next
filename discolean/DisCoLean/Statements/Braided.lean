import DisCoLean.Braided

/-!
# The free braided category and its diagrams

`Braided.Free` is the free braided category as theory: the terms of the rules of
`abc.MonoidalCategory` on the generators of the level, up to its axioms and
those of `abc.BraidedCategory`. Its diagrams are monoidal diagrams on these generators,
and coherence relates the two: `Statements.Doctrine.free`, which holds of
every module with the stages of `Doctrine.Complete`.
-/

namespace DisCoLean.Statements.Braided
open _root_.DisCoLean.Braided CategoryTheory
open _root_.DisCoLean.Monoidal (Ty)
open FreeMonoid (of)

variable (S : _root_.DisCoLean.Braided.Signature)

/-- The axiom `braid_then_inverse`.
Rules out: a braid with no inverse. -/
theorem braid_then_inverse (x y : S.toMonoidal.Ob) :
    Monoidal.Free.Rel (S := S.toMonoidal)
      ((Structure.braid x y).comp (Structure.braid_inverse x y)).val
      (Monoidal.Free.Hom.id (of x * of y)).val :=
  .ax (Ax.braid_then_inverse x y)

/-- The axiom `braid_naturality`: two terms side by side then the braid of
their codomains is the braid of their domains then the terms in the other
order.
Rules out: a braid of types that is not natural, e.g. one built from the
wires in the wrong order. -/
theorem braid_naturality {A B C D : Ty S.toMonoidal} (f : Monoidal.Free.Hom S.toMonoidal A B)
    (g : Monoidal.Free.Hom S.toMonoidal C D) :
    Monoidal.Free.Rel ((f.tensor g).comp (braid (FreeMonoid.toList B) D)).val
      ((braid (FreeMonoid.toList A) C).comp (g.tensor f)).val :=
  .ax (Ax.braid_naturality f g)

end DisCoLean.Statements.Braided
