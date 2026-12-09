import DisCoLean.Monoidal.Signature

/-!
# Plumbing: what a level absorbs into its layers

`Layer.plumbing` is the class of the components of a layer that are not
generators: types for `monoidal`, and permutations for `symmetric`. Plumbing
tensors, with the empty type as unit, and a type is plumbing: it is a monoid
over the monoid of types. A level below `monoidal` gives its own, and reuses
`Layer` and `Diagram` as they are.

Plumbing checks itself, as `Permutation.__init__` does: every `p : P` is typed.
-/

namespace DisCoLean.Monoidal

/-- The arrows a level absorbs into its layers: a strict monoidal category on
the types whose every arrow has a domain and a codomain. -/
class Plumbing (S : Signature) (P : Type) [Monoid P] where
  dom : P →* Ty S
  cod : P →* Ty S
  /-- A type, as plumbing. -/
  id : Ty S →* P
  dom_id (X : Ty S) : dom (id X) = X
  cod_id (X : Ty S) : cod (id X) = X

/-- `monoidal.Layer.plumbing = Ty`: the plumbing of `monoidal` is its types. -/
@[reducible] def Plumbing.ty (S : Signature) : Plumbing S (Ty S) where
  dom := MonoidHom.id _
  cod := MonoidHom.id _
  id := MonoidHom.id _
  dom_id _ := rfl
  cod_id _ := rfl

instance {S : Signature} : Plumbing S (Ty S) := Plumbing.ty S

end DisCoLean.Monoidal
