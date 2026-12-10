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
  /-- Plumbing that tensors into a type is types: the tensor is side by
  side, so a layer keeps its boxes when it is whiskered. It holds of types,
  braids, permutations and Brauer diagrams. -/
  eq_id_of_mul_eq_id {p q : P} : p * q = id (dom (p * q)) → p = id (dom p) ∧ q = id (dom q)

namespace Plumbing

  /-- Plumbing that tensors into the empty one is empty: a layer has no
  plumbing hidden in its empty types. -/
  theorem eq_one_of_mul_eq_one {S : Signature} {P : Type} [Monoid P] [Plumbing S P] {p q : P}
      (h : p * q = 1) : p = 1 ∧ q = 1 := by
    have hd : dom (S := S) p * dom (S := S) q = 1 := by rw [← map_mul, h, map_one]
    have hd' : dom (S := S) p = 1 ∧ dom (S := S) q = 1 := List.append_eq_nil_iff.1 hd
    obtain ⟨hp, hq⟩ := eq_id_of_mul_eq_id (S := S) (p := p) (q := q) (by rw [h, map_one, map_one])
    exact ⟨by rw [hp, hd'.1, map_one], by rw [hq, hd'.2, map_one]⟩

end Plumbing

/-- `monoidal.Layer.plumbing = Ty`: the plumbing of `monoidal` is its types. -/
@[reducible] def Plumbing.ty (S : Signature) : Plumbing S (Ty S) where
  dom := MonoidHom.id _
  cod := MonoidHom.id _
  id := MonoidHom.id _
  dom_id _ := rfl
  cod_id _ := rfl
  eq_id_of_mul_eq_id _ := ⟨rfl, rfl⟩

instance {S : Signature} : Plumbing S (Ty S) := Plumbing.ty S

@[simp] theorem Plumbing.ty_dom {S : Signature} (X : Ty S) :
    Plumbing.dom (S := S) (P := Ty S) X = X := rfl

@[simp] theorem Plumbing.ty_cod {S : Signature} (X : Ty S) :
    Plumbing.cod (S := S) (P := Ty S) X = X := rfl

@[simp] theorem Plumbing.ty_id {S : Signature} (X : Ty S) :
    Plumbing.id (S := S) (P := Ty S) X = X := rfl

end DisCoLean.Monoidal
