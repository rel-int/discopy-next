import DisCoLean.Monoidal.Signature

/-!
# Plumbing: what a level absorbs into its layers

`Layer.plumbing` is the class of the components of a layer that are not
generators: types for `monoidal`, and permutations for `symmetric`. Plumbing
tensors, with the empty type as unit, and a type is plumbing: it is a monoid
over the monoid of types. A level below `monoidal` gives its own, and reuses
`Layer` and `Diagram` as they are.

Plumbing checks itself, as `Permutation.__init__` does: every `p : P` is typed.
It composes, `Permutation.then`, on matching types: a layer of plumbing under
another merges into one, which is the step `Layer.Merge` of
`DisCoLean.Monoidal.Congruence`. It is natural in its wires, `Plumbing.Natural`:
a box slides through the plumbing under it when that plumbing carries the
codomain of the box as a block, `symmetric.Slide`, which is the step
`Layer.Slide` there.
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
  /-- `p >> q`, on matching types. -/
  comp (p q : P) : cod p = dom q → P
  dom_comp {p q : P} (h : cod p = dom q) : dom (comp p q h) = dom p
  cod_comp {p q : P} (h : cod p = dom q) : cod (comp p q h) = cod q
  /-- A type is the identity of composition. -/
  id_comp (p : P) (h : cod (id (dom p)) = dom p) : comp (id (dom p)) p h = p
  comp_id (p : P) (h : cod p = dom (id (cod p))) : comp p (id (cod p)) h = p
  comp_assoc {p q r : P} (hpq : cod p = dom q) (hqr : cod q = dom r)
    (h : cod (comp p q hpq) = dom r) (h' : cod p = dom (comp q r hqr)) :
    comp (comp p q hpq) r h = comp p (comp q r hqr) h'
  /-- Composition and tensor interchange: the plumbing of a level is a strict
  monoidal category on its types. -/
  comp_mul {p p' q q' : P} (h : cod p = dom q) (h' : cod p' = dom q')
    (hh : cod (p * p') = dom (q * q')) :
    comp (p * p') (q * q') hh = comp p q h * comp p' q' h'

namespace Plumbing

  variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P]

  theorem comp_id_of_eq {p q : P} (hq : q = id (cod (S := S) p)) (h : cod (S := S) p = dom q) :
      comp p q h = p := by
    subst hq
    exact comp_id p h

  theorem id_comp_of_eq {p q : P} (hp : p = id (dom (S := S) q)) (h : cod (S := S) p = dom q) :
      comp p q h = q := by
    subst hp
    exact id_comp q h

  theorem comp_id_id (X : Ty S) (h : cod (S := S) (id X : P) = dom (id X : P)) :
      comp (id X : P) (id X) h = id X :=
    comp_id_of_eq (by rw [cod_id]) h

  /-- Plumbing whiskered on both sides composes as it does in the middle. -/
  theorem comp_whisker (X : Ty S) {p q : P} (Y : Ty S) (h : cod (S := S) p = dom q)
      (hh : cod (S := S) (id X * p * id Y) = dom (id X * q * id Y)) :
      comp (id X * p * id Y) (id X * q * id Y) hh = id X * comp p q h * id Y := by
    have h1 : cod (S := S) (id X * p : P) = dom (id X * q) := by
      simp only [map_mul, cod_id, dom_id, h]
    have h2 : cod (S := S) (id X : P) = dom (id X : P) := by rw [cod_id, dom_id]
    have h3 : cod (S := S) (id Y : P) = dom (id Y : P) := by rw [cod_id, dom_id]
    rw [comp_mul h1 h3, comp_mul h2 h, comp_id_id (P := P) X h2, comp_id_id (P := P) Y h3]

  include S in
  /-- Plumbing that tensors into the empty one is empty: a layer has no
  plumbing hidden in its empty types. -/
  theorem eq_one_of_mul_eq_one {p q : P} (h : p * q = 1) : p = 1 ∧ q = 1 := by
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
  comp X _ _ := X
  dom_comp _ := rfl
  cod_comp h := h
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  comp_assoc _ _ _ _ := rfl
  comp_mul _ _ _ := rfl

instance {S : Signature} : Plumbing S (Ty S) := Plumbing.ty S

@[simp] theorem Plumbing.ty_dom {S : Signature} (X : Ty S) :
    Plumbing.dom (S := S) (P := Ty S) X = X := rfl

@[simp] theorem Plumbing.ty_cod {S : Signature} (X : Ty S) :
    Plumbing.cod (S := S) (P := Ty S) X = X := rfl

@[simp] theorem Plumbing.ty_id {S : Signature} (X : Ty S) :
    Plumbing.id (S := S) (P := Ty S) X = X := rfl

@[simp] theorem Plumbing.ty_comp {S : Signature} (X Y : Ty S) (h : X = Y) :
    Plumbing.comp (S := S) (P := Ty S) X Y h = X := rfl

/-- Plumbing is natural in its wires: `Slide X Y X' Y' A B q p` says that `p`
is `q` with the block `B` of its domain after `X`, which `q` carries to after
`X'`, replaced by `A`. A box `b : A → B` whiskered by `X` and `Y` then `q` is
`p` then `b` whiskered by `X'` and `Y'`, the step `Layer.Slide` of
`DisCoLean.Monoidal.Congruence` and `symmetric.Slide`. -/
class Plumbing.Natural (S : Signature) (P : Type) [Monoid P] [Plumbing S P] where
  Slide (X Y X' Y' A B : Ty S) (q p : P) : Prop
  dom_slide {X Y X' Y' A B : Ty S} {q p : P} : Slide X Y X' Y' A B q p →
    Plumbing.dom (S := S) q = X * B * Y ∧ Plumbing.dom (S := S) p = X * A * Y
  cod_slide {X Y X' Y' A B : Ty S} {q p : P} : Slide X Y X' Y' A B q p →
    Plumbing.cod (S := S) q = X' * B * Y' ∧ Plumbing.cod (S := S) p = X' * A * Y'
  /-- A slide whiskered is a slide. -/
  slide_whisker {X Y X' Y' A B : Ty S} {q p : P} (W V : Ty S) : Slide X Y X' Y' A B q p →
    Slide (W * X) (Y * V) (W * X') (Y' * V) A B
      ((Plumbing.id W : P) * q * Plumbing.id V) ((Plumbing.id W : P) * p * Plumbing.id V)

/-- A type slides under a box on the nose: the box stays where it is. -/
@[reducible] def Plumbing.Natural.ty (S : Signature) : Plumbing.Natural S (Ty S) where
  Slide X Y X' Y' A B q p := q = X * B * Y ∧ p = X * A * Y ∧ X' = X ∧ Y' = Y
  dom_slide h := ⟨h.1, h.2.1⟩
  cod_slide h := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  slide_whisker W V h := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [mul_assoc]

instance {S : Signature} : Plumbing.Natural S (Ty S) := Plumbing.Natural.ty S

end DisCoLean.Monoidal
