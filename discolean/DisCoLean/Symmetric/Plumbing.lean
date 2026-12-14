import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Induction
import DisCoLean.Monoidal.Diagram
import DisCoLean.Symmetric.Signature
import DisCoLean.Mathlib.GroupTheory.Perm.Coxeter

/-!
# Permutations: the plumbing of symmetric diagrams

`symmetric.Permutation(dom, perm)` is the plumbing of a symmetric layer, as
`Layer.plumbing = (monoidal.Ty, Permutation)`: a permutation of typed wires,
where output wire `i` comes from input wire `perm[i]`. Permutations tensor
side by side, and an identity permutation is its type: they are plumbing in
the sense of `Monoidal.Plumbing`, so that `Monoidal.Layer` and
`Monoidal.Diagram` are those of `symmetric` as they are.

That a permutation absorbs the axioms of `abc.SymmetricCategory`, i.e. that
these diagrams are equivalent to those of `Symmetric/Coherence.lean` whose
swaps are boxes, rests on Moore's presentation of the symmetric group,
`Equiv.Perm.exists_coxeterSystem`. It is not stated here yet: it is a
`Monoidal.Gluing` of permutations by swaps, a transposition for each swap and
a word of adjacent swaps for each permutation, and it needs the steps that
symmetric diagrams are compared up to, the composition of two layers of
plumbing and the naturality of a permutation, as `symmetric.Slide`.
-/

namespace DisCoLean.Symmetric

open Monoidal (Ty Plumbing)
open FreeMonoid (toList ofList)

/-- A list is read in the order of its indices. -/
theorem filterMap_range_getElem? {α : Type} (l : List α) :
    (List.range l.length).filterMap (l[·]?) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have h : (List.range l.length).filterMap ((l ++ [a])[·]?) =
        (List.range l.length).filterMap (l[·]?) :=
      List.filterMap_congr fun i hi => List.getElem?_append_left (List.mem_range.1 hi)
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append, h, ih]
    simp

/-- `symmetric.Permutation(dom, perm)`, with what `Permutation.__init__`
checks: `perm` is a permutation of the wires of `dom`. -/
@[ext] structure Permutation (S : Monoidal.Signature) where
  dom : Ty S
  perm : List ℕ
  valid : perm.Perm (List.range dom.length)

namespace Permutation

  variable {S : Monoidal.Signature}

  instance [DecidableEq S.Ob] : DecidableEq (Permutation S) := fun p q =>
    decidable_of_iff (p.dom = q.dom ∧ p.perm = q.perm) Permutation.ext_iff.symm

  /-- `Permutation.cod`: the wires of the domain, permuted. -/
  def cod (p : Permutation S) : Ty S := ofList (p.perm.filterMap ((toList p.dom)[·]?))

  theorem lt_of_mem (p : Permutation S) {i : ℕ} (h : i ∈ p.perm) : i < (toList p.dom).length :=
    List.mem_range.1 (p.valid.mem_iff.1 h)

  theorem length_perm (p : Permutation S) : p.perm.length = p.dom.length := by
    rw [p.valid.length_eq, List.length_range]

  /-- `Permutation.tensor`: side by side, the wires of the right one shifted. -/
  instance : Mul (Permutation S) where
    mul p q := ⟨p.dom * q.dom, p.perm ++ q.perm.map (p.dom.length + ·), by
      rw [FreeMonoid.length_mul, List.range_add]
      exact p.valid.append (q.valid.map _)⟩

  /-- The permutation of no wire. -/
  instance : One (Permutation S) := ⟨⟨1, [], .refl _⟩⟩

  /-- `Permutation.id`: a type, as the permutation that moves none of its
  wires. -/
  def id (X : Ty S) : Permutation S := ⟨X, List.range X.length, .refl _⟩

  instance : Monoid (Permutation S) where
    mul_assoc p q r := by
      apply Permutation.ext
      · exact mul_assoc p.dom q.dom r.dom
      · show (p.perm ++ q.perm.map (p.dom.length + ·)) ++
          r.perm.map ((p.dom * q.dom).length + ·) =
            p.perm ++ (q.perm ++ r.perm.map (q.dom.length + ·)).map (p.dom.length + ·)
        simp [FreeMonoid.length_mul, Function.comp_def, add_assoc]
    one_mul p := by
      apply Permutation.ext
      · exact one_mul p.dom
      · show [] ++ p.perm.map ((1 : Ty S).length + ·) = p.perm
        simp
    mul_one p := by
      apply Permutation.ext
      · exact mul_one p.dom
      · show p.perm ++ [].map (p.dom.length + ·) = p.perm
        simp

  /-- The codomain of a tensor is the tensor of the codomains. -/
  theorem cod_mul (p q : Permutation S) : cod (p * q) = cod p * cod q := by
    have h1 : p.perm.filterMap ((toList p.dom ++ toList q.dom)[·]?) =
        p.perm.filterMap ((toList p.dom)[·]?) :=
      List.filterMap_congr fun i hi => List.getElem?_append_left (p.lt_of_mem hi)
    have h2 : (q.perm.map ((toList p.dom).length + ·)).filterMap
        ((toList p.dom ++ toList q.dom)[·]?) = q.perm.filterMap ((toList q.dom)[·]?) := by
      rw [List.filterMap_map]
      refine List.filterMap_congr fun i _ => ?_
      show (toList p.dom ++ toList q.dom)[(toList p.dom).length + i]? = (toList q.dom)[i]?
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    show ofList ((p.perm ++ q.perm.map ((toList p.dom).length + ·)).filterMap
      ((toList p.dom ++ toList q.dom)[·]?)) = _
    rw [List.filterMap_append, h1, h2]
    rfl

  /-- `Layer.plumbing = (monoidal.Ty, Permutation)`: permutations are plumbing,
  and one that tensors into a type is types. -/
  instance : Plumbing S (Permutation S) where
    dom := ⟨⟨Permutation.dom, rfl⟩, fun _ _ => rfl⟩
    cod := ⟨⟨cod, rfl⟩, cod_mul⟩
    id := ⟨⟨id, rfl⟩, fun X Y => by
      apply Permutation.ext
      · rfl
      · show List.range (X * Y).length =
          List.range X.length ++ (List.range Y.length).map (X.length + ·)
        rw [FreeMonoid.length_mul, List.range_add]⟩
    dom_id _ := rfl
    cod_id X := congrArg ofList (filterMap_range_getElem? (toList X))
    eq_id_of_mul_eq_id {p q} h := by
      have hperm : p.perm ++ q.perm.map (p.dom.length + ·) =
          List.range p.dom.length ++ (List.range q.dom.length).map (p.dom.length + ·) := by
        rw [← List.range_add, ← FreeMonoid.length_mul]
        exact congrArg Permutation.perm h
      obtain ⟨h1, h2⟩ := List.append_inj hperm (by rw [p.length_perm, List.length_range])
      exact ⟨Permutation.ext rfl h1, Permutation.ext rfl
        ((List.map_inj_right fun _ _ => Nat.add_left_cancel).1 h2)⟩

end Permutation

/-- The boxes of a symmetric signature, without its swaps: the generators of
its diagrams, whose swaps are plumbing. -/
def Signature.boxes (S : Signature) : Monoidal.Signature := ⟨S.Ob, S.Box, S.dom, S.cod⟩

instance (S : Signature) [h : DecidableEq S.Ob] : DecidableEq S.boxes.Ob := h

/-- `symmetric.Diagram`: an arrow of layers whose plumbing is types and
permutations. -/
abbrev Diagram (S : Signature) [DecidableEq S.Ob] :=
  Monoidal.Diagram S.boxes (Permutation S.boxes)

end DisCoLean.Symmetric
