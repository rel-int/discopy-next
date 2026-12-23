import DisCoLean.Hyperdoctrine
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Data.ZMod.Defs

/-! # Adjointness in foundations

The mathematical content of F. William Lawvere, *Adjointness in foundations* (Dialectica 23,
1969, [TAC Reprints 16](http://www.tac.mta.ca/tac/reprints/articles/16/tr16.pdf)), with the
pages of the reprint. The paper has no numbered statements. The definition of a hyperdoctrine
and its examples are in `DisCoLean.Hyperdoctrine`; this file holds what the paper says about
adjoint situations, cartesian closed categories and hyperdoctrines. Lawvere composes in
diagrammatic order, `f.g`, which is `f ≫ g` here.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

universe w v u

namespace DisCoLean.LawvereAdjointness

/-! ## Section 3: cartesian closed categories -/

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The name `⌜f⌝ : 1 ⟶ Y ^ A` of a morphism `f : A ⟶ Y` (page 10). -/
def name {A Y : C} [Closed A] (f : A ⟶ Y) : 𝟙_ C ⟶ (ihom A).obj Y :=
  MonoidalClosed.curry (fst A (𝟙_ C) ≫ f)

end Cartesian

/-! ## Section 3: recursion

The lemmas behind the claim of page 13 that a cartesian closed category with recursion has
infinitely many numerals as soon as it has an endomorphism that is not an identity. -/

section Iter

open Fin.NatCast

variable {C : Type u} [Category.{v} C]

/-- `t` composed with itself `n` times. -/
def iter {A : C} (t : A ⟶ A) : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | n + 1 => iter t n ≫ t

theorem iter_add {A : C} (t : A ⟶ A) (n k : ℕ) : iter t (n + k) = iter t n ≫ iter t k := by
  induction k with
  | zero => simp [iter]
  | succ k ih => rw [← Nat.add_assoc, iter, ih, iter, Category.assoc]

theorem iter_mul {A : C} (t : A ⟶ A) (k q : ℕ) (h : iter t k = 𝟙 A) : iter t (k * q) = 𝟙 A := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, h, Category.id_comp]

theorem iter_comm {A B : C} {t : A ⟶ A} {t' : B ⟶ B} {g : A ⟶ B} (h : t ≫ g = g ≫ t') (n : ℕ) :
    iter t n ≫ g = g ≫ iter t' n := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, iter, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

theorem map_iter {D : Type*} [Category D] (G : C ⥤ D) {A : C} (t : A ⟶ A) (n : ℕ) :
    G.map (iter t n) = iter (G.map t) n := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, iter, G.map_comp, ih]

/-- If `iter t n = iter t (n + d)` for every endomorphism `t`, with `0 < d`, then the category is
thin: a rotation of `d + 1` copies of `B` must be the identity. -/
theorem thin_of_iter [CartesianMonoidalCategory C] {n d : ℕ} (hd : 0 < d)
    (hall : ∀ (A : C) (t : A ⟶ A), iter t n = iter t (n + d)) {X B : C} (f g : X ⟶ B) :
    f = g := by
  let c : (∏ᶜ fun _ : Fin (d + 1) => B) ⟶ ∏ᶜ fun _ : Fin (d + 1) => B :=
    Pi.lift fun i => Pi.π _ (i + 1)
  have hc : ∀ (j : ℕ) (i : Fin (d + 1)), iter c j ≫ Pi.π (fun _ : Fin (d + 1) => B) i =
      Pi.π (fun _ : Fin (d + 1) => B) (i + (j : Fin (d + 1))) := by
    intro j
    induction j with
    | zero => intro i; simp [iter]
    | succ j ih =>
      intro i
      have hcπ : c ≫ Pi.π (fun _ : Fin (d + 1) => B) i =
          Pi.π (fun _ : Fin (d + 1) => B) (i + 1) := by simp [c]
      rw [iter, Category.assoc, hcπ, ih]
      congr 1
      rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (j : Fin (d + 1))]
  have hk : iter c (d + 1) = 𝟙 _ := Pi.hom_ext _ _ fun i => by
    rw [hc, Fin.natCast_self, add_zero, Category.id_comp]
  have hd' : iter c d = 𝟙 _ := by
    have h1 := hall _ c
    calc iter c d = iter c ((d + 1) * n) ≫ iter c d := by rw [iter_mul _ _ _ hk, Category.id_comp]
      _ = iter c (n + d + ((d + 1) * n - n)) := by
        rw [← iter_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      _ = iter c n ≫ iter c ((d + 1) * n - n) := by rw [iter_add, ← h1]
      _ = iter c ((d + 1) * n) := by
        rw [← iter_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      _ = 𝟙 _ := iter_mul _ _ _ hk
  have c1 : c = 𝟙 _ := by
    calc c = iter c d ≫ c := by rw [hd', Category.id_comp]
      _ = 𝟙 _ := hk
  let l : X ⟶ ∏ᶜ fun _ : Fin (d + 1) => B := Pi.lift fun i => if i = 0 then f else g
  have h01 : (1 : Fin (d + 1)) ≠ 0 := by
    rw [Ne, Fin.one_eq_zero_iff]; omega
  calc f = l ≫ Pi.π _ 0 := by simp [l]
    _ = l ≫ c ≫ Pi.π _ 0 := by rw [c1, Category.id_comp]
    _ = g := by simp [c, l, h01]

end Iter

/-! ## Section 3: hyperdoctrines -/

section Hyperdoctrine

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]

/-- The graph `1_X Σ⟨X, f⟩` of a term `f : X ⟶ Y`, an attribute of type `X × Y` (page 12). -/
def graph (D : ExistentialDoctrine T) {X Y : T} (f : X ⟶ Y) : D.Attr (X ⊗ Y) :=
  (D.exists (lift (𝟙 X) f)).obj (𝟙_ _)

end Hyperdoctrine

/-- The support of a family of sets: the elements whose set is not empty. It is the direct image
of the set over `X` that the family describes (page 13). -/
def support {X : Type u} (φ : Discrete X ⥤ Type u) : Set X := {x | Nonempty (φ.obj ⟨x⟩)}

end DisCoLean.LawvereAdjointness
