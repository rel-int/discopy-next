import Mathlib.Data.Fin.Tuple.Basic

/-!
# The diagrams of `discopy.peirce.beta`

A beta diagram is a frobenius diagram with a region colour, the calculus of
neo-Peircean relations of Bonchi, Di Giorgio, Haydon and Sobociński
(arXiv:2401.07055). It is built from

- `box R`, a relation symbol `R : n → m`, i.e. `beta.Box`
- `id n`, `swap n m` and `spider a b n`, the spider with `a` legs in and `b`
  legs out on `n` wires, i.e. `beta.Spider(a, b, x ** n)`: copy, merge,
  discard, start, cup and cap are spiders on one wire
- `comp c d`, `tensor c d` and `cut c`, i.e. `>>`, `@` and `beta.Cut`

The model has one sort, as the paper does: every wire is `x`. A diagram is
given without its colours, as `beta.Diagram.uncoloured` gives it, since the
colour of every region inside it is fixed by the number of cuts around it:
a `Region` says the colour of the outermost one. A `Model` interprets the
wire as a type `X`, possibly empty, and each box as a relation, as
`beta.Model` does with a finite set; a diagram denotes the relation that
`beta.Model.functor` computes, a cut its complement, and a black diagram is
the complement of the white one, as `beta.Model.__call__` reads it.

The model mirrors `discopy/peirce/beta.py` as of `fd66a5b27`.
-/

namespace DisCoLean.Peirce.Beta

/-- A monoidal signature: relation symbols, each with a number of wires in
and out. -/
structure Signature where
  Rel : Type
  dom : Rel → ℕ
  cod : Rel → ℕ

/-- The two colours of a region, `alpha.white` the page and `alpha.black`
the inside of an odd number of cuts. -/
inductive Region
  | white
  | black
  deriving DecidableEq, Repr

/-- The other colour, `alpha.NEGATIVE`. -/
def Region.negative : Region → Region
  | .white => .black
  | .black => .white

variable {S : Signature}

/-- The beta diagrams of a signature, typed by their numbers of wires in and
out. -/
inductive Diagram (S : Signature) : ℕ → ℕ → Type
  | box (R : S.Rel) : Diagram S (S.dom R) (S.cod R)
  | id (n : ℕ) : Diagram S n n
  | swap (n m : ℕ) : Diagram S (n + m) (m + n)
  | spider (a b n : ℕ) : Diagram S (a * n) (b * n)
  | comp {n k m : ℕ} : Diagram S n k → Diagram S k m → Diagram S n m
  | tensor {n m n' m' : ℕ} :
      Diagram S n m → Diagram S n' m' → Diagram S (n + n') (m + m')
  | cut {n m : ℕ} : Diagram S n m → Diagram S n m

/-- A model of a signature in a type `X`, its one sort: a relation for each
box, between the values of its wires in and out. -/
structure Model (S : Signature) (X : Type*) where
  rel : (R : S.Rel) → (Fin (S.dom R) → X) → (Fin (S.cod R) → X) → Prop

namespace Diagram

variable {X : Type*} (M : Model S X)

/-- The relation a diagram denotes in a model, with every region read as
white: a spider relates the values whose `k`-th wire on every leg is the
`k`-th wire of its centre, `centres[i % width]` in `beta.Graph.plumb`. -/
def sem : {n m : ℕ} → Diagram S n m → (Fin n → X) → (Fin m → X) → Prop
  | _, _, box R, x, y => M.rel R x y
  | _, _, id _, x, y => y = x
  | _, _, swap n m, x, y => y = Fin.append (x ∘ Fin.natAdd n) (x ∘ Fin.castAdd m)
  | _, _, spider _ _ k, x, y =>
      ∃ z : Fin k → X, (∀ p, x p = z (Fin.modNat p)) ∧ ∀ q, y q = z (Fin.modNat q)
  | _, _, comp c d, x, y => ∃ z, sem c x z ∧ sem d z y
  | _, _, tensor c d, x, y =>
      sem c (x ∘ Fin.castAdd _) (y ∘ Fin.castAdd _)
        ∧ sem d (x ∘ Fin.natAdd _) (y ∘ Fin.natAdd _)
  | _, _, cut c, x, y => ¬ sem c x y

/-- The relation a diagram denotes in a region: the complement of the white
one in the black region, as `alpha.Model.__call__` reads it. -/
def eval : Region → Diagram S n m → (Fin n → X) → (Fin m → X) → Prop
  | .white, c, x, y => sem M c x y
  | .black, c, x, y => ¬ sem M c x y

@[simp] theorem sem_box (R : S.Rel) (x y) : sem M (box R) x y ↔ M.rel R x y := Iff.rfl
@[simp] theorem sem_id (n : ℕ) (x y : Fin n → X) : sem M (id n) x y ↔ y = x := Iff.rfl
@[simp] theorem sem_comp {n k m} (c : Diagram S n k) (d : Diagram S k m) (x y) :
    sem M (comp c d) x y ↔ ∃ z, sem M c x z ∧ sem M d z y := Iff.rfl
@[simp] theorem sem_tensor {n m n' m'} (c : Diagram S n m) (d : Diagram S n' m') (x y) :
    sem M (tensor c d) x y ↔ sem M c (x ∘ Fin.castAdd _) (y ∘ Fin.castAdd _)
      ∧ sem M d (x ∘ Fin.natAdd _) (y ∘ Fin.natAdd _) := Iff.rfl
@[simp] theorem sem_cut {n m} (c : Diagram S n m) (x y) :
    sem M (cut c) x y ↔ ¬ sem M c x y := Iff.rfl
@[simp] theorem sem_spider (a b n : ℕ) (x y) :
    sem M (spider a b n : Diagram S _ _) x y
      ↔ ∃ z : Fin n → X, (∀ p, x p = z (Fin.modNat p)) ∧ ∀ q, y q = z (Fin.modNat q) :=
  Iff.rfl
@[simp] theorem sem_swap (n m : ℕ) (x y) :
    sem M (swap n m : Diagram S _ _) x y
      ↔ y = Fin.append (x ∘ Fin.natAdd n) (x ∘ Fin.castAdd m) := Iff.rfl

@[simp] theorem eval_white {n m} (c : Diagram S n m) (x y) :
    eval M .white c x y ↔ sem M c x y := Iff.rfl
@[simp] theorem eval_black {n m} (c : Diagram S n m) (x y) :
    eval M .black c x y ↔ ¬ sem M c x y := Iff.rfl

/-- A diagram along equal numbers of wires. -/
def cast {n m n' m' : ℕ} (h : n = n') (h' : m = m') (c : Diagram S n m) :
    Diagram S n' m' :=
  h ▸ h' ▸ c

@[simp] theorem sem_cast {n m n' m'} (h : n = n') (h' : m = m') (c : Diagram S n m) (x y) :
    sem M (c.cast h h') x y ↔ sem M c (x ∘ Fin.cast h) (y ∘ Fin.cast h') := by
  subst h h'
  rfl

/-- The complement of a diagram, its cut, or `c` when it is the cut of `c`,
so that the diagram of a formula has no double cut its connectives make:
`alpha.complement`. -/
def complement : {n m : ℕ} → Diagram S n m → Diagram S n m
  | _, _, cut c => c
  | _, _, c => cut c

@[simp] theorem sem_complement {n m} (c : Diagram S n m) (x y) :
    sem M (complement c) x y ↔ ¬ sem M c x y := by
  cases c <;> simp [complement]

/-- The spider with one leg in and none out on `n` wires, which discards
them. -/
def discard (n : ℕ) : Diagram S n 0 :=
  (spider 1 0 n).cast (Nat.one_mul n) (Nat.zero_mul n)

/-- The spider with one leg in and two out on `n` wires, which copies them:
`frobenius.Diagram.spiders(1, 2, typ)`. -/
def copy (n : ℕ) : Diagram S n (n + n) :=
  (spider 1 2 n).cast (Nat.one_mul n) (Nat.two_mul n)

/-- The spider with no leg in and one out on one wire, a line of identity
out of nothing. -/
def start : Diagram S 0 1 :=
  (spider 0 1 1).cast (Nat.zero_mul 1) (Nat.one_mul 1)

/-- The spider with two legs in and none out on `n` wires, the cup. -/
def cup (n : ℕ) : Diagram S (n + n) 0 :=
  (spider 2 0 n).cast (Nat.two_mul n) (Nat.zero_mul n)

/-- The spider with no leg in and two out on `n` wires, the cap. -/
def cap (n : ℕ) : Diagram S 0 (n + n) :=
  (spider 0 2 n).cast (Nat.zero_mul n) (Nat.two_mul n)

@[simp] theorem append_addNat {α : Sort*} {n : ℕ} (u v : Fin n → α) (i : Fin n) :
    Fin.append u v (i.addNat n) = v i := by
  simpa using Fin.append_right u v i

@[simp] theorem castAdd_one {n : ℕ} (i : Fin n) : Fin.castAdd 1 i = i.castSucc := rfl

@[simp] theorem natAdd_zero_eq_last (m : ℕ) : Fin.natAdd m (0 : Fin 1) = Fin.last m := rfl

theorem modNat_one {n : ℕ} (p : Fin (1 * n)) :
    Fin.modNat p = Fin.cast (Nat.one_mul n) p := by
  ext; simp [Nat.mod_eq_of_lt (by simpa using p.isLt)]

@[simp] theorem modNat_two_castAdd {n : ℕ} (i : Fin n) :
    Fin.modNat (Fin.cast (Nat.two_mul n).symm (Fin.castAdd n i)) = i := by
  ext; simp [Nat.mod_eq_of_lt i.isLt]

@[simp] theorem modNat_two_addNat {n : ℕ} (i : Fin n) :
    Fin.modNat (Fin.cast (Nat.two_mul n).symm (i.addNat n)) = i := by
  ext; simp [Nat.mod_eq_of_lt i.isLt]

/-- There is no wire in `0 * n`. -/
def elim_zero_mul {n : ℕ} {α : Sort*} (q : Fin (0 * n)) : α :=
  (Nat.not_lt_zero q.val (by simpa using q.isLt)).elim

/-- The two halves of a tuple of `2 * n`, read as `n + n`. -/
theorem forall_two_mul {n : ℕ} {P : Fin (2 * n) → Prop} :
    (∀ q, P q) ↔ ∀ k : Fin (n + n), P (Fin.cast (Nat.two_mul n).symm k) :=
  ⟨fun h k => h _, fun h q => by simpa using h (Fin.cast (Nat.two_mul n) q)⟩

@[simp] theorem sem_discard (n : ℕ) (x y) : sem M (discard n : Diagram S _ _) x y := by
  simp only [discard, sem_cast, sem_spider]
  exact ⟨x, fun p => by simp [modNat_one], fun q => elim_zero_mul q⟩

theorem sem_copy (n : ℕ) (x : Fin n → X) (y) :
    sem M (copy n : Diagram S _ _) x y ↔ y = Fin.append x x := by
  simp only [copy, sem_cast, sem_spider, Function.comp_apply, forall_two_mul,
    Fin.cast_cast, Fin.cast_eq_self]
  constructor
  · rintro ⟨z, hx, hy⟩
    have hz : z = x := funext fun i => by
      simpa [modNat_one] using (hx (Fin.cast (Nat.one_mul n).symm i)).symm
    subst hz
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa using hy (Fin.castAdd n i)
    · simpa using hy (Fin.natAdd n i)
  · rintro rfl
    refine ⟨x, fun p => by simp [modNat_one], fun k => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp

@[simp] theorem sem_start (x : Fin 0 → X) (y : Fin 1 → X) :
    sem M (start : Diagram S _ _) x y := by
  simp only [start, sem_cast, sem_spider]
  exact ⟨y, fun p => elim_zero_mul p, fun q => by simp [modNat_one]⟩

theorem sem_cup (n : ℕ) (x : Fin (n + n) → X) (y) :
    sem M (cup n : Diagram S _ _) x y ↔ x ∘ Fin.castAdd n = x ∘ Fin.natAdd n := by
  simp only [cup, sem_cast, sem_spider, Function.comp_apply, forall_two_mul,
    Fin.cast_cast, Fin.cast_eq_self]
  constructor
  · rintro ⟨z, hx, -⟩
    funext i
    have h₁ := hx (Fin.castAdd n i)
    have h₂ := hx (Fin.natAdd n i)
    simp only [modNat_two_castAdd, Fin.natAdd_eq_addNat, modNat_two_addNat] at h₁ h₂
    simp [h₁, h₂]
  · intro h
    refine ⟨x ∘ Fin.castAdd n, fun k => ?_, fun q => elim_zero_mul q⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp
    · simpa using (congrFun h i).symm

theorem sem_cap (n : ℕ) (x : Fin 0 → X) (y : Fin (n + n) → X) :
    sem M (cap n : Diagram S _ _) x y ↔ y ∘ Fin.castAdd n = y ∘ Fin.natAdd n := by
  simp only [cap, sem_cast, sem_spider, Function.comp_apply, forall_two_mul,
    Fin.cast_cast, Fin.cast_eq_self]
  constructor
  · rintro ⟨z, -, hy⟩
    funext i
    have h₁ := hy (Fin.castAdd n i)
    have h₂ := hy (Fin.natAdd n i)
    simp only [modNat_two_castAdd, Fin.natAdd_eq_addNat, modNat_two_addNat] at h₁ h₂
    simp [h₁, h₂]
  · intro h
    refine ⟨y ∘ Fin.castAdd n, fun p => elim_zero_mul p, fun k => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp
    · simpa using (congrFun h i).symm

/-- The wire `i` of `n`, every other one discarded. -/
def proj : {n : ℕ} → Fin n → Diagram S n 1
  | n + 1, i =>
      if h : i = Fin.last n then tensor (discard n) (id 1)
      else tensor (proj (i.castPred h)) (discard 1)

@[simp] theorem sem_proj {n : ℕ} (i : Fin n) (x : Fin n → X) (y : Fin 1 → X) :
    sem M (proj i : Diagram S _ _) x y ↔ y 0 = x i := by
  induction n generalizing y with
  | zero => exact i.elim0
  | succ n ih =>
    unfold proj
    split_ifs with h
    · subst h
      simp only [sem_tensor, sem_discard, sem_id, true_and]
      constructor
      · intro hy; simpa using congrFun hy 0
      · intro hy; funext j; rw [Fin.fin_one_eq_zero j]; simpa using hy
    · simp only [sem_tensor, sem_discard, and_true]
      rw [ih]
      simp

/-- The wires `f 0, …, f (m - 1)` of `n`, each copied as many times as it is
named and discarded if it is not: `beta.Formula.wiring`, built here one
output at a time. -/
def select {n : ℕ} : {m : ℕ} → (Fin m → Fin n) → Diagram S n m
  | 0, _ => discard n
  | _ + 1, f => comp (copy n) (tensor (select (f ∘ Fin.castSucc)) (proj (f (Fin.last _))))

@[simp] theorem sem_select {n m : ℕ} (f : Fin m → Fin n) (x : Fin n → X) (y : Fin m → X) :
    sem M (select f : Diagram S _ _) x y ↔ y = x ∘ f := by
  induction m with
  | zero => simp only [select, sem_discard, true_iff]; funext i; exact i.elim0
  | succ m ih =>
    simp only [select, sem_comp, sem_copy, sem_tensor, ih, sem_proj, exists_eq_left,
      Function.comp_def, Fin.append_left, Fin.append_right]
    constructor
    · rintro ⟨h₁, h₂⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h₂
      · simpa using congrFun h₁ j
    · rintro rfl
      exact ⟨rfl, by simp⟩

end Diagram

end DisCoLean.Peirce.Beta
