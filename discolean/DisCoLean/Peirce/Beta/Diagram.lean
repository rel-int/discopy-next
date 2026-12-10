import Mathlib.Data.Fin.Tuple.Basic

/-!
# The diagrams of `discopy.peirce.beta`

A beta diagram is a frobenius diagram with a region colour, a term of the
calculus of neo-Peircean relations of Bonchi, Di Giorgio, Haydon and
Sobociński (arXiv:2401.07055). The syntax is the paper's (NPR): every
generator is on one wire and comes in two colours, `Region.white` and
`Region.black`.

- `gen r g` is a `Generator` in a region of colour `r`: a relation symbol
  `box R : n → m`, i.e. `beta.Box`, its converse `cobox R : m → n`, the
  `copy`, `discard`, `merge` and `start` of one wire, the `empty` diagram, a
  `wire` and the `swap` of two wires
- `seq r c d` is the composition of colour `r`: `comp`, i.e. `>>`, in white and
  the relative sum `rs` in black
- `prod r c d` is the tensor of colour `r`: `tensor`, i.e. `@`, in white and
  `par` in black. It carries the equations `N = n + n'` and `M = m + m'` of its
  numbers of wires, so that `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)` have the same type
  with no cast

A cut of `discopy.peirce.beta` is the photographic negative: `cut` swaps the
two colours, `dagger` is the mirror image and `ladj`, the linear adjoint, is
both. The diagrams on `n` wires are derived as in Table 1 of the paper: `id`,
`copy`, `discard`, `merge`, `start`, `cup`, `cap` and `swap`, and so is
`select`, the wiring of a function.

The paper has one box `R◦ : n → m` and its linear adjoint `R• : m → n`, here
`gen .white (.box R)` and `gen .black (.cobox R)`: the other two are the
complement `gen .black (.box R)`, a box inside a cut, and the converse
`gen .white (.cobox R)`, which the paper derives by bending wires.

The model has one sort, as the paper does: every wire is `x`. A `Model`
interprets the wire as a type `X`, possibly empty, and each box as a relation,
as `beta.Model` does with a finite set. A white diagram denotes the relation
that `beta.Model.functor` computes, a black generator its complement, a black
composition `∀ z, c x z ∨ d z y` and a black tensor a disjunction.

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

@[simp] theorem Region.negative_negative (r : Region) : r.negative.negative = r := by
  cases r <;> rfl

/-- A proposition read in a region: its negation in a black one. -/
def Region.read : Region → Prop → Prop
  | .white, p => p
  | .black, p => ¬ p

@[simp] theorem Region.read_white (p : Prop) : Region.white.read p ↔ p := Iff.rfl
@[simp] theorem Region.read_black (p : Prop) : Region.black.read p ↔ ¬ p := Iff.rfl

theorem Region.read_negative (r : Region) (p : Prop) : r.negative.read p ↔ ¬ r.read p := by
  cases r <;> simp [Region.negative]

variable {S : Signature}

/-- The generators of the calculus, each on at most two wires. -/
inductive Generator (S : Signature) : Type
  | box (R : S.Rel)
  | cobox (R : S.Rel)
  | copy
  | discard
  | merge
  | start
  | empty
  | wire
  | swap

namespace Generator

/-- The number of wires into a generator. -/
@[reducible] def dom : Generator S → ℕ
  | box R => S.dom R
  | cobox R => S.cod R
  | copy => 1
  | discard => 1
  | merge => 2
  | start => 0
  | empty => 0
  | wire => 1
  | swap => 2

/-- The number of wires out of a generator. -/
@[reducible] def cod : Generator S → ℕ
  | box R => S.cod R
  | cobox R => S.dom R
  | copy => 2
  | discard => 0
  | merge => 1
  | start => 1
  | empty => 0
  | wire => 1
  | swap => 2

end Generator

/-- The beta diagrams of a signature, typed by their numbers of wires in and
out: the terms of NPR. -/
inductive Diagram (S : Signature) : ℕ → ℕ → Type
  | gen (r : Region) (g : Generator S) : Diagram S g.dom g.cod
  | seq (r : Region) {n k m : ℕ} : Diagram S n k → Diagram S k m → Diagram S n m
  | prod (r : Region) {n m n' m' N M : ℕ} : Diagram S n m → Diagram S n' m' →
      N = n + n' → M = m + m' → Diagram S N M

/-- A model of a signature in a type `X`, its one sort: a relation for each
box, between the values of its wires in and out. -/
structure Model (S : Signature) (X : Type*) where
  rel : (R : S.Rel) → (Fin (S.dom R) → X) → (Fin (S.cod R) → X) → Prop

/-- The relation a white generator denotes in a model. -/
def Generator.sem {X : Type*} (M : Model S X) :
    (g : Generator S) → (Fin g.dom → X) → (Fin g.cod → X) → Prop
  | .box R, x, y => M.rel R x y
  | .cobox R, x, y => M.rel R y x
  | .copy, x, y => y (0 : Fin 2) = x (0 : Fin 1) ∧ y (1 : Fin 2) = x (0 : Fin 1)
  | .discard, _, _ => True
  | .merge, x, y => x (0 : Fin 2) = y (0 : Fin 1) ∧ x (1 : Fin 2) = y (0 : Fin 1)
  | .start, _, _ => True
  | .empty, _, _ => True
  | .wire, x, y => y (0 : Fin 1) = x (0 : Fin 1)
  | .swap, x, y => y (0 : Fin 2) = x (1 : Fin 2) ∧ y (1 : Fin 2) = x (0 : Fin 2)

namespace Diagram

variable {n m k n' m' N M' : ℕ}

/-- A relation symbol `R : n → m` in a white region, i.e. `beta.Box`. -/
abbrev box (R : S.Rel) : Diagram S (S.dom R) (S.cod R) := gen .white (.box R)

/-- The white composition, `>>`. -/
abbrev comp (c : Diagram S n k) (d : Diagram S k m) : Diagram S n m := seq .white c d

/-- The relative sum, the black composition: `alpha.Diagram.relative_sum`. -/
abbrev rs (c : Diagram S n k) (d : Diagram S k m) : Diagram S n m := seq .black c d

/-- The white tensor, `@`. -/
abbrev tensor (c : Diagram S n m) (d : Diagram S n' m') : Diagram S (n + n') (m + m') :=
  prod .white c d rfl rfl

/-- The black tensor: `alpha.Diagram.par`. -/
abbrev par (c : Diagram S n m) (d : Diagram S n' m') : Diagram S (n + n') (m + m') :=
  prod .black c d rfl rfl

variable {X : Type*} (M : Model S X)

/-- The relation a diagram denotes in a model, on a white page. -/
def sem : {n m : ℕ} → Diagram S n m → (Fin n → X) → (Fin m → X) → Prop
  | _, _, gen r g, x, y => r.read (g.sem M x y)
  | _, _, seq .white c d, x, y => ∃ z, sem c x z ∧ sem d z y
  | _, _, seq .black c d, x, y => ∀ z, sem c x z ∨ sem d z y
  | _, _, prod .white c d rfl rfl, x, y =>
      sem c (x ∘ Fin.castAdd _) (y ∘ Fin.castAdd _)
        ∧ sem d (x ∘ Fin.natAdd _) (y ∘ Fin.natAdd _)
  | _, _, prod .black c d rfl rfl, x, y =>
      sem c (x ∘ Fin.castAdd _) (y ∘ Fin.castAdd _)
        ∨ sem d (x ∘ Fin.natAdd _) (y ∘ Fin.natAdd _)

/-- The relation a diagram denotes in a region: the complement of the white
one in the black region, as `alpha.Model.__call__` reads it. -/
def eval : Region → Diagram S n m → (Fin n → X) → (Fin m → X) → Prop
  | .white, c, x, y => sem M c x y
  | .black, c, x, y => ¬ sem M c x y

@[simp] theorem sem_gen (r : Region) (g : Generator S) (x y) :
    sem M (gen r g) x y ↔ r.read (g.sem M x y) := Iff.rfl
@[simp] theorem sem_box (R : S.Rel) (x y) : sem M (box R) x y ↔ M.rel R x y := Iff.rfl
@[simp] theorem sem_comp (c : Diagram S n k) (d : Diagram S k m) (x y) :
    sem M (comp c d) x y ↔ ∃ z, sem M c x z ∧ sem M d z y := Iff.rfl
@[simp] theorem sem_rs (c : Diagram S n k) (d : Diagram S k m) (x y) :
    sem M (rs c d) x y ↔ ∀ z, sem M c x z ∨ sem M d z y := Iff.rfl
@[simp] theorem sem_tensor (c : Diagram S n m) (d : Diagram S n' m') (x y) :
    sem M (tensor c d) x y ↔ sem M c (x ∘ Fin.castAdd _) (y ∘ Fin.castAdd _)
      ∧ sem M d (x ∘ Fin.natAdd _) (y ∘ Fin.natAdd _) := Iff.rfl
@[simp] theorem sem_par (c : Diagram S n m) (d : Diagram S n' m') (x y) :
    sem M (par c d) x y ↔ sem M c (x ∘ Fin.castAdd _) (y ∘ Fin.castAdd _)
      ∨ sem M d (x ∘ Fin.natAdd _) (y ∘ Fin.natAdd _) := Iff.rfl

/-- A tensor along the equations of its numbers of wires. -/
theorem sem_prod_white (c : Diagram S n m) (d : Diagram S n' m') (hn : N = n + n')
    (hm : M' = m + m') (x y) :
    sem M (prod .white c d hn hm) x y
      ↔ sem M c (x ∘ Fin.cast hn.symm ∘ Fin.castAdd _) (y ∘ Fin.cast hm.symm ∘ Fin.castAdd _)
        ∧ sem M d (x ∘ Fin.cast hn.symm ∘ Fin.natAdd _) (y ∘ Fin.cast hm.symm ∘ Fin.natAdd _) := by
  subst hn hm; rfl

theorem sem_prod_black (c : Diagram S n m) (d : Diagram S n' m') (hn : N = n + n')
    (hm : M' = m + m') (x y) :
    sem M (prod .black c d hn hm) x y
      ↔ sem M c (x ∘ Fin.cast hn.symm ∘ Fin.castAdd _) (y ∘ Fin.cast hm.symm ∘ Fin.castAdd _)
        ∨ sem M d (x ∘ Fin.cast hn.symm ∘ Fin.natAdd _) (y ∘ Fin.cast hm.symm ∘ Fin.natAdd _) := by
  subst hn hm; rfl

@[simp] theorem eval_white (c : Diagram S n m) (x y) :
    eval M .white c x y ↔ sem M c x y := Iff.rfl
@[simp] theorem eval_black (c : Diagram S n m) (x y) :
    eval M .black c x y ↔ ¬ sem M c x y := Iff.rfl

/-- A diagram along equal numbers of wires. -/
def cast {n m n' m' : ℕ} (h : n = n') (h' : m = m') (c : Diagram S n m) :
    Diagram S n' m' :=
  h ▸ h' ▸ c

@[simp] theorem sem_cast {n m n' m'} (h : n = n') (h' : m = m') (c : Diagram S n m) (x y) :
    sem M (c.cast h h') x y ↔ sem M c (x ∘ Fin.cast h) (y ∘ Fin.cast h') := by
  subst h h'
  rfl

/-! ## The photographic negative, the mirror image and the linear adjoint -/

/-- The photographic negative of a diagram, every colour swapped: a cut of
`discopy.peirce.beta`, the complement. -/
def cut : {n m : ℕ} → Diagram S n m → Diagram S n m
  | _, _, gen r g => gen r.negative g
  | _, _, seq r c d => seq r.negative (cut c) (cut d)
  | _, _, prod r c d hn hm => prod r.negative (cut c) (cut d) hn hm

/-- The mirror image of a generator. -/
def genDagger (r : Region) : (g : Generator S) → Diagram S g.cod g.dom
  | .box R => gen r (.cobox R)
  | .cobox R => gen r (.box R)
  | .copy => gen r .merge
  | .discard => gen r .start
  | .merge => gen r .copy
  | .start => gen r .discard
  | .empty => gen r .empty
  | .wire => gen r .wire
  | .swap => gen r .swap

/-- The mirror image of a diagram, the converse relation. -/
def dagger : {n m : ℕ} → Diagram S n m → Diagram S m n
  | _, _, gen r g => genDagger r g
  | _, _, seq r c d => seq r (dagger d) (dagger c)
  | _, _, prod r c d hn hm => prod r (dagger c) (dagger d) hm hn

/-- The linear adjoint of a diagram, the mirror image of its photographic
negative: `beta.linear_adjoint`. -/
def ladj (c : Diagram S n m) : Diagram S m n := cut (dagger c)

@[simp] theorem cut_gen (r : Region) (g : Generator S) : cut (gen r g) = gen r.negative g := rfl
@[simp] theorem cut_seq (r : Region) (c : Diagram S n k) (d : Diagram S k m) :
    cut (seq r c d) = seq r.negative (cut c) (cut d) := rfl
@[simp] theorem cut_prod (r : Region) (c : Diagram S n m) (d : Diagram S n' m')
    (hn : N = n + n') (hm : M' = m + m') :
    cut (prod r c d hn hm) = prod r.negative (cut c) (cut d) hn hm := rfl
@[simp] theorem dagger_seq (r : Region) (c : Diagram S n k) (d : Diagram S k m) :
    dagger (seq r c d) = seq r (dagger d) (dagger c) := rfl
@[simp] theorem dagger_prod (r : Region) (c : Diagram S n m) (d : Diagram S n' m')
    (hn : N = n + n') (hm : M' = m + m') :
    dagger (prod r c d hn hm) = prod r (dagger c) (dagger d) hm hn := rfl

/-- A double cut is no cut. -/
@[simp] theorem cut_cut (c : Diagram S n m) : cut (cut c) = c := by
  induction c <;> simp_all

@[simp] theorem dagger_genDagger (r : Region) (g : Generator S) :
    dagger (genDagger r g) = gen r g := by
  cases g <;> rfl

@[simp] theorem dagger_dagger (c : Diagram S n m) : dagger (dagger c) = c := by
  induction c with
  | gen r g => exact dagger_genDagger r g
  | seq r c d ihc ihd => simp [ihc, ihd]
  | prod r c d hn hm ihc ihd => simp [ihc, ihd]

theorem cut_genDagger (r : Region) (g : Generator S) :
    cut (genDagger r g) = genDagger r.negative g := by
  cases g <;> rfl

theorem dagger_cut (c : Diagram S n m) : dagger (cut c) = cut (dagger c) := by
  induction c with
  | gen r g => exact (cut_genDagger r g).symm
  | seq r c d ihc ihd => simp [ihc, ihd]
  | prod r c d hn hm ihc ihd => simp [ihc, ihd]

@[simp] theorem ladj_ladj (c : Diagram S n m) : ladj (ladj c) = c := by
  simp [ladj, dagger_cut]

theorem ladj_seq (r : Region) (c : Diagram S n k) (d : Diagram S k m) :
    ladj (seq r c d) = seq r.negative (ladj d) (ladj c) := rfl

theorem ladj_prod (r : Region) (c : Diagram S n m) (d : Diagram S n' m')
    (hn : N = n + n') (hm : M' = m + m') :
    ladj (prod r c d hn hm) = prod r.negative (ladj c) (ladj d) hm hn := rfl

theorem cut_ladj (c : Diagram S n m) : cut (ladj c) = dagger c := by simp [ladj]

theorem dagger_ladj (c : Diagram S n m) : dagger (ladj c) = cut c := by
  simp [ladj, dagger_cut]

/-- A cut denotes the complement. -/
@[simp] theorem sem_cut (c : Diagram S n m) (x y) : sem M (cut c) x y ↔ ¬ sem M c x y := by
  induction c with
  | gen r g => exact Region.read_negative r _
  | seq r c d ihc ihd =>
    cases r
    · simp only [cut, Region.negative, sem, ihc, ihd, not_exists, not_and_or]
    · simp only [cut, Region.negative, sem, ihc, ihd, not_forall, not_or]
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    cases r
    · simp only [cut, Region.negative, sem, ihc, ihd, not_and_or]
    · simp only [cut, Region.negative, sem, ihc, ihd, not_or]

theorem sem_genDagger (r : Region) (g : Generator S) (x y) :
    sem M (genDagger r g) y x ↔ sem M (gen r g) x y := by
  cases g <;> first
    | exact Iff.rfl
    | (cases r <;> simp [genDagger, Generator.sem, eq_comm, and_comm])

/-- A mirror image denotes the converse. -/
@[simp] theorem sem_dagger (c : Diagram S n m) (x y) : sem M (dagger c) y x ↔ sem M c x y := by
  induction c with
  | gen r g => exact sem_genDagger M r g x y
  | seq r c d ihc ihd =>
    cases r
    · simp only [dagger, sem, ihc, ihd]
      exact ⟨fun ⟨z, h₁, h₂⟩ => ⟨z, h₂, h₁⟩, fun ⟨z, h₁, h₂⟩ => ⟨z, h₂, h₁⟩⟩
    · simp only [dagger, sem, ihc, ihd]
      exact forall_congr' fun z => or_comm
  | prod r c d hn hm ihc ihd =>
    subst hn hm
    cases r <;> simp only [dagger, sem, ihc, ihd]

/-- A linear adjoint denotes the complement of the converse. -/
theorem sem_ladj (c : Diagram S n m) (x y) : sem M (ladj c) y x ↔ ¬ sem M c x y := by
  simp [ladj]

end Diagram

end DisCoLean.Peirce.Beta
