import DisCoLean.Graphical.Compact.Trace
import DisCoLean.Graphical.Compact.Diagram

/-!
# Bending the wires of a compact closed category

In a compact closed category, the wires of an object `X` that go backwards can be
bent to the other side: `Turns p q` says that `p : X ⊗ N ⟶ P` and `q : P ⟶ X ⊗ N`
identify `X` with `P` tensored with the dual of `N`, without naming that dual. A
morphism `f : X ⟶ Y` bends to `bend f`, from the wires that go in to those that go
out, and `bend_injective` recovers it.

The main result is `bend_eval`: bending the morphism that a term names gives the
morphism that its translation names. Each step is an equation between terms with a
box for each morphism, proved by computing diagrams, up to replacing a trace, a swap
or a snake by an identity.
-/

namespace DisCoLean.Graphical.Compact

open CategoryTheory MonoidalCategory

universe u v u' v'

local infixr:80 " ⬝ " => Graphical.Term.comp
local infixr:81 " ⊠ " => Graphical.Term.tensor

/-! ### On terms -/

section OnTerms

  open Graphical.Term

  variable {S : Graphical.Signature.{u, v}} {X N P Y M Q X' N' P' I : Graphical.Obj S.Ob}

  /-- Bend a term: `q` for its input and `p` for its output. -/
  def bendTerm (q : Graphical.Term S P (.tensor X N)) (p : Graphical.Term S (.tensor Y M) Q)
      (f : Graphical.Term S X Y) : Graphical.Term S (.tensor P M) (.tensor Q N) :=
    q ⊠ .id M ⬝ swapLast X N M ⬝ (f ⊠ .id M ⬝ p) ⊠ .id N

  /-- Turn the wires of a tensor. -/
  def turnTensorTerm (p : Graphical.Term S (.tensor X N) P) (p' : Graphical.Term S (.tensor X' N') P') :
      Graphical.Term S (.tensor (.tensor X X') (.tensor N N')) (.tensor P P') :=
    swapMiddle X X' N N' ⬝ p ⊠ p'

  /-- Turn the wires of a tensor back. -/
  def turnTensorInvTerm (q : Graphical.Term S P (.tensor X N))
      (q' : Graphical.Term S P' (.tensor X' N')) :
      Graphical.Term S (.tensor P P') (.tensor (.tensor X X') (.tensor N N')) :=
    q ⊠ q' ⬝ swapMiddle X N X' N'

  /-- Turn the wires of a dual `X'` of `X`, given its counit. -/
  def turnDualTerm (c : Graphical.Term S (.tensor X X') .unit) (q : Graphical.Term S P (.tensor X N)) :
      Graphical.Term S (.tensor X' P) N :=
    .id X' ⊠ q ⬝ .assocInv X' X N ⬝ (.braid X' X ⬝ c) ⊠ .id N ⬝ .leftUnitor N

  /-- Turn the wires of a dual `X'` of `X` back, given its unit. -/
  def turnDualInvTerm (e : Graphical.Term S .unit (.tensor X' X))
      (p : Graphical.Term S (.tensor X N) P) : Graphical.Term S N (.tensor X' P) :=
    .leftUnitorInv N ⬝ e ⊠ .id N ⬝ .assoc X' X N ⬝ .id X' ⊠ p

  /-- The wire of `X` that turns twice. -/
  def snakeTerm (e : Graphical.Term S .unit (.tensor X' X)) (c : Graphical.Term S (.tensor X X') .unit) :
      Graphical.Term S X X :=
    .rightUnitorInv X ⬝ .id X ⊠ e ⬝ .assocInv X X' X ⬝ c ⊠ .id X ⬝ .leftUnitor X

  /-- The wire of the dual that turns twice, with `r` on the way. -/
  def snakeDualTerm (e : Graphical.Term S .unit (.tensor X' X))
      (c : Graphical.Term S (.tensor X X') .unit) (r : Graphical.Term S X X) : Graphical.Term S X' X' :=
    .leftUnitorInv X' ⬝ e ⊠ .id X' ⬝ .assoc X' X X' ⬝ .id X' ⊠ (r ⊠ .id X' ⬝ c) ⬝ .rightUnitor X'

  /-- Turn the wires of `X` and back, with `r` on the way. -/
  def crossTerm (p : Graphical.Term S (.tensor X N) P) (q : Graphical.Term S P (.tensor X N))
      (r : Graphical.Term S X X) : Graphical.Term S (.tensor P N) (.tensor P N) :=
    (q ⬝ r ⊠ .id N) ⊠ .id N ⬝ swapLast X N N ⬝ p ⊠ .id N

end OnTerms

/-- The signature with the listed boxes. -/
abbrev listed (l : List (Graphical.Obj ℕ × Graphical.Obj ℕ)) : Graphical.Signature.{0, 0} :=
  ⟨ℕ, Fin l.length, fun b => (l.get b).1, fun b => (l.get b).2⟩

/-! ### In a category -/

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
  {X N P Y M Q Z L R X' N' P' Y' M' Q' : D}

/-- The swap of the last two of three objects. -/
def swapLast (X Y Z : D) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Z) ⊗ Y :=
  (α_ X Y Z).hom ≫ (𝟙 X ⊗ₘ (β_ Y Z).hom) ≫ (α_ X Z Y).inv

/-- The swap of the middle two of four objects. -/
def swapMiddle (W X Y Z : D) : (W ⊗ X) ⊗ (Y ⊗ Z) ⟶ (W ⊗ Y) ⊗ (X ⊗ Z) :=
  (α_ (W ⊗ X) Y Z).inv ≫ (swapLast W X Y ⊗ₘ 𝟙 Z) ≫ (α_ (W ⊗ Y) X Z).hom

/-- Bend a morphism: `q` for its input and `p` for its output. -/
def bend (q : P ⟶ X ⊗ N) (p : Y ⊗ M ⟶ Q) (f : X ⟶ Y) : P ⊗ M ⟶ Q ⊗ N :=
  (q ⊗ₘ 𝟙 M) ≫ swapLast X N M ≫ (((f ⊗ₘ 𝟙 M) ≫ p) ⊗ₘ 𝟙 N)

/-- Turn the wires of a tensor. -/
def turnTensor (p : X ⊗ N ⟶ P) (p' : X' ⊗ N' ⟶ P') : (X ⊗ X') ⊗ (N ⊗ N') ⟶ P ⊗ P' :=
  swapMiddle X X' N N' ≫ (p ⊗ₘ p')

/-- Turn the wires of a tensor back. -/
def turnTensorInv (q : P ⟶ X ⊗ N) (q' : P' ⟶ X' ⊗ N') : P ⊗ P' ⟶ (X ⊗ X') ⊗ (N ⊗ N') :=
  (q ⊗ₘ q') ≫ swapMiddle X N X' N'

/-- Turn the wires of a dual `X'` of `X`, given its counit. -/
def turnDual (c : X ⊗ X' ⟶ 𝟙_ D) (q : P ⟶ X ⊗ N) : X' ⊗ P ⟶ N :=
  (𝟙 X' ⊗ₘ q) ≫ (α_ X' X N).inv ≫ (((β_ X' X).hom ≫ c) ⊗ₘ 𝟙 N) ≫ (λ_ N).hom

/-- Turn the wires of a dual `X'` of `X` back, given its unit. -/
def turnDualInv (e : 𝟙_ D ⟶ X' ⊗ X) (p : X ⊗ N ⟶ P) : N ⟶ X' ⊗ P :=
  (λ_ N).inv ≫ (e ⊗ₘ 𝟙 N) ≫ (α_ X' X N).hom ≫ (𝟙 X' ⊗ₘ p)

/-- The wire of `X` that turns twice. -/
def snake (e : 𝟙_ D ⟶ X' ⊗ X) (c : X ⊗ X' ⟶ 𝟙_ D) : X ⟶ X :=
  (ρ_ X).inv ≫ (𝟙 X ⊗ₘ e) ≫ (α_ X X' X).inv ≫ (c ⊗ₘ 𝟙 X) ≫ (λ_ X).hom

/-- The wire of the dual that turns twice, with `r` on the way. -/
def snakeDual (e : 𝟙_ D ⟶ X' ⊗ X) (c : X ⊗ X' ⟶ 𝟙_ D) (r : X ⟶ X) : X' ⟶ X' :=
  (λ_ X').inv ≫ (e ⊗ₘ 𝟙 X') ≫ (α_ X' X X').hom ≫ (𝟙 X' ⊗ₘ ((r ⊗ₘ 𝟙 X') ≫ c)) ≫ (ρ_ X').hom

/-- Turn the wires of `X` and back, with `r` on the way. -/
def cross (p : X ⊗ N ⟶ P) (q : P ⟶ X ⊗ N) (r : X ⟶ X) : P ⊗ N ⟶ P ⊗ N :=
  ((q ≫ (r ⊗ₘ 𝟙 N)) ⊗ₘ 𝟙 N) ≫ swapLast X N N ≫ (p ⊗ₘ 𝟙 N)

variable [Traced D]

/-- An equation between terms with the listed boxes, by computing diagrams. -/
theorem eval_eq (l : List (Graphical.Obj ℕ × Graphical.Obj ℕ)) (F : ℕ → D)
    (G : ∀ b : Fin l.length, (l.get b).1.eval F ⟶ (l.get b).2.eval F) {X Y : Graphical.Obj ℕ}
    (t s : Graphical.Term (listed l) X Y)
    (h : Graphical.Term.check (S := listed l) Fin.val t s = true) :
    Graphical.Term.eval (S := listed l) F G t = Graphical.Term.eval (S := listed l) F G s :=
  eval_eq_of_check (S := listed l) Fin.val_injective F G t s h

/-- `X` is `P` tensored with the dual of `N`: turning its wires and back is the identity,
on either side. -/
structure Turns (p : X ⊗ N ⟶ P) (q : P ⟶ X ⊗ N) : Prop where
  trace : Traced.trace N (p ≫ q) = 𝟙 X
  cross : cross p q (𝟙 X) = 𝟙 (P ⊗ N)

/-- The object variables of the equations. -/
abbrev v (i : ℕ) : Graphical.Obj ℕ := .of i

/-- The object variables, given one by one. -/
def ob (l : List D) (i : ℕ) : D := l.getD i (𝟙_ D)

/-- **A morphism is recovered from its bending.** -/
theorem bend_injective {p : X ⊗ N ⟶ P} {q : P ⟶ X ⊗ N} {p' : Y ⊗ M ⟶ Q} {q' : Q ⟶ Y ⊗ M}
    (h : Turns p q) (h' : Turns p' q') {f g : X ⟶ Y} (e : bend q p' f = bend q p' g) : f = g := by
  have key : ∀ f : X ⟶ Y, Traced.trace N (Traced.trace M ((p ⊗ₘ 𝟙 M) ≫ bend q p' f ≫ (q' ⊗ₘ 𝟙 N) ≫
      swapLast Y M N)) = f := by
    intro f
    let l := [((v 0).tensor (v 1), v 2), (v 2, (v 0).tensor (v 1)), ((v 3).tensor (v 4), v 5),
      (v 5, (v 3).tensor (v 4)), (v 0, v 3)]
    let b (i : Fin 5) := Graphical.Term.box (S := listed l) i
    let I := Graphical.Term.id (S := listed l)
    have := eval_eq l (ob [X, N, P, Y, M, Q]) (fun | 0 => p | 1 => q | 2 => p' | 3 => q' | 4 => f)
      (.trace (v 1) (.trace (v 4) (b 0 ⊠ I (v 4) ⬝ bendTerm (b 1) (b 2) (b 4) ⬝ b 3 ⊠ I (v 1) ⬝
        Graphical.Term.swapLast (S := listed l) (v 3) (v 4) (v 1))))
      (.trace (v 1) (b 0 ⬝ b 1) ⬝ b 4 ⬝ .trace (v 4) (b 2 ⬝ b 3)) (by decide +kernel)
    refine this.trans ?_
    change Traced.trace N (p ≫ q) ≫ f ≫ Traced.trace M (p' ≫ q') = f
    rw [h.trace, h'.trace, Category.id_comp, Category.comp_id]
  rw [← key f, e, key g]

/-! ### The operations -/

/-- The composition of two-way morphisms. -/
def join (f : P ⊗ M ⟶ Q ⊗ N) (g : Q ⊗ L ⟶ R ⊗ M) : P ⊗ L ⟶ R ⊗ N :=
  Traced.trace M (swapLast P L M ≫ (f ⊗ₘ 𝟙 L) ≫ swapLast Q N L ≫ (g ⊗ₘ 𝟙 N) ≫ swapLast R M N)

theorem bend_comp {q : P ⟶ X ⊗ N} {p' : Y ⊗ M ⟶ Q} {q' : Q ⟶ Y ⊗ M} {p'' : Z ⊗ L ⟶ R}
    (h : Turns p' q') (f : X ⟶ Y) (g : Y ⟶ Z) :
    bend q p'' (f ≫ g) = join (bend q p' f) (bend q' p'' g) := by
  let l := [(v 2, (v 0).tensor (v 1)), ((v 3).tensor (v 4), v 5), (v 5, (v 3).tensor (v 4)),
    ((v 6).tensor (v 7), v 8), (v 0, v 3), (v 3, v 6)]
  let b (i : Fin 6) := Graphical.Term.box (S := listed l) i
  let x (i : ℕ) : TwoWay ℕ := (v (3 * i + 2), v (3 * i + 1))
  have := eval_eq l (ob [X, N, P, Y, M, Q, Z, L, R])
    (fun | 0 => q | 1 => p' | 2 => q' | 3 => p'' | 4 => f | 5 => g)
    (TwoWay.Hom.comp (S := listed l) (X := x 0) (Y := x 1) (Z := x 2)
      (bendTerm (b 0) (b 1) (b 4)) (bendTerm (b 2) (b 3) (b 5)))
    (bendTerm (b 0) (b 3) (b 4 ⬝ .trace (v 4) (b 1 ⬝ b 2) ⬝ b 5)) (by decide +kernel)
  refine Eq.trans ?_ this.symm
  change _ = bend q p'' (f ≫ Traced.trace M (p' ≫ q') ≫ g)
  rw [h.trace, Category.id_comp]

/-- The tensor of two-way morphisms. -/
def beside (f : P ⊗ M ⟶ Q ⊗ N) (g : P' ⊗ M' ⟶ Q' ⊗ N') :
    (P ⊗ P') ⊗ (M ⊗ M') ⟶ (Q ⊗ Q') ⊗ (N ⊗ N') :=
  swapMiddle P P' M M' ≫ (f ⊗ₘ g) ≫ swapMiddle Q N Q' N'

theorem bend_tensor (q : P ⟶ X ⊗ N) (p : Y ⊗ M ⟶ Q) (q' : P' ⟶ X' ⊗ N') (p' : Y' ⊗ M' ⟶ Q')
    (f : X ⟶ Y) (g : X' ⟶ Y') : bend (turnTensorInv q q') (turnTensor p p') (f ⊗ₘ g) =
      beside (bend q p f) (bend q' p' g) := by
  let l := [(v 2, (v 0).tensor (v 1)), ((v 3).tensor (v 4), v 5), (v 8, (v 6).tensor (v 7)),
    ((v 9).tensor (v 10), v 11), (v 0, v 3), (v 6, v 9)]
  let b (i : Fin 6) := Graphical.Term.box (S := listed l) i
  let x (i : ℕ) : TwoWay ℕ := (v (3 * i + 2), v (3 * i + 1))
  exact eval_eq l (ob [X, N, P, Y, M, Q, X', N', P', Y', M', Q'])
    (fun | 0 => q | 1 => p | 2 => q' | 3 => p' | 4 => f | 5 => g)
    (bendTerm (turnTensorInvTerm (b 0) (b 2)) (turnTensorTerm (b 1) (b 3)) (b 4 ⊠ b 5))
    (TwoWay.Hom.tensor (S := listed l) (X := x 0) (Y := x 1) (X' := x 2) (Y' := x 3)
      (bendTerm (b 0) (b 1) (b 4)) (bendTerm (b 2) (b 3) (b 5))) (by decide +kernel)

/-- A morphism `f` that the turned wires see as `g` forwards and `h` backwards. -/
theorem bend_pair {p : X ⊗ N ⟶ P} {q : P ⟶ X ⊗ N} {p' : Y ⊗ M ⟶ Q} (hp : Turns p q)
    (f : X ⟶ Y) (g : P ⟶ Q) (h : M ⟶ N)
    (e : (f ⊗ₘ 𝟙 M) ≫ p' = (𝟙 X ⊗ₘ h) ≫ p ≫ g) : bend q p' f = g ⊗ₘ h := by
  let l := [((v 0).tensor (v 1), v 2), (v 2, (v 0).tensor (v 1)), (v 2, v 5), (v 4, v 1)]
  let b (i : Fin 4) := Graphical.Term.box (S := listed l) i
  let I := Graphical.Term.id (S := listed l)
  have := eval_eq l (ob [X, N, P, Y, M, Q]) (fun | 0 => p | 1 => q | 2 => g | 3 => h)
    (b 1 ⊠ I (v 4) ⬝ Graphical.Term.swapLast (S := listed l) (v 0) (v 1) (v 4) ⬝
      (I (v 0) ⊠ b 3 ⬝ b 0 ⬝ b 2) ⊠ I (v 1))
    (I (v 2) ⊠ b 3 ⬝ crossTerm (b 0) (b 1) (I (v 0)) ⬝ b 2 ⊠ I (v 1)) (by decide +kernel)
  unfold bend
  rw [e]
  refine this.trans ?_
  change (𝟙 P ⊗ₘ h) ≫ Compact.cross p q (𝟙 X) ≫ (g ⊗ₘ 𝟙 N) = g ⊗ₘ h
  rw [hp.cross, Category.id_comp, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-! ### The unit and the counit -/

theorem bend_unit {e : 𝟙_ D ⟶ X' ⊗ X} {c : X ⊗ X' ⟶ 𝟙_ D} {p : X ⊗ N ⟶ P} {q : P ⟶ X ⊗ N}
    (hs : snake e c = 𝟙 X) (hp : Turns p q) :
    bend (ρ_ (𝟙_ D)).inv (turnTensor (turnDual c q) p) e =
      (λ_ (P ⊗ N)).hom ≫ (β_ P N).hom ≫ (ρ_ (N ⊗ P)).inv := by
  let l : List (Graphical.Obj ℕ × Graphical.Obj ℕ) := [(.unit, (v 3).tensor (v 0)),
    ((v 0).tensor (v 3), .unit), ((v 0).tensor (v 1), v 2), (v 2, (v 0).tensor (v 1))]
  let b (i : Fin 4) := Graphical.Term.box (S := listed l) i
  have := eval_eq l (ob [X, N, P, X']) (fun | 0 => e | 1 => c | 2 => p | 3 => q)
    (bendTerm (Graphical.Term.rightUnitorInv (S := listed l) .unit)
      (turnTensorTerm (turnDualTerm (b 1) (b 3)) (b 2)) (b 0))
    (Graphical.Term.leftUnitor (S := listed l) ((v 2).tensor (v 1)) ⬝
      crossTerm (b 2) (b 3) (snakeTerm (b 0) (b 1)) ⬝ Graphical.Term.braid (S := listed l) (v 2) (v 1) ⬝
      Graphical.Term.rightUnitorInv (S := listed l) ((v 1).tensor (v 2))) (by decide +kernel)
  refine this.trans ?_
  change (λ_ (P ⊗ N)).hom ≫ Compact.cross p q (snake e c) ≫ (β_ P N).hom ≫ (ρ_ (N ⊗ P)).inv = _
  rw [hs, hp.cross, Category.id_comp]

theorem bend_counit {e : 𝟙_ D ⟶ X' ⊗ X} {c : X ⊗ X' ⟶ 𝟙_ D} {p : X ⊗ N ⟶ P} {q : P ⟶ X ⊗ N}
    (hs : snake e c = 𝟙 X) (hp : Turns p q) :
    bend (turnTensorInv q (turnDualInv e p)) (ρ_ (𝟙_ D)).hom c =
      (ρ_ (P ⊗ N)).hom ≫ (β_ P N).hom ≫ (λ_ (N ⊗ P)).inv := by
  let l : List (Graphical.Obj ℕ × Graphical.Obj ℕ) := [(.unit, (v 3).tensor (v 0)),
    ((v 0).tensor (v 3), .unit), ((v 0).tensor (v 1), v 2), (v 2, (v 0).tensor (v 1))]
  let b (i : Fin 4) := Graphical.Term.box (S := listed l) i
  have := eval_eq l (ob [X, N, P, X']) (fun | 0 => e | 1 => c | 2 => p | 3 => q)
    (bendTerm (turnTensorInvTerm (b 3) (turnDualInvTerm (b 0) (b 2)))
      (Graphical.Term.rightUnitor (S := listed l) .unit) (b 1))
    (Graphical.Term.rightUnitor (S := listed l) ((v 2).tensor (v 1)) ⬝
      crossTerm (b 2) (b 3) (snakeTerm (b 0) (b 1)) ⬝ Graphical.Term.braid (S := listed l) (v 2) (v 1) ⬝
      Graphical.Term.leftUnitorInv (S := listed l) ((v 1).tensor (v 2))) (by decide +kernel)
  refine this.trans ?_
  change (ρ_ (P ⊗ N)).hom ≫ Compact.cross p q (snake e c) ≫ (β_ P N).hom ≫ (λ_ (N ⊗ P)).inv = _
  rw [hs, hp.cross, Category.id_comp]

/-! ### Turning the wires of each object term -/

theorem Turns.of (X : D) : Turns (ρ_ X).hom (ρ_ X).inv := by
  let r := Graphical.Term.rightUnitor (S := listed []) (v 0)
  let r' := Graphical.Term.rightUnitorInv (S := listed []) (v 0)
  let I := Graphical.Term.id (S := listed [])
  exact ⟨eval_eq [] (ob [X]) (fun b => b.elim0) (.trace .unit (r ⬝ r')) (I (v 0)) (by decide +kernel),
    eval_eq [] (ob [X]) (fun b => b.elim0) (crossTerm r r' (I (v 0))) (I ((v 0).tensor .unit))
      (by decide +kernel)⟩

theorem Turns.tensor {p : X ⊗ N ⟶ P} {q : P ⟶ X ⊗ N} {p' : X' ⊗ N' ⟶ P'} {q' : P' ⟶ X' ⊗ N'}
    (h : Turns p q) (h' : Turns p' q') : Turns (turnTensor p p') (turnTensorInv q q') := by
  let l := [((v 0).tensor (v 1), v 2), (v 2, (v 0).tensor (v 1)), ((v 3).tensor (v 4), v 5),
    (v 5, (v 3).tensor (v 4))]
  let b (i : Fin 4) := Graphical.Term.box (S := listed l) i
  let I := Graphical.Term.id (S := listed l)
  constructor
  · have := eval_eq l (ob [X, N, P, X', N', P']) (fun | 0 => p | 1 => q | 2 => p' | 3 => q')
      (.trace ((v 1).tensor (v 4)) (turnTensorTerm (b 0) (b 2) ⬝ turnTensorInvTerm (b 1) (b 3)))
      (.trace (v 1) (b 0 ⬝ b 1) ⊠ .trace (v 4) (b 2 ⬝ b 3)) (by decide +kernel)
    refine this.trans ?_
    change Traced.trace N (p ≫ q) ⊗ₘ Traced.trace N' (p' ≫ q') = _
    rw [h.trace, h'.trace, id_tensorHom_id]
  · have := eval_eq l (ob [X, N, P, X', N', P']) (fun | 0 => p | 1 => q | 2 => p' | 3 => q')
      (crossTerm (turnTensorTerm (b 0) (b 2)) (turnTensorInvTerm (b 1) (b 3)) (I ((v 0).tensor (v 3))))
      (Graphical.Term.swapMiddle (S := listed l) (v 2) (v 5) (v 1) (v 4) ⬝
        crossTerm (b 0) (b 1) (I (v 0)) ⊠ crossTerm (b 2) (b 3) (I (v 3)) ⬝
        Graphical.Term.swapMiddle (S := listed l) (v 2) (v 1) (v 5) (v 4)) (by decide +kernel)
    refine this.trans ?_
    change swapMiddle P P' N N' ≫ (Compact.cross p q (𝟙 X) ⊗ₘ Compact.cross p' q' (𝟙 X')) ≫ swapMiddle P N P' N' = _
    rw [h.cross, h'.cross]
    let J := Graphical.Term.id (S := listed [])
    exact eval_eq [] (ob [P, P', N, N']) (fun b => b.elim0)
      (Graphical.Term.swapMiddle (S := listed []) (v 0) (v 1) (v 2) (v 3) ⬝ J _ ⊠ J _ ⬝
        Graphical.Term.swapMiddle (S := listed []) (v 0) (v 2) (v 1) (v 3))
      (J (((v 0).tensor (v 1)).tensor ((v 2).tensor (v 3)))) (by decide +kernel)

theorem Turns.dual {e : 𝟙_ D ⟶ X' ⊗ X} {c : X ⊗ X' ⟶ 𝟙_ D} {p : X ⊗ N ⟶ P} {q : P ⟶ X ⊗ N}
    (hs : snake e c = 𝟙 X) (hs' : snakeDual e c (𝟙 X) = 𝟙 X') (h : Turns p q) :
    Turns (turnDual c q) (turnDualInv e p) := by
  let l : List (Graphical.Obj ℕ × Graphical.Obj ℕ) := [(.unit, (v 3).tensor (v 0)),
    ((v 0).tensor (v 3), .unit), ((v 0).tensor (v 1), v 2), (v 2, (v 0).tensor (v 1))]
  let b (i : Fin 4) := Graphical.Term.box (S := listed l) i
  let I := Graphical.Term.id (S := listed l)
  constructor
  · have := eval_eq l (ob [X, N, P, X']) (fun | 0 => e | 1 => c | 2 => p | 3 => q)
      (.trace (v 2) (turnDualTerm (b 1) (b 3) ⬝ turnDualInvTerm (b 0) (b 2)))
      (snakeDualTerm (b 0) (b 1) (.trace (v 1) (b 2 ⬝ b 3))) (by decide +kernel)
    refine this.trans ?_
    change snakeDual e c (Traced.trace N (p ≫ q)) = _
    rw [h.trace, hs']
  · have := eval_eq l (ob [X, N, P, X']) (fun | 0 => e | 1 => c | 2 => p | 3 => q)
      (crossTerm (turnDualTerm (b 1) (b 3)) (turnDualInvTerm (b 0) (b 2)) (I (v 3)))
      (Graphical.Term.braid (S := listed l) (v 1) (v 2) ⬝ crossTerm (b 2) (b 3) (snakeTerm (b 0) (b 1)) ⬝
        Graphical.Term.braid (S := listed l) (v 2) (v 1)) (by decide +kernel)
    refine this.trans ?_
    change (β_ N P).hom ≫ Compact.cross p q (snake e c) ≫ (β_ P N).hom = _
    rw [hs, h.cross, Category.id_comp, SymmetricCategory.symmetry]

/-! ### The structural terms, seen by the turned wires -/

section Structural

  variable (p : X ⊗ N ⟶ P) (q : Y ⊗ M ⟶ Q) (r : Z ⊗ L ⟶ R)

  theorem turn_assoc : ((α_ X Y Z).hom ⊗ₘ 𝟙 _) ≫ turnTensor p (turnTensor q r) =
      (𝟙 _ ⊗ₘ (α_ N M L).inv) ≫ turnTensor (turnTensor p q) r ≫ (α_ P Q R).hom := by
    let l := [((v 0).tensor (v 1), v 2), ((v 3).tensor (v 4), v 5), ((v 6).tensor (v 7), v 8)]
    let b (i : Fin 3) := Graphical.Term.box (S := listed l) i
    let I := Graphical.Term.id (S := listed l)
    exact eval_eq l (ob [X, N, P, Y, M, Q, Z, L, R]) (fun | 0 => p | 1 => q | 2 => r)
      (Graphical.Term.assoc (S := listed l) (v 0) (v 3) (v 6) ⊠ I _ ⬝
        turnTensorTerm (b 0) (turnTensorTerm (b 1) (b 2)))
      (I _ ⊠ Graphical.Term.assocInv (S := listed l) (v 1) (v 4) (v 7) ⬝
        turnTensorTerm (turnTensorTerm (b 0) (b 1)) (b 2) ⬝
        Graphical.Term.assoc (S := listed l) (v 2) (v 5) (v 8)) (by decide +kernel)

  theorem turn_assocInv : ((α_ X Y Z).inv ⊗ₘ 𝟙 _) ≫ turnTensor (turnTensor p q) r =
      (𝟙 _ ⊗ₘ (α_ N M L).hom) ≫ turnTensor p (turnTensor q r) ≫ (α_ P Q R).inv := by
    let l := [((v 0).tensor (v 1), v 2), ((v 3).tensor (v 4), v 5), ((v 6).tensor (v 7), v 8)]
    let b (i : Fin 3) := Graphical.Term.box (S := listed l) i
    let I := Graphical.Term.id (S := listed l)
    exact eval_eq l (ob [X, N, P, Y, M, Q, Z, L, R]) (fun | 0 => p | 1 => q | 2 => r)
      (Graphical.Term.assocInv (S := listed l) (v 0) (v 3) (v 6) ⊠ I _ ⬝
        turnTensorTerm (turnTensorTerm (b 0) (b 1)) (b 2))
      (I _ ⊠ Graphical.Term.assoc (S := listed l) (v 1) (v 4) (v 7) ⬝
        turnTensorTerm (b 0) (turnTensorTerm (b 1) (b 2)) ⬝
        Graphical.Term.assocInv (S := listed l) (v 2) (v 5) (v 8)) (by decide +kernel)

  theorem turn_braid : ((β_ X Y).hom ⊗ₘ 𝟙 _) ≫ turnTensor q p =
      (𝟙 _ ⊗ₘ (β_ M N).hom) ≫ turnTensor p q ≫ (β_ P Q).hom := by
    let l := [((v 0).tensor (v 1), v 2), ((v 3).tensor (v 4), v 5)]
    let b (i : Fin 2) := Graphical.Term.box (S := listed l) i
    let I := Graphical.Term.id (S := listed l)
    let B := Graphical.Term.braid (S := listed l)
    exact eval_eq l (ob [X, N, P, Y, M, Q]) (fun | 0 => p | 1 => q)
      (B (v 0) (v 3) ⊠ I _ ⬝ turnTensorTerm (b 1) (b 0))
      (I _ ⊠ B (v 4) (v 1) ⬝ turnTensorTerm (b 0) (b 1) ⬝ B (v 2) (v 5)) (by decide +kernel)

  theorem turn_leftUnitor : ((λ_ X).hom ⊗ₘ 𝟙 _) ≫ p =
      (𝟙 _ ⊗ₘ (λ_ N).inv) ≫ turnTensor (ρ_ (𝟙_ D)).hom p ≫ (λ_ P).hom := by
    let l := [((v 0).tensor (v 1), v 2)]
    let b := Graphical.Term.box (S := listed l) (0 : Fin 1)
    let I := Graphical.Term.id (S := listed l)
    exact eval_eq l (ob [X, N, P]) (fun | 0 => p)
      (Graphical.Term.leftUnitor (S := listed l) (v 0) ⊠ I _ ⬝ b)
      (I _ ⊠ Graphical.Term.leftUnitorInv (S := listed l) (v 1) ⬝
        turnTensorTerm (Graphical.Term.rightUnitor (S := listed l) .unit) b ⬝
        Graphical.Term.leftUnitor (S := listed l) (v 2)) (by decide +kernel)

  theorem turn_leftUnitorInv : ((λ_ X).inv ⊗ₘ 𝟙 _) ≫ turnTensor (ρ_ (𝟙_ D)).hom p =
      (𝟙 _ ⊗ₘ (λ_ N).hom) ≫ p ≫ (λ_ P).inv := by
    let l := [((v 0).tensor (v 1), v 2)]
    let b := Graphical.Term.box (S := listed l) (0 : Fin 1)
    let I := Graphical.Term.id (S := listed l)
    exact eval_eq l (ob [X, N, P]) (fun | 0 => p)
      (Graphical.Term.leftUnitorInv (S := listed l) (v 0) ⊠ I _ ⬝
        turnTensorTerm (Graphical.Term.rightUnitor (S := listed l) .unit) b)
      (I _ ⊠ Graphical.Term.leftUnitor (S := listed l) (v 1) ⬝ b ⬝
        Graphical.Term.leftUnitorInv (S := listed l) (v 2)) (by decide +kernel)

  theorem turn_rightUnitor : ((ρ_ X).hom ⊗ₘ 𝟙 _) ≫ p =
      (𝟙 _ ⊗ₘ (ρ_ N).inv) ≫ turnTensor p (ρ_ (𝟙_ D)).hom ≫ (ρ_ P).hom := by
    let l := [((v 0).tensor (v 1), v 2)]
    let b := Graphical.Term.box (S := listed l) (0 : Fin 1)
    let I := Graphical.Term.id (S := listed l)
    exact eval_eq l (ob [X, N, P]) (fun | 0 => p)
      (Graphical.Term.rightUnitor (S := listed l) (v 0) ⊠ I _ ⬝ b)
      (I _ ⊠ Graphical.Term.rightUnitorInv (S := listed l) (v 1) ⬝
        turnTensorTerm b (Graphical.Term.rightUnitor (S := listed l) .unit) ⬝
        Graphical.Term.rightUnitor (S := listed l) (v 2)) (by decide +kernel)

  theorem turn_rightUnitorInv : ((ρ_ X).inv ⊗ₘ 𝟙 _) ≫ turnTensor p (ρ_ (𝟙_ D)).hom =
      (𝟙 _ ⊗ₘ (ρ_ N).hom) ≫ p ≫ (ρ_ P).inv := by
    let l := [((v 0).tensor (v 1), v 2)]
    let b := Graphical.Term.box (S := listed l) (0 : Fin 1)
    let I := Graphical.Term.id (S := listed l)
    exact eval_eq l (ob [X, N, P]) (fun | 0 => p)
      (Graphical.Term.rightUnitorInv (S := listed l) (v 0) ⊠ I _ ⬝
        turnTensorTerm b (Graphical.Term.rightUnitor (S := listed l) .unit))
      (I _ ⊠ Graphical.Term.rightUnitor (S := listed l) (v 1) ⬝ b ⬝
        Graphical.Term.rightUnitorInv (S := listed l) (v 2)) (by decide +kernel)

end Structural

/-! ### Bending a term gives its translation -/

section Eval

  variable [LeftRigidCategory D] {S : Signature.{u, v}} (F : S.Ob → D)

  /-- Turn the wires of an object term that go backwards, and turn them back. -/
  def turns : (X : Obj S.Ob) → (X.eval F ⊗ X.flat.2.eval F ⟶ X.flat.1.eval F) ×
      (X.flat.1.eval F ⟶ X.eval F ⊗ X.flat.2.eval F)
    | .of a => ((ρ_ (F a)).hom, (ρ_ (F a)).inv)
    | .unit => ((ρ_ (𝟙_ D)).hom, (ρ_ (𝟙_ D)).inv)
    | .tensor X Y => (turnTensor (turns X).1 (turns Y).1, turnTensorInv (turns X).2 (turns Y).2)
    | .dual X => (turnDual (ε_ (ᘁ(X.eval F)) (X.eval F)) (turns X).2,
        turnDualInv (η_ (ᘁ(X.eval F)) (X.eval F)) (turns X).1)

  omit [Traced D] [SymmetricCategory D] in
  theorem snake_dual (X : D) : snake (η_ (ᘁX) X) (ε_ (ᘁX) X) = 𝟙 X := by
    have := ExactPairing.coevaluation_evaluation_assoc (ᘁX) X (λ_ X).hom
    simp only [snake, id_tensorHom, tensorHom_id]
    rw [this]; simp

  omit [Traced D] [SymmetricCategory D] in
  theorem snakeDual_dual (X : D) : snakeDual (η_ (ᘁX) X) (ε_ (ᘁX) X) (𝟙 X) = 𝟙 (ᘁX) := by
    have := ExactPairing.evaluation_coevaluation_assoc (ᘁX) X (ρ_ (ᘁX)).hom
    simp only [snakeDual, id_tensorHom, tensorHom_id, id_whiskerRight, Category.id_comp]
    rw [this]; simp

  theorem turns_spec : ∀ X : Obj S.Ob, Turns (turns F X).1 (turns F X).2
    | .of _ => .of _
    | .unit => .of _
    | .tensor X Y => (turns_spec X).tensor (turns_spec Y)
    | .dual X => (turns_spec X).dual (snake_dual _) (snakeDual_dual _)

  /-- Bend a morphism between the objects that two object terms name. -/
  def bendObj {X Y : Obj S.Ob} (f : X.eval F ⟶ Y.eval F) :
      X.flat.1.eval F ⊗ Y.flat.2.eval F ⟶ Y.flat.1.eval F ⊗ X.flat.2.eval F :=
    bend (turns F X).2 (turns F Y).1 f

  variable (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

  /-- The morphism that a two-way term names, its boxes being those of `G`, bent. -/
  def evalFlat {X Y : TwoWay S.Ob} (f : TwoWay.Hom S.flat X Y) :
      X.1.eval F ⊗ Y.2.eval F ⟶ Y.1.eval F ⊗ X.2.eval F :=
    Graphical.Term.eval (S := S.flat) F (fun b => bendObj F (G b)) f

  /-- **Bending the morphism of a term gives the morphism of its translation.** -/
  theorem bend_eval {X Y : Obj S.Ob} (f : Term S X Y) :
      bendObj F (f.eval F G) = evalFlat F G f.flat := by
    induction f with
    | id X =>
      exact bend_pair (turns_spec F X) (𝟙 _) (𝟙 _) (𝟙 _) (by rw [Category.comp_id])
    | comp f g ihf ihg =>
      exact (bend_comp (turns_spec F _) (f.eval F G) (g.eval F G)).trans (congrArg₂ join ihf ihg)
    | tensor f g ihf ihg =>
      exact (bend_tensor _ _ _ _ (f.eval F G) (g.eval F G)).trans (congrArg₂ beside ihf ihg)
    | assoc X Y Z =>
      exact bend_pair (turns_spec F ((X.tensor Y).tensor Z)) _ _ _ (turn_assoc _ _ _)
    | assocInv X Y Z =>
      exact bend_pair (turns_spec F (X.tensor (Y.tensor Z))) _ _ _ (turn_assocInv _ _ _)
    | leftUnitor X => exact bend_pair (turns_spec F (.tensor .unit X)) _ _ _ (turn_leftUnitor _)
    | leftUnitorInv X => exact bend_pair (turns_spec F X) _ _ _ (turn_leftUnitorInv _)
    | rightUnitor X => exact bend_pair (turns_spec F (.tensor X .unit)) _ _ _ (turn_rightUnitor _)
    | rightUnitorInv X => exact bend_pair (turns_spec F X) _ _ _ (turn_rightUnitorInv _)
    | braid X Y => exact bend_pair (turns_spec F (X.tensor Y)) _ _ _ (turn_braid _ _)
    | unit X => exact bend_unit (snake_dual _) (turns_spec F X)
    | counit X => exact bend_counit (snake_dual _) (turns_spec F X)
    | box b => rfl

end Eval

end DisCoLean.Graphical.Compact
