import DisCoLean.Double.Algebra

/-!
# Seven tiles that `>>`, `@` and the pinwheels do not compose

The squares of the free staircase category on a signature of squares have
more composites than `>>` and `@`: `pinwheel` and `pinwheel'` are the two
arrangements of five squares around a centre, which no binary composite
reaches. They are still not enough. `Q` is the signature of the seven
squares of the arrangement

    A B B C
    A D E C
    F F E C
    F F G G

on the points of a five by five grid, and `seven` is its composite, a square
of `F_sig Q`. `not_generated`: `seven` is not built from the seven squares
and identities by `>>`, `@` and the pinwheels.

The proof counts the boxes of each square of `Q` in a cell, `Free.count`,
which interchange does not change. Every square that the operations generate
either holds no box and has an outline of no area, or is one of the seven
squares (`generated_good`). The step is a finite check over the outlines on
the grid (`vstack`, `hstack`, `pin`, `pin'`): no two to five of the seven
tiles fill a rectangle. `seven` holds all seven boxes.
-/

namespace DisCoLean.Double

universe u

namespace Free

open Signature

variable {S : Signature.{u}} (w : ∀ {A B : S.Ob}, S.Box A B → Nat)

/-- The weight of a list of layers: the sum of the weights of its boxes. -/
def weight {A B : S.Ob} (L : List (Layer S A B)) : Nat := (L.map fun l => w l.box).sum

theorem weight_interchanged {A B : S.Ob} {L L' : List (Layer S A B)} (h : Interchanged L L') :
    weight w L = weight w L' := by
  induction h with
  | swap L1 L2 l1 l2 l2' l1' hs =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ := hs
    simp only [weight, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The weight of a cell, which interchange does not change. -/
def count {A B : S.Ob} : (cells S).Cell A B → Nat :=
  Quot.lift (fun d => weight w d.layers) (fun _ _ r => weight_interchanged w r.2)

theorem count_vc {A B : S.Ob} (f g : (cells S).Cell A B) (h : (cells S).tgt f = (cells S).src g) :
    count w ((free S).S.vc f g) = count w f + count w g := by
  rw [Staircase.vc_eq _ f g h]
  show count w ((twoCat S).ofTwo.vcomp f g h) = _
  rw [free_vcomp]
  revert h
  induction f using ind with
  | mk d =>
    induction g using ind with
    | mk d' =>
      intro h
      rw [vcomp_mk]
      simp only [count, mk, Diagram.concat, weight, List.map_append, List.sum_append]

theorem count_W {A B C D : S.Ob} (u : S.Stair A B) (f : (cells S).Cell B C) (v : S.Stair C D) :
    count w ((free S).S.W u f v) = count w f := by
  show count w ((twoCat S).ofTwo.W u f v) = _
  rw [free_W]
  induction f using ind with
  | mk d =>
    rw [wr_mk, wl_mk]
    simp only [count, mk, Diagram.wl, Diagram.wr, weight, List.map_map]
    rfl

theorem count_id {A B : S.Ob} (p : S.Stair A B) : count w ((free S).S.id p) = 0 := rfl

theorem count_gen {A B : S.Ob} (b : S.Box A B) : count w (gen b) = w b := by
  simp [count, gen, mk, genD, weight]

end Free

namespace Staircase

variable {O : Type u} {P : Cat.{u, u} O} {G : Cells.{u, u, u} P} (s : Staircase G)

/-- The vertical composite of a cell and a list of cells. -/
noncomputable def vcs {A B : O} (f : G.Cell A B) : List (G.Cell A B) → G.Cell A B
  | [] => f
  | g :: L => s.vc f (vcs g L)

/-- Each cell of the list starts where the one before it ends. -/
def Composable {A B : O} (f : G.Cell A B) : List (G.Cell A B) → Prop
  | [] => True
  | g :: L => G.tgt f = G.src g ∧ Composable g L

/-- The last cell. -/
def last {A B : O} (f : G.Cell A B) : List (G.Cell A B) → G.Cell A B
  | [] => f
  | g :: L => last g L

theorem src_tgt_vcs {A B : O} (f : G.Cell A B) (L : List (G.Cell A B)) (h : Composable f L) :
    G.src (s.vcs f L) = G.src f ∧ G.tgt (s.vcs f L) = G.tgt (last f L) := by
  induction L generalizing f with
  | nil => exact ⟨rfl, rfl⟩
  | cons g L ih =>
    obtain ⟨h1, h2⟩ := h
    have e := ih g h2
    exact ⟨s.src_vc _ _ (h1.trans e.1.symm), (s.tgt_vc _ _ (h1.trans e.1.symm)).trans e.2⟩

end Staircase

namespace Free

open Signature

variable {S : Signature.{u}} (w : ∀ {A B : S.Ob}, S.Box A B → Nat)

theorem count_vcs {A B : S.Ob} (f : (cells S).Cell A B) (L : List ((cells S).Cell A B))
    (h : Staircase.Composable f L) :
    count w ((free S).S.vcs f L) = count w f + (L.map (count w)).sum := by
  induction L generalizing f with
  | nil => rfl
  | cons g L ih =>
    obtain ⟨h1, h2⟩ := h
    show count w ((free S).S.vc f ((free S).S.vcs g L)) = _
    rw [count_vc w _ _ (h1.trans ((free S).S.src_tgt_vcs g L h2).1.symm), ih g h2]
    simp only [List.map_cons, List.sum_cons]

end Free

namespace StaircaseCat

namespace Square

variable {C : StaircaseCat.{u}}

section pinwheel

variable {P00 P20 P30 P01 P11 P21 P12 P22 P32 P03 P13 P33 : C.Ob}
  (a : C.Square P00 P20 P01 P21) (b : C.Square P20 P30 P22 P32) (c : C.Square P11 P21 P12 P22)
  (d : C.Square P01 P11 P03 P13) (e : C.Square P12 P32 P13 P33)

/-- The first cell of `pinwheel`, `a`, and the four that follow it. -/
noncomputable def pinHead : C.G.Cell P03 P30 := C.S.W (C.iH.map d.L) a.cell (C.iV.map b.X)

noncomputable def pinTail : List (C.G.Cell P03 P30) :=
  [C.S.W (C.P.id _) d.cell (C.iV.map c.X ≫ C.iH.map a.R ≫ C.iV.map b.X),
   C.S.W (C.iV.map d.Y ≫ C.iH.map e.L) c.cell (C.iH.map a.R ≫ C.iV.map b.X),
   C.S.W (C.iV.map d.Y ≫ C.iH.map e.L ≫ C.iV.map c.Y) b.cell (C.P.id _),
   C.S.W (C.iV.map d.Y) e.cell (C.iH.map b.R)]

variable {a b c d e}

theorem pin_ok (h1 : a.Y = d.X ≫ c.X) (h2 : d.R = e.L ≫ c.L) (h3 : b.L = c.R ≫ a.R)
    (h4 : e.X = c.Y ≫ b.Y) : Staircase.Composable (pinHead a b d) (pinTail a b c d e) := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    simp [pinHead, a.tgt_cell, b.src_cell, b.tgt_cell, c.src_cell,
      c.tgt_cell, d.src_cell, d.tgt_cell, e.src_cell, h1, h2, h3, h4,
      C.iV.map_comp, C.iH.map_comp]

/-- The pinwheel

    a a b
    d c b
    d e e

of five squares, whose cells apply in the order `a`, `d`, `c`, `b`, `e`. -/
noncomputable def pinwheel (h1 : a.Y = d.X ≫ c.X) (h2 : d.R = e.L ≫ c.L) (h3 : b.L = c.R ≫ a.R)
    (h4 : e.X = c.Y ≫ b.Y) : C.Square P00 P30 P03 P33 :=
  ⟨a.X ≫ b.X, d.Y ≫ e.Y, d.L ≫ a.L, e.R ≫ b.R, C.S.vcs (pinHead a b d) (pinTail a b c d e),
    by rw [(C.S.src_tgt_vcs _ _ (pin_ok h1 h2 h3 h4)).1]; simp [pinHead, a.src_cell,
      C.iV.map_comp, C.iH.map_comp],
    by rw [(C.S.src_tgt_vcs _ _ (pin_ok h1 h2 h3 h4)).2]; simp [pinTail, Staircase.last,
      e.tgt_cell, C.iV.map_comp, C.iH.map_comp]⟩

end pinwheel

section pinwheel'

variable {P00 P10 P30 P11 P21 P31 P02 P12 P22 P03 P23 P33 : C.Ob}
  (a : C.Square P00 P10 P02 P12) (b : C.Square P10 P30 P11 P31) (c : C.Square P11 P21 P12 P22)
  (d : C.Square P02 P22 P03 P23) (e : C.Square P21 P31 P23 P33)

/-- The first cell of `pinwheel'`, `a`, and the four that follow it. -/
noncomputable def pinHead' : C.G.Cell P03 P30 := C.S.W (C.iH.map d.L) a.cell (C.iV.map b.X)

noncomputable def pinTail' : List (C.G.Cell P03 P30) :=
  [C.S.W (C.iH.map d.L ≫ C.iV.map a.Y ≫ C.iH.map c.L) b.cell (C.P.id _),
   C.S.W (C.iH.map d.L ≫ C.iV.map a.Y) c.cell (C.iV.map e.X ≫ C.iH.map b.R),
   C.S.W (C.P.id _) d.cell (C.iH.map c.R ≫ C.iV.map e.X ≫ C.iH.map b.R),
   C.S.W (C.iV.map d.Y) e.cell (C.iH.map b.R)]

variable {a b c d e}

theorem pin_ok' (h1 : a.R = c.L ≫ b.L) (h2 : b.Y = c.X ≫ e.X) (h3 : d.X = a.Y ≫ c.Y)
    (h4 : e.L = d.R ≫ c.R) : Staircase.Composable (pinHead' a b d) (pinTail' a b c d e) := by
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    simp [pinHead', a.tgt_cell, b.src_cell, b.tgt_cell, c.src_cell,
      c.tgt_cell, d.src_cell, d.tgt_cell, e.src_cell, h1, h2, h3, h4,
      C.iV.map_comp, C.iH.map_comp]

/-- The pinwheel

    a b b
    a c e
    d d e

of five squares, the mirror image of `pinwheel`, whose cells apply in the
order `a`, `b`, `c`, `d`, `e`. -/
noncomputable def pinwheel' (h1 : a.R = c.L ≫ b.L) (h2 : b.Y = c.X ≫ e.X) (h3 : d.X = a.Y ≫ c.Y)
    (h4 : e.L = d.R ≫ c.R) : C.Square P00 P30 P03 P33 :=
  ⟨a.X ≫ b.X, d.Y ≫ e.Y, d.L ≫ a.L, e.R ≫ b.R, C.S.vcs (pinHead' a b d) (pinTail' a b c d e),
    by rw [(C.S.src_tgt_vcs _ _ (pin_ok' h1 h2 h3 h4)).1]; simp [pinHead', a.src_cell,
      C.iV.map_comp, C.iH.map_comp],
    by rw [(C.S.src_tgt_vcs _ _ (pin_ok' h1 h2 h3 h4)).2]; simp [pinTail', Staircase.last,
      e.tgt_cell, C.iV.map_comp, C.iH.map_comp]⟩

end pinwheel'

end Square

end StaircaseCat

namespace Seven

/-- The points of a five by five grid, `(x, y)` with `y` growing down. -/
abbrev Pt := Fin 5 × Fin 5

/-- An arrow is one step to the right. -/
def V (P P' : Pt) : Type := PLift (P'.1.val = P.1.val + 1 ∧ P'.2 = P.2)

/-- A proarrow is one step up. -/
def H (P P' : Pt) : Type := PLift (P'.1 = P.1 ∧ P.2.val = P'.2.val + 1)

/-- `n` steps right from `(x, y)`. -/
def row (y x : Fin 5) : (n : Nat) → (h : x.val + n < 5) → Path V (x, y) (⟨x.val + n, h⟩, y)
  | 0, _ => .nil _
  | n + 1, h => .cons (row y x n (by omega)) ⟨rfl, rfl⟩

/-- `n` steps up to `(x, y)`. -/
def col (x y : Fin 5) : (n : Nat) → (h : y.val + n < 5) → Path H (x, ⟨y.val + n, h⟩) (x, y)
  | 0, _ => .nil _
  | n + 1, h => (Path.single (E := H) ⟨rfl, rfl⟩ :
      Path H (x, ⟨y.val + (n + 1), h⟩) (x, ⟨y.val + n, by omega⟩)) ++ col x y n _

/-- The seven squares, each named by its corners, top left, top right, bottom
left and bottom right. -/
inductive Tile : Pt → Pt → Pt → Pt → Type
  | A : Tile (0, 0) (1, 0) (0, 2) (1, 2)
  | B : Tile (1, 0) (3, 0) (1, 1) (3, 1)
  | C : Tile (3, 0) (4, 0) (3, 3) (4, 3)
  | D : Tile (1, 1) (2, 1) (1, 2) (2, 2)
  | E : Tile (2, 1) (3, 1) (2, 3) (3, 3)
  | F : Tile (0, 2) (2, 2) (0, 4) (2, 4)
  | G : Tile (2, 3) (4, 3) (2, 4) (4, 4)

namespace Tile

def idx {P1 P2 P3 P4 : Pt} : Tile P1 P2 P3 P4 → Fin 7
  | A => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5 | G => 6

def dom {P1 P2 P3 P4 : Pt} : Tile P1 P2 P3 P4 → Path V P1 P2
  | A => row 0 0 1 (by decide) | B => row 0 1 2 (by decide) | C => row 0 3 1 (by decide)
  | D => row 1 1 1 (by decide) | E => row 1 2 1 (by decide) | F => row 2 0 2 (by decide)
  | G => row 3 2 2 (by decide)

def cod {P1 P2 P3 P4 : Pt} : Tile P1 P2 P3 P4 → Path V P3 P4
  | A => row 2 0 1 (by decide) | B => row 1 1 2 (by decide) | C => row 3 3 1 (by decide)
  | D => row 2 1 1 (by decide) | E => row 3 2 1 (by decide) | F => row 4 0 2 (by decide)
  | G => row 4 2 2 (by decide)

def left {P1 P2 P3 P4 : Pt} : Tile P1 P2 P3 P4 → Path H P3 P1
  | A => col 0 0 2 (by decide) | B => col 1 0 1 (by decide) | C => col 3 0 3 (by decide)
  | D => col 1 1 1 (by decide) | E => col 2 1 2 (by decide) | F => col 0 2 2 (by decide)
  | G => col 2 3 1 (by decide)

def right {P1 P2 P3 P4 : Pt} : Tile P1 P2 P3 P4 → Path H P4 P2
  | A => col 1 0 2 (by decide) | B => col 3 0 1 (by decide) | C => col 4 0 3 (by decide)
  | D => col 2 1 1 (by decide) | E => col 3 1 2 (by decide) | F => col 2 2 2 (by decide)
  | G => col 4 3 1 (by decide)

end Tile

/-- The signature of the seven squares. -/
abbrev Q : SqSig.{0} := ⟨Pt, V, H, Tile, Tile.dom, Tile.cod, Tile.left, Tile.right⟩

theorem V_path {P P' : Pt} (p : Path V P P') : P.2 = P'.2 ∧ P.1.val ≤ P'.1.val := by
  induction p with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons _ e ih => exact ⟨ih.1.trans e.down.2.symm, by have := e.down.1; omega⟩

theorem H_path {P P' : Pt} (p : Path H P P') : P.1 = P'.1 ∧ P'.2.val ≤ P.2.val := by
  induction p with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons _ e ih => exact ⟨ih.1.trans e.down.1.symm, by have := e.down.2; omega⟩

open StaircaseCat

/-- `F_sig Q`. -/
noncomputable abbrev FS := FreeIso.FS Q

/-- The outline of a square of `F_sig Q` is a rectangle. -/
theorem corners {P1 P2 P3 P4 : Pt} (s : FS.Square P1 P2 P3 P4) :
    P1.2 = P2.2 ∧ P3.2 = P4.2 ∧ P3.1 = P1.1 ∧ P4.1 = P2.1 ∧ P1.1.val ≤ P2.1.val
      ∧ P1.2.val ≤ P3.2.val :=
  ⟨(V_path s.X).1, (V_path s.Y).1, (H_path s.L).1, (H_path s.R).1, (V_path s.X).2,
    (H_path s.L).2⟩

/-- The tiles as rectangles `(x1, y1, x2, y2)`. -/
def rect : Fin 7 → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 1, 2) | 1 => (1, 0, 3, 1) | 2 => (3, 0, 4, 3) | 3 => (1, 1, 2, 2)
  | 4 => (2, 1, 3, 3) | 5 => (0, 2, 2, 4) | 6 => (2, 3, 4, 4)

/-- `1` when the tile `i` lies in the rectangle, else `0`. -/
def ind (i : Fin 7) (x1 y1 x2 y2 : Nat) : Nat :=
  if x1 ≤ (rect i).1 ∧ y1 ≤ (rect i).2.1 ∧ (rect i).2.2.1 ≤ x2 ∧ (rect i).2.2.2 ≤ y2 then 1 else 0

/-- A rectangle of no area, or a tile. -/
def Good (x1 y1 x2 y2 : Nat) : Prop := x2 ≤ x1 ∨ y2 ≤ y1 ∨ ∃ i, rect i = (x1, y1, x2, y2)

instance (x1 y1 x2 y2 : Nat) : Decidable (Good x1 y1 x2 y2) := by unfold Good; infer_instance

section check

set_option maxRecDepth 100000

theorem flat : ∀ x1 y1 x2 y2 : Fin 5, (x2 ≤ x1 ∨ y2 ≤ y1) →
    Good x1 y1 x2 y2 ∧ ∀ i, ind i x1 y1 x2 y2 = 0 := by
  decide +kernel

/-- `f >> g`: two good rectangles, one above the other, make a good one. -/
theorem vstack : ∀ x1 x2 : Fin 5, x1 ≤ x2 → ∀ y1 y2 : Fin 5, y1 ≤ y2 → ∀ y3 : Fin 5, y2 ≤ y3 →
    Good x1 y1 x2 y2 → Good x1 y2 x2 y3 →
    Good x1 y1 x2 y3 ∧ ∀ i, ind i x1 y1 x2 y3 = ind i x1 y1 x2 y2 + ind i x1 y2 x2 y3 := by
  decide +kernel

/-- `f @ g`: two good rectangles side by side make a good one. -/
theorem hstack : ∀ y1 y2 : Fin 5, y1 ≤ y2 → ∀ x1 x2 : Fin 5, x1 ≤ x2 → ∀ x3 : Fin 5, x2 ≤ x3 →
    Good x1 y1 x2 y2 → Good x2 y1 x3 y2 →
    Good x1 y1 x3 y2 ∧ ∀ i, ind i x1 y1 x3 y2 = ind i x1 y1 x2 y2 + ind i x2 y1 x3 y2 := by
  decide +kernel

/-- `pinwheel`: five good rectangles `a a b / d c b / d e e` make a good one. -/
theorem pin : ∀ x0 x1 : Fin 5, x0 ≤ x1 → ∀ x2 : Fin 5, x1 ≤ x2 → ∀ x3 : Fin 5, x2 ≤ x3 →
    ∀ y0 y1 : Fin 5, y0 ≤ y1 → ∀ y2 : Fin 5, y1 ≤ y2 → ∀ y3 : Fin 5, y2 ≤ y3 →
    Good x0 y0 x2 y1 → Good x2 y0 x3 y2 → Good x1 y1 x2 y2 → Good x0 y1 x1 y3 → Good x1 y2 x3 y3 →
    Good x0 y0 x3 y3 ∧ ∀ i, ind i x0 y0 x3 y3 = ind i x0 y0 x2 y1 + (ind i x0 y1 x1 y3
      + (ind i x1 y1 x2 y2 + (ind i x2 y0 x3 y2 + ind i x1 y2 x3 y3))) := by
  decide +kernel

/-- `pinwheel'`: five good rectangles `a b b / a c e / d d e` make a good one. -/
theorem pin' : ∀ x0 x1 : Fin 5, x0 ≤ x1 → ∀ x2 : Fin 5, x1 ≤ x2 → ∀ x3 : Fin 5, x2 ≤ x3 →
    ∀ y0 y1 : Fin 5, y0 ≤ y1 → ∀ y2 : Fin 5, y1 ≤ y2 → ∀ y3 : Fin 5, y2 ≤ y3 →
    Good x0 y0 x1 y2 → Good x1 y0 x3 y1 → Good x1 y1 x2 y2 → Good x0 y2 x2 y3 → Good x2 y1 x3 y3 →
    Good x0 y0 x3 y3 ∧ ∀ i, ind i x0 y0 x3 y3 = ind i x0 y0 x1 y2 + (ind i x1 y0 x3 y1
      + (ind i x1 y1 x2 y2 + (ind i x0 y2 x2 y3 + ind i x2 y1 x3 y3))) := by
  decide +kernel

/-- The grid is not a good rectangle. -/
theorem grid : ¬ Good 0 0 4 4 := by decide

end check

/-- The number of boxes of the tile `i` in a cell. -/
def cnt (i : Fin 7) {P P' : Pt} : (Free.cells Q.toSig).Cell P P' → Nat :=
  Free.count (S := Q.toSig) (fun b => if b.2.2.idx = i then 1 else 0)

/-- A square holds the tiles in its outline, and its outline has no area or
is a tile. -/
def Inv {P1 P2 P3 P4 : Pt} (s : FS.Square P1 P2 P3 P4) : Prop :=
  Good P1.1 P1.2 P4.1 P4.2 ∧ ∀ i, cnt i s.cell = ind i P1.1 P1.2 P4.1 P4.2

/-- The squares generated from the seven by identities, `>>`, `@` and the
two pinwheels. -/
inductive Gen : ∀ {P1 P2 P3 P4 : Pt}, FS.Square P1 P2 P3 P4 → Prop
  | gen {P1 P2 P3 P4 : Pt} (b : Tile P1 P2 P3 P4) : Gen ((FreeIso.τ Q).sq b)
  | id {P1 P2 : Pt} (X : FS.V.Hom P1 P2) : Gen (Square.id X)
  | unit {P1 P2 : Pt} (L : FS.H.Hom P1 P2) : Gen (Square.unit L)
  | comp {P1 P2 P3 P4 P5 P6 : Pt} {f : FS.Square P1 P2 P3 P4} {g : FS.Square P3 P4 P5 P6} h :
      Gen f → Gen g → Gen (Square.comp f g h)
  | tensor {P1 P2 P3 P4 P5 P6 : Pt} {f : FS.Square P1 P2 P4 P5} {g : FS.Square P2 P3 P5 P6} h :
      Gen f → Gen g → Gen (Square.tensor f g h)
  | pinwheel {P00 P20 P30 P01 P11 P21 P12 P22 P32 P03 P13 P33 : Pt}
      {a : FS.Square P00 P20 P01 P21} {b : FS.Square P20 P30 P22 P32}
      {c : FS.Square P11 P21 P12 P22} {d : FS.Square P01 P11 P03 P13}
      {e : FS.Square P12 P32 P13 P33} (h1 : a.Y = d.X ≫ c.X) (h2 : d.R = e.L ≫ c.L) (h3 : b.L = c.R ≫ a.R)
      (h4 : e.X = c.Y ≫ b.Y) :
      Gen a → Gen b → Gen c → Gen d → Gen e → Gen (Square.pinwheel h1 h2 h3 h4)
  | pinwheel' {P00 P10 P30 P11 P21 P31 P02 P12 P22 P03 P23 P33 : Pt}
      {a : FS.Square P00 P10 P02 P12} {b : FS.Square P10 P30 P11 P31}
      {c : FS.Square P11 P21 P12 P22} {d : FS.Square P02 P22 P03 P23}
      {e : FS.Square P21 P31 P23 P33} (h1 : a.R = c.L ≫ b.L) (h2 : b.Y = c.X ≫ e.X) (h3 : d.X = a.Y ≫ c.Y)
      (h4 : e.L = d.R ≫ c.R) :
      Gen a → Gen b → Gen c → Gen d → Gen e → Gen (Square.pinwheel' h1 h2 h3 h4)

theorem inv_gen {P1 P2 P3 P4 : Pt} (b : Tile P1 P2 P3 P4) : Inv ((FreeIso.τ Q).sq b) := by
  refine ⟨by cases b <;> decide, fun i => ?_⟩
  show cnt i (Free.gen (S := Q.toSig) ⟨P1, P4, b⟩) = ind i P1.1 P1.2 P4.1 P4.2
  unfold cnt
  rw [Free.count_gen]
  cases b <;> revert i <;> decide

theorem inv_id {P1 P2 : Pt} (X : FS.V.Hom P1 P2) : Inv (Square.id X) := by
  have k := flat P1.1 P1.2 P2.1 P2.2 (.inr (by rw [(V_path X).1]; exact Nat.le_refl _))
  exact ⟨k.1, fun i => (k.2 i).symm ▸ rfl⟩

theorem inv_unit {P1 P2 : Pt} (L : FS.H.Hom P1 P2) : Inv (Square.unit L) := by
  have k := flat P2.1 P2.2 P1.1 P1.2 (.inl (by rw [(H_path L).1]; exact Nat.le_refl _))
  exact ⟨k.1, fun i => (k.2 i).symm ▸ rfl⟩

theorem inv_comp {P1 P2 P3 P4 P5 P6 : Pt} (f : FS.Square P1 P2 P3 P4) (g : FS.Square P3 P4 P5 P6)
    (h : f.Y = g.X) (hf : Inv f) (hg : Inv g) : Inv (Square.comp f g h) := by
  have hc : ∀ i, cnt i (Square.comp f g h).cell = cnt i f.cell + cnt i g.cell := fun i => by
    show Free.count _ (FS.S.vc _ _) = _
    rw [Free.count_vc _ _ _ (sqComp_ok f g h), Free.count_W, Free.count_W]; rfl
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨-, e34, e31, e42, -, l13⟩ := corners f
  obtain ⟨-, e56, e53, e64, l34, l35⟩ := corners g
  obtain ⟨x1, y1⟩ := P1; obtain ⟨x2, y2⟩ := P2; obtain ⟨x3, y3⟩ := P3
  obtain ⟨x4, y4⟩ := P4; obtain ⟨x5, y5⟩ := P5; obtain ⟨x6, y6⟩ := P6
  simp only at *
  subst_vars
  obtain ⟨k1, k2⟩ := vstack _ _ l34 _ _ l13 _ l35 hf1 hg1
  exact ⟨k1, fun i => by rw [hc, hf2, hg2, k2]⟩

theorem inv_tensor {P1 P2 P3 P4 P5 P6 : Pt} (f : FS.Square P1 P2 P4 P5)
    (g : FS.Square P2 P3 P5 P6) (h : f.R = g.L) (hf : Inv f) (hg : Inv g) :
    Inv (Square.tensor f g h) := by
  have hc : ∀ i, cnt i (Square.tensor f g h).cell = cnt i f.cell + cnt i g.cell := fun i => by
    show Free.count _ (FS.S.vc _ _) = _
    rw [Free.count_vc _ _ _ (sqTensor_ok f g h), Free.count_W, Free.count_W]; rfl
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨e12, e45, e41, e52, l12, l14⟩ := corners f
  obtain ⟨e23, e56, -, e63, l23, -⟩ := corners g
  obtain ⟨x1, y1⟩ := P1; obtain ⟨x2, y2⟩ := P2; obtain ⟨x3, y3⟩ := P3
  obtain ⟨x4, y4⟩ := P4; obtain ⟨x5, y5⟩ := P5; obtain ⟨x6, y6⟩ := P6
  simp only at *
  subst_vars
  obtain ⟨k1, k2⟩ := hstack _ _ l14 _ _ l12 _ l23 hf1 hg1
  exact ⟨k1, fun i => by rw [hc, hf2, hg2, k2]⟩

theorem inv_pinwheel {P00 P20 P30 P01 P11 P21 P12 P22 P32 P03 P13 P33 : Pt}
    {a : FS.Square P00 P20 P01 P21} {b : FS.Square P20 P30 P22 P32}
    {c : FS.Square P11 P21 P12 P22} {d : FS.Square P01 P11 P03 P13}
    {e : FS.Square P12 P32 P13 P33} (h1 : a.Y = d.X ≫ c.X) (h2 : d.R = e.L ≫ c.L) (h3 : b.L = c.R ≫ a.R)
    (h4 : e.X = c.Y ≫ b.Y) (ha : Inv a) (hb : Inv b) (hc : Inv c)
    (hd : Inv d) (he : Inv e) : Inv (Square.pinwheel h1 h2 h3 h4) := by
  have hn : ∀ i, cnt i (Square.pinwheel h1 h2 h3 h4).cell = cnt i a.cell + (cnt i d.cell
      + (cnt i c.cell + (cnt i b.cell + cnt i e.cell))) := fun i => by
    show Free.count _ (FS.S.vcs _ _) = _
    rw [Free.count_vcs _ _ _ (Square.pin_ok h1 h2 h3 h4)]
    simp only [Square.pinHead, Square.pinTail, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    erw [Free.count_W, Free.count_W, Free.count_W, Free.count_W, Free.count_W]
    rfl
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb; obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd; obtain ⟨he1, he2⟩ := he
  obtain ⟨_, _, _, _, _, ly01⟩ := corners a
  obtain ⟨_, _, _, _, lx23, _⟩ := corners b
  obtain ⟨_, _, _, _, lx12, ly12⟩ := corners c
  obtain ⟨_, _, _, _, lx01, _⟩ := corners d
  obtain ⟨_, _, _, _, _, ly23⟩ := corners e
  obtain ⟨_, _⟩ := P00; obtain ⟨_, _⟩ := P20; obtain ⟨_, _⟩ := P30; obtain ⟨_, _⟩ := P01
  obtain ⟨_, _⟩ := P11; obtain ⟨_, _⟩ := P21; obtain ⟨_, _⟩ := P12; obtain ⟨_, _⟩ := P22
  obtain ⟨_, _⟩ := P32; obtain ⟨_, _⟩ := P03; obtain ⟨_, _⟩ := P13; obtain ⟨_, _⟩ := P33
  simp only at *
  subst_vars
  obtain ⟨k1, k2⟩ := pin _ _ lx01 _ lx12 _ lx23 _ _ ly01 _ ly12 _ ly23 ha1 hb1 hc1 hd1 he1
  exact ⟨k1, fun i => by rw [hn, ha2, hb2, hc2, hd2, he2, k2]⟩

theorem inv_pinwheel' {P00 P10 P30 P11 P21 P31 P02 P12 P22 P03 P23 P33 : Pt}
    {a : FS.Square P00 P10 P02 P12} {b : FS.Square P10 P30 P11 P31}
    {c : FS.Square P11 P21 P12 P22} {d : FS.Square P02 P22 P03 P23}
    {e : FS.Square P21 P31 P23 P33} (h1 : a.R = c.L ≫ b.L) (h2 : b.Y = c.X ≫ e.X) (h3 : d.X = a.Y ≫ c.Y)
    (h4 : e.L = d.R ≫ c.R) (ha : Inv a) (hb : Inv b) (hc : Inv c)
    (hd : Inv d) (he : Inv e) : Inv (Square.pinwheel' h1 h2 h3 h4) := by
  have hn : ∀ i, cnt i (Square.pinwheel' h1 h2 h3 h4).cell = cnt i a.cell + (cnt i b.cell
      + (cnt i c.cell + (cnt i d.cell + cnt i e.cell))) := fun i => by
    show Free.count _ (FS.S.vcs _ _) = _
    rw [Free.count_vcs _ _ _ (Square.pin_ok' h1 h2 h3 h4)]
    simp only [Square.pinHead', Square.pinTail', List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    erw [Free.count_W, Free.count_W, Free.count_W, Free.count_W, Free.count_W]
    rfl
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb; obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd; obtain ⟨he1, he2⟩ := he
  obtain ⟨_, _, _, _, lx01, ly02⟩ := corners a
  obtain ⟨_, _, _, _, lx13, ly01⟩ := corners b
  obtain ⟨_, _, _, _, lx12, ly12⟩ := corners c
  obtain ⟨_, _, _, _, _, ly23⟩ := corners d
  obtain ⟨_, _, _, _, lx23, _⟩ := corners e
  obtain ⟨_, _⟩ := P00; obtain ⟨_, _⟩ := P10; obtain ⟨_, _⟩ := P30; obtain ⟨_, _⟩ := P11
  obtain ⟨_, _⟩ := P21; obtain ⟨_, _⟩ := P31; obtain ⟨_, _⟩ := P02; obtain ⟨_, _⟩ := P12
  obtain ⟨_, _⟩ := P22; obtain ⟨_, _⟩ := P03; obtain ⟨_, _⟩ := P23; obtain ⟨_, _⟩ := P33
  simp only at *
  subst_vars
  obtain ⟨k1, k2⟩ := pin' _ _ lx01 _ lx12 _ lx23 _ _ ly01 _ ly12 _ ly23 ha1 hb1 hc1 hd1 he1
  exact ⟨k1, fun i => by rw [hn, ha2, hb2, hc2, hd2, he2, k2]⟩

/-- Every generated square holds no box and has an outline of no area, or is
one of the seven squares. -/
theorem generated_good {P1 P2 P3 P4 : Pt} {s : FS.Square P1 P2 P3 P4} (h : Gen s) : Inv s := by
  induction h with
  | gen b => exact inv_gen b
  | id X => exact inv_id X
  | unit L => exact inv_unit L
  | comp h _ _ ihf ihg => exact inv_comp _ _ h ihf ihg
  | tensor h _ _ ihf ihg => exact inv_tensor _ _ h ihf ihg
  | pinwheel h1 h2 h3 h4 _ _ _ _ _ ia ib ic id ie => exact inv_pinwheel h1 h2 h3 h4 ia ib ic id ie
  | pinwheel' h1 h2 h3 h4 _ _ _ _ _ ia ib ic id ie =>
    exact inv_pinwheel' h1 h2 h3 h4 ia ib ic id ie

/-- The staircase right along the row `y` from `x` to `x'`. -/
def r (y x x' : Fin 5) (h : x.val ≤ x'.val := by decide) : Q.toSig.Stair (x, y) (x', y) :=
  have e : (⟨x.val + (x'.val - x.val), by omega⟩ : Fin 5) = x' := Fin.ext (by
    show x.val + (x'.val - x.val) = x'.val; omega)
  e ▸ Path.map (fun A => A) (fun e => (Sum.inl e : Step V H _ _)) (row y x _ (by omega))

/-- The staircase up the column `x` from `y'` to `y`. -/
def u (x y y' : Fin 5) (h : y.val ≤ y'.val := by decide) : Q.toSig.Stair (x, y') (x, y) :=
  have e : (⟨y.val + (y'.val - y.val), by omega⟩ : Fin 5) = y' := Fin.ext (by
    show y.val + (y'.val - y.val) = y'.val; omega)
  e ▸ Path.map (fun A => A) (fun e => (Sum.inr e : Step V H _ _)) (col x y _ (by omega))

/-- The seven boxes, one layer each, in the order `A B D F E C G`. -/
def layers : List (Free.Layer Q.toSig (0, 4) (4, 0)) :=
  [⟨u 0 2 4, ⟨(0, 0), (1, 2), .A⟩, r 0 1 4⟩,
   ⟨u 0 2 4 ++ r 2 0 1 ++ u 1 1 2, ⟨(1, 0), (3, 1), .B⟩, r 0 3 4⟩,
   ⟨u 0 2 4 ++ r 2 0 1, ⟨(1, 1), (2, 2), .D⟩, r 1 2 3 ++ u 3 0 1 ++ r 0 3 4⟩,
   ⟨.nil _, ⟨(0, 2), (2, 4), .F⟩, u 2 1 2 ++ r 1 2 3 ++ u 3 0 1 ++ r 0 3 4⟩,
   ⟨r 4 0 2 ++ u 2 3 4, ⟨(2, 1), (3, 3), .E⟩, u 3 0 1 ++ r 0 3 4⟩,
   ⟨r 4 0 2 ++ u 2 3 4 ++ r 3 2 3, ⟨(3, 0), (4, 3), .C⟩, .nil _⟩,
   ⟨r 4 0 2, ⟨(2, 3), (4, 4), .G⟩, u 4 0 3⟩]

/-- The arrangement `ABBC / ADEC / FFEC / FFGG` as a diagram. -/
def diagram : Free.Diagram Q.toSig (0, 4) (4, 0) :=
  ⟨u 0 0 4 ++ r 0 0 4, layers, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

/-- The arrangement as a square of `F_sig Q`, with the sides of the grid. -/
noncomputable def seven : FS.Square (0, 0) (4, 0) (0, 4) (4, 4) :=
  ⟨row 0 0 4 (by decide), row 4 0 4 (by decide), col 0 0 4 (by decide), col 4 0 4 (by decide),
    Free.mk diagram, rfl, rfl⟩

/-- `seven` holds each of the seven boxes once. -/
theorem seven_count : ∀ i, cnt i seven.cell = 1 := by decide

/-- `seven` is not built from the seven squares and identities by `>>`, `@`
and the two pinwheels. -/
theorem not_generated : ¬ Gen seven := fun h => grid (generated_good h).1

end Seven

end DisCoLean.Double
