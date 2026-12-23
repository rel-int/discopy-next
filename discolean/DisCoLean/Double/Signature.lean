import DisCoLean.Double.Staircase

/-!
# Staircase signatures and the forgetful functor

A staircase signature has objects, two quivers, of arrows `V` and of proarrows
`H`, and boxes, each with a domain and a codomain: two paths with the same
ends in the two quivers together. The boxes are graded by their ends, as the
cells of `Staircase` are, which is equivalent to a set of boxes for each
parallel pair of paths and keeps every type independent of the paths.

A bundled staircase category `StaircaseCat` has its own categories `V` of
arrows, `H` of proarrows and `P` of staircases, with a functor from each of
`V` and `H` to `P` that is the identity on objects. Its morphisms are three
functors that agree on objects and commute with the inclusions, and a map of
cells that strictly preserves the identities, vertical composition and
whiskering. When `P` is the coproduct `V ∗ H`, as for the free staircase
categories, the functor on `P` is determined by the other two.

`StaircaseCat.sig` is the forgetful functor `U_sig`: it keeps the objects and
the underlying quivers of `V` and `H`, and its boxes from `p` to `q` are the
cells from `ev p` to `ev q`, where `ev` composes a path in `P`.
-/

namespace DisCoLean.Double

universe u

/-- The paths of a quiver, built from the right. -/
inductive Path {O : Type u} (E : O → O → Type u) : O → O → Type u
  | nil (A : O) : Path E A A
  | cons {A B C : O} : Path E A B → E B C → Path E A C

namespace Path

variable {O : Type u} {E : O → O → Type u}

/-- `p` then `q`. -/
def append {A B C : O} (p : Path E A B) : Path E B C → Path E A C
  | nil _ => p
  | cons q e => cons (p.append q) e

instance {A B C : O} : HAppend (Path E A B) (Path E B C) (Path E A C) := ⟨append⟩

@[simp] theorem append_nil {A B : O} (p : Path E A B) : p ++ (nil B : Path E B B) = p := rfl

@[simp] theorem append_cons {A B C D : O} (p : Path E A B) (q : Path E B C) (e : E C D) :
    p ++ cons q e = cons (p ++ q) e := rfl

@[simp] theorem nil_append {A B : O} (p : Path E A B) : (nil A : Path E A A) ++ p = p := by
  induction p with
  | nil => rfl
  | cons q e ih => exact congrArg (cons · e) ih

@[simp] theorem append_assoc {A B C D : O} (p : Path E A B) (q : Path E B C)
    (r : Path E C D) : p ++ q ++ r = p ++ (q ++ r) := by
  induction r with
  | nil => rfl
  | cons r e ih => exact congrArg (cons · e) ih

/-- The path of one edge. -/
def single {A B : O} (e : E A B) : Path E A B := cons (nil A) e

/-- The free category on a quiver. -/
abbrev cat (E : O → O → Type u) : Cat.{u, u} O where
  Hom := Path E
  id := nil
  comp p q := p ++ q
  id_comp := Path.nil_append
  comp_id := Path.append_nil
  assoc := Path.append_assoc

@[simp] theorem cat_comp {A B C : O} (p : Path E A B) (q : Path E B C) :
    (cat E).comp p q = p ++ q := rfl

@[simp] theorem cat_id (A : O) : (cat E).id A = nil A := rfl

/-- A map of edges extended to paths. -/
def map {O' : Type u} {E' : O' → O' → Type u} (ob : O → O')
    (f : ∀ {A B : O}, E A B → E' (ob A) (ob B)) {A : O} :
    {B : O} → Path E A B → Path E' (ob A) (ob B)
  | _, .nil _ => .nil _
  | _, .cons p e => .cons (map ob f p) (f e)

@[simp] theorem map_append {O' : Type u} {E' : O' → O' → Type u} (ob : O → O')
    (f : ∀ {A B : O}, E A B → E' (ob A) (ob B)) {A B C : O} (p : Path E A B)
    (q : Path E B C) : map ob f (p ++ q) = map ob f p ++ map ob f q := by
  induction q with
  | nil => rfl
  | cons q e ih => exact congrArg (cons · (f e)) ih

/-- The functor from the free category that extends a map of edges. -/
def fold {O' : Type u} (C : Cat.{u, u} O') (ob : O → O')
    (f : ∀ {A B : O}, E A B → C.Hom (ob A) (ob B)) {A : O} :
    {B : O} → Path E A B → C.Hom (ob A) (ob B)
  | _, .nil _ => C.id (ob A)
  | _, .cons p e => C.comp (fold C ob f p) (f e)

@[simp] theorem fold_append {O' : Type u} (C : Cat.{u, u} O') (ob : O → O')
    (f : ∀ {A B : O}, E A B → C.Hom (ob A) (ob B)) {A B D : O} (p : Path E A B)
    (q : Path E B D) : fold C ob f (p ++ q) = C.comp (fold C ob f p) (fold C ob f q) := by
  induction q with
  | nil => exact (C.comp_id _).symm
  | cons q e ih =>
    show C.comp (fold C ob f (p ++ q)) (f e) = _
    rw [ih]; exact C.assoc _ _ _

@[simp] theorem fold_single {O' : Type u} (C : Cat.{u, u} O') (ob : O → O')
    (f : ∀ {A B : O}, E A B → C.Hom (ob A) (ob B)) {A B : O} (e : E A B) :
    fold C ob f (single e) = f e := C.id_comp _

@[simp] theorem fold_map {O' O'' : Type u} {E' : O' → O' → Type u} (C : Cat.{u, u} O'')
    (ob : O → O') (f : ∀ {A B : O}, E A B → E' (ob A) (ob B)) (ob' : O' → O'')
    (g : ∀ {A B : O'}, E' A B → C.Hom (ob' A) (ob' B)) {A B : O} (p : Path E A B) :
    fold C ob' g (map ob f p) = fold C (fun A => ob' (ob A)) (fun e => g (f e)) p := by
  induction p with
  | nil => rfl
  | cons p e ih => exact congrArg (C.comp · _) ih

/-- A functor from the free category is the fold of its values on edges. -/
theorem fold_unique {O' : Type u} (C : Cat.{u, u} O') (ob : O → O')
    (F : ∀ {A B : O}, Path E A B → C.Hom (ob A) (ob B))
    (h_nil : ∀ A, F (nil A) = C.id (ob A))
    (h_app : ∀ {A B D : O} (p : Path E A B) (q : Path E B D), F (p ++ q) = C.comp (F p) (F q))
    {A B : O} (p : Path E A B) : F p = fold C ob (fun e => F (single e)) p := by
  induction p with
  | nil => exact h_nil A
  | cons p e ih =>
    show F (p ++ single e) = _
    rw [h_app, ih]; rfl

end Path

namespace Cat

variable {O O' : Type u}

/-- A functor between categories on `O` and `O'` with object map `ob`. -/
structure Functor (C : Cat.{u, u} O) (D : Cat.{u, u} O') (ob : O → O') where
  map : ∀ {A B : O}, C.Hom A B → D.Hom (ob A) (ob B)
  map_id : ∀ (A : O), map (C.id A) = D.id (ob A)
  map_comp : ∀ {A B C' : O} (f : C.Hom A B) (g : C.Hom B C'), map (f ≫ g) = map f ≫ map g

end Cat

/-- An edge of a staircase: an arrow or a proarrow. -/
abbrev Step {O : Type u} (V H : O → O → Type u) (A B : O) : Type u := V A B ⊕ H A B

/-- The map of steps given by maps of arrows and proarrows. -/
def Step.map {O O' : Type u} {V H : O → O → Type u} {V' H' : O' → O' → Type u} (ob : O → O')
    (fV : ∀ {A B : O}, V A B → V' (ob A) (ob B)) (fH : ∀ {A B : O}, H A B → H' (ob A) (ob B))
    {A B : O} : Step V H A B → Step V' H' (ob A) (ob B)
  | .inl x => .inl (fV x)
  | .inr y => .inr (fH y)

/-- A staircase signature. -/
structure Signature where
  Ob : Type u
  V : Ob → Ob → Type u
  H : Ob → Ob → Type u
  Box : Ob → Ob → Type u
  dom : ∀ {A B : Ob}, Box A B → Path (Step V H) A B
  cod : ∀ {A B : Ob}, Box A B → Path (Step V H) A B

namespace Signature

/-- The paths of a signature, the staircases of its boxes. -/
abbrev Stair (S : Signature.{u}) := Path (Step S.V S.H)

/-- A morphism of signatures. -/
structure Hom (S T : Signature.{u}) where
  ob : S.Ob → T.Ob
  V : ∀ {A B : S.Ob}, S.V A B → T.V (ob A) (ob B)
  H : ∀ {A B : S.Ob}, S.H A B → T.H (ob A) (ob B)
  box : ∀ {A B : S.Ob}, S.Box A B → T.Box (ob A) (ob B)
  dom_box : ∀ {A B : S.Ob} (b : S.Box A B), T.dom (box b) = Path.map ob (Step.map ob V H) (S.dom b)
  cod_box : ∀ {A B : S.Ob} (b : S.Box A B), T.cod (box b) = Path.map ob (Step.map ob V H) (S.cod b)

/-- Two morphisms of signatures with the same object map are equal when they agree
on arrows, proarrows and boxes. -/
theorem Hom.ext' {S T : Signature.{u}} {f g : Hom S T} (h0 : f.ob = g.ob)
    (hV : ∀ {A B : S.Ob} (x : S.V A B), HEq (f.V x) (g.V x))
    (hH : ∀ {A B : S.Ob} (x : S.H A B), HEq (f.H x) (g.H x))
    (hb : ∀ {A B : S.Ob} (b : S.Box A B), HEq (f.box b) (g.box b)) : f = g := by
  cases f with
  | mk ob V H box =>
    cases g with
    | mk ob' V' H' box' =>
      cases h0
      have e1 : @V = @V' := by funext A B x; exact eq_of_heq (hV x)
      have e2 : @H = @H' := by funext A B x; exact eq_of_heq (hH x)
      have e3 : @box = @box' := by funext A B x; exact eq_of_heq (hb x)
      subst e1 e2 e3; rfl

end Signature

/-- A staircase category with its categories of arrows, proarrows and
staircases. -/
structure StaircaseCat where
  Ob : Type u
  V : Cat.{u, u} Ob
  H : Cat.{u, u} Ob
  P : Cat.{u, u} Ob
  iV : Cat.Functor V P (fun A => A)
  iH : Cat.Functor H P (fun A => A)
  G : Cells.{u, u, u} P
  S : Staircase G

namespace StaircaseCat

/-- A morphism of staircase categories. -/
structure Hom (C D : StaircaseCat.{u}) where
  ob : C.Ob → D.Ob
  V : Cat.Functor C.V D.V ob
  H : Cat.Functor C.H D.H ob
  P : Cat.Functor C.P D.P ob
  P_iV : ∀ {A B : C.Ob} (x : C.V.Hom A B), P.map (C.iV.map x) = D.iV.map (V.map x)
  P_iH : ∀ {A B : C.Ob} (x : C.H.Hom A B), P.map (C.iH.map x) = D.iH.map (H.map x)
  cell : ∀ {A B : C.Ob}, C.G.Cell A B → D.G.Cell (ob A) (ob B)
  src_cell : ∀ {A B : C.Ob} (c : C.G.Cell A B), D.G.src (cell c) = P.map (C.G.src c)
  tgt_cell : ∀ {A B : C.Ob} (c : C.G.Cell A B), D.G.tgt (cell c) = P.map (C.G.tgt c)
  cell_id : ∀ {A B : C.Ob} (S : C.P.Hom A B), cell (C.S.id S) = D.S.id (P.map S)
  cell_vcomp : ∀ {A B : C.Ob} (f g : C.G.Cell A B) h h',
    cell (C.S.vcomp f g h) = D.S.vcomp (cell f) (cell g) h'
  cell_W : ∀ {A B C' D' : C.Ob} (u : C.P.Hom A B) (f : C.G.Cell B C') (v : C.P.Hom C' D'),
    cell (C.S.W u f v) = D.S.W (P.map u) (cell f) (P.map v)

theorem Hom.ext' {C D : StaircaseCat.{u}} {f g : Hom C D} (h0 : f.ob = g.ob)
    (hV : ∀ {A B : C.Ob} (x : C.V.Hom A B), HEq (f.V.map x) (g.V.map x))
    (hH : ∀ {A B : C.Ob} (x : C.H.Hom A B), HEq (f.H.map x) (g.H.map x))
    (hP : ∀ {A B : C.Ob} (x : C.P.Hom A B), HEq (f.P.map x) (g.P.map x))
    (hc : ∀ {A B : C.Ob} (c : C.G.Cell A B), HEq (f.cell c) (g.cell c)) : f = g := by
  cases f with
  | mk ob V H P _ _ cell =>
    cases g with
    | mk ob' V' H' P' _ _ cell' =>
      cases h0
      obtain ⟨Vm, _, _⟩ := V
      obtain ⟨Hm, _, _⟩ := H
      obtain ⟨Pm, _, _⟩ := P
      obtain ⟨Vm', _, _⟩ := V'
      obtain ⟨Hm', _, _⟩ := H'
      obtain ⟨Pm', _, _⟩ := P'
      have e1 : @Vm = @Vm' := by funext A B x; exact eq_of_heq (hV x)
      have e2 : @Hm = @Hm' := by funext A B x; exact eq_of_heq (hH x)
      have e3 : @Pm = @Pm' := by funext A B x; exact eq_of_heq (hP x)
      have e4 : @cell = @cell' := by funext A B x; exact eq_of_heq (hc x)
      subst e1 e2 e3 e4; rfl

variable (C : StaircaseCat.{u})

/-- A step as a staircase of length one. -/
def evStep {A B : C.Ob} : Step C.V.Hom C.H.Hom A B → C.P.Hom A B
  | .inl x => C.iV.map x
  | .inr y => C.iH.map y

/-- A path of arrows and proarrows composed in `P`. -/
def ev {A B : C.Ob} (p : Path (Step C.V.Hom C.H.Hom) A B) : C.P.Hom A B :=
  Path.fold C.P (fun A => A) (C.evStep) p

/-- The forgetful functor `U_sig` on objects: the underlying quivers, and as
boxes the cells between composites. -/
abbrev sig : Signature.{u} where
  Ob := C.Ob
  V := C.V.Hom
  H := C.H.Hom
  Box A B := (p : Path (Step C.V.Hom C.H.Hom) A B) × (q : Path (Step C.V.Hom C.H.Hom) A B) ×
    {c : C.G.Cell A B // C.G.src c = C.ev p ∧ C.G.tgt c = C.ev q}
  dom b := b.1
  cod b := b.2.1

theorem sig_box_ext {A B : C.Ob} {x y : C.sig.Box A B} (e1 : x.1 = y.1) (e2 : x.2.1 = y.2.1)
    (e3 : x.2.2.1 = y.2.2.1) : x = y := by
  obtain ⟨p, q, c, hc⟩ := x
  obtain ⟨p', q', c', hc'⟩ := y
  simp only at e1 e2 e3
  subst e1 e2 e3; rfl

end StaircaseCat

end DisCoLean.Double
