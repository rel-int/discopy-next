/-!
# Staircase categories

A model of `discopy.abc.StaircaseCategory`. The 1-cells are the arrows of a
category `P`, the staircases, and a cell has a source and a target staircase
with the same ends. A cell is fitted below another where their staircases
overlap. The Python `then` takes the overlap as an `offset`. Here it is a
factorisation of the two staircases. A factorisation only has a type in one of
four shapes, so there are four fits:

- `inside`: the source of `g` is inside the target of `f`, `offset >= 0`;
- `right`: `g` sticks out on the right, `offset >= 0`;
- `left`: `f` sticks out on the right and `g` on the left, `offset < 0`;
- `both`: `g` sticks out on both sides, `offset < 0`.

The Python `tensor` with an offset is `then` with the same offset, so its law
`tensor_fit` is a definition here, not a law. The law `fit_identity` follows
from `fit_whisker` and `fit_unitality` (`Staircase.fit_identity`).

The main theorem is `ofTwo_toTwo` and `toTwo_ofTwo`: the remaining laws are
equivalent to a strict 2-category on `P`, with the same cells. A 2-category is
given here by vertical composition and whiskering, the presentation of
Mathlib's `Bicategory` with identity associators and unitors.

Cells are graded by their two ends only: `Cell A B` is the type of cells whose
staircases go from `A` to `B`. The staircases of a cell are functions of it.
Every law is an equation between cells of the same type, so no cell is ever
transported along an equation of staircases.
-/

namespace DisCoLean.Double

universe u v w

/-- A category on the objects `O`, with composition in diagrammatic order. -/
structure Cat (O : Type u) where
  Hom : O → O → Type v
  id : (A : O) → Hom A A
  comp : {A B C : O} → Hom A B → Hom B C → Hom A C
  id_comp : ∀ {A B : O} (f : Hom A B), comp (id A) f = f
  comp_id : ∀ {A B : O} (f : Hom A B), comp f (id B) = f
  assoc : ∀ {A B C D : O} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)

/-- `f ≫ g` is `f` then `g`. -/
scoped infixr:80 " ≫ " => Cat.comp _

namespace Cat

variable {O : Type u} (P : Cat.{u, v} O)

@[simp] theorem id_comp' {A B : O} (f : P.Hom A B) : P.id A ≫ f = f :=
  P.id_comp f

@[simp] theorem comp_id' {A B : O} (f : P.Hom A B) : f ≫ P.id B = f :=
  P.comp_id f

@[simp] theorem assoc' {A B C D : O} (f : P.Hom A B) (g : P.Hom B C)
    (h : P.Hom C D) : (f ≫ g) ≫ h = f ≫ g ≫ h :=
  P.assoc f g h

end Cat

/-- Cells over a category `P`: those from `A` to `B` have a source and a
target in `P.Hom A B`. -/
structure Cells {O : Type u} (P : Cat.{u, v} O) where
  Cell : O → O → Type w
  src : ∀ {A B : O}, Cell A B → P.Hom A B
  tgt : ∀ {A B : O}, Cell A B → P.Hom A B

variable {O : Type u} {P : Cat.{u, v} O}

/-- The laws of a staircase category but `fit_whisker`: identities and the
four fits, with the laws of the Python but `fit_whisker`, stated apart as
`WhiskerLaw` since it is not redundant, `tensor_fit`, a definition here, and
`fit_identity`, a theorem. The first ten fields say what the boundary of
each operation is, which the Python reads off its types. -/
structure PreStaircase (G : Cells.{u, v, w} P) where
  id : ∀ {A B : O}, P.Hom A B → G.Cell A B
  inside : ∀ {A B C D : O} (f : G.Cell A D) (g : G.Cell B C)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D),
    G.tgt f = u ≫ m ≫ v → G.src g = m → G.Cell A D
  right : ∀ {A B C D : O} (f : G.Cell A C) (g : G.Cell B D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D),
    G.tgt f = u ≫ m → G.src g = m ≫ v → G.Cell A D
  left : ∀ {A B C D : O} (f : G.Cell B D) (g : G.Cell A C)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D),
    G.tgt f = m ≫ v → G.src g = u ≫ m → G.Cell A D
  both : ∀ {A B C D : O} (f : G.Cell B C) (g : G.Cell A D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D),
    G.tgt f = m → G.src g = u ≫ m ≫ v → G.Cell A D
  src_id : ∀ {A B : O} (S : P.Hom A B), G.src (id S) = S
  tgt_id : ∀ {A B : O} (S : P.Hom A B), G.tgt (id S) = S
  src_inside : ∀ {A B C D : O} (f : G.Cell A D) (g : G.Cell B C) u m v hf hg,
    G.src (inside f g u m v hf hg) = G.src f
  tgt_inside : ∀ {A B C D : O} (f : G.Cell A D) (g : G.Cell B C) u m v hf hg,
    G.tgt (inside f g u m v hf hg) = u ≫ G.tgt g ≫ v
  src_right : ∀ {A B C D : O} (f : G.Cell A C) (g : G.Cell B D) u m v hf hg,
    G.src (right f g u m v hf hg) = G.src f ≫ v
  tgt_right : ∀ {A B C D : O} (f : G.Cell A C) (g : G.Cell B D) u m v hf hg,
    G.tgt (right f g u m v hf hg) = u ≫ G.tgt g
  src_left : ∀ {A B C D : O} (f : G.Cell B D) (g : G.Cell A C) u m v hf hg,
    G.src (left f g u m v hf hg) = u ≫ G.src f
  tgt_left : ∀ {A B C D : O} (f : G.Cell B D) (g : G.Cell A C) u m v hf hg,
    G.tgt (left f g u m v hf hg) = G.tgt g ≫ v
  src_both : ∀ {A B C D : O} (f : G.Cell B C) (g : G.Cell A D) u m v hf hg,
    G.src (both f g u m v hf hg) = u ≫ G.src f ≫ v
  tgt_both : ∀ {A B C D : O} (f : G.Cell B C) (g : G.Cell A D) u m v hf hg,
    G.tgt (both f g u m v hf hg) = G.tgt g
  /-- An identity fitted anywhere along the target of a cell does nothing. -/
  fit_unitality_target : ∀ {A B C D : O} (f : G.Cell A D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg,
    inside f (id m) u m v hf hg = f
  /-- A cell fitted along the whole of an identity is itself. -/
  fit_unitality_source : ∀ {A B : O} (f : G.Cell A B) hf hg,
    inside (id (G.src f)) f (P.id A) (G.src f) (P.id B) hf hg = f
  fit_associativity : ∀ {A B C D E F : O}
    (f : G.Cell A F) (g : G.Cell B E) (h : G.Cell C D)
    (u : P.Hom A B) (m : P.Hom B E) (v : P.Hom E F)
    (p : P.Hom B C) (n : P.Hom C D) (q : P.Hom D E) hf hg hg' hh h1 h2,
    inside (inside f g u m v hf hg) h (u ≫ p) n (q ≫ v) h1 hh
      = inside f (inside g h p n q hg' hh) u m v hf h2
  fit_exchange : ∀ {A B C D E F : O}
    (f : G.Cell A F) (g : G.Cell B C) (h : G.Cell D E)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) (n : P.Hom D E)
    (w : P.Hom E F) h1 hg h2 hh h3 h4,
    inside (inside f g u m (v ≫ n ≫ w) h1 hg) h (u ≫ G.tgt g ≫ v) n w h2 hh
      = inside (inside f h (u ≫ m ≫ v) n w h3 hh) g u m (v ≫ G.tgt h ≫ w) h4 hg
  fit_right : ∀ {A B C D : O} (f : G.Cell A C) (g : G.Cell B D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg h1 h2 h3 h4,
    right f g u m v hf hg
      = inside (right f (id v) (u ≫ m) (P.id C) v h1 h2) g u (m ≫ v) (P.id D) h3 h4
  fit_left : ∀ {A B C D : O} (f : G.Cell B D) (g : G.Cell A C)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg h1 h2 h3 h4,
    left f g u m v hf hg
      = inside (right (id u) f u (P.id B) (G.src f) h1 h2) g (P.id A) (u ≫ m) v h3 h4
  fit_both : ∀ {A B C D : O} (f : G.Cell B C) (g : G.Cell A D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg h1 h2 h3 h4,
    both f g u m v hf hg
      = left (right f (id v) (G.tgt f) (P.id C) v h1 h2) g u (m ≫ v) (P.id D) h3 h4

/-- The law `fit_whisker`: whiskering on the right is fitting in a longer
identity. -/
def PreStaircase.WhiskerLaw {G : Cells.{u, v, w} P} (s : PreStaircase G) : Prop :=
  ∀ {A B C : O} (f : G.Cell A B) (v : P.Hom B C) h1 h2 h3 h4,
    s.right f (s.id v) (G.tgt f) (P.id B) v h1 h2
      = s.inside (s.id (G.src f ≫ v)) f (P.id A) (G.src f) v h3 h4

/-- A staircase category, i.e. `abc.StaircaseCategory`: the laws of
`PreStaircase` and `fit_whisker`. -/
structure Staircase (G : Cells.{u, v, w} P) extends PreStaircase G where
  fit_whisker : toPreStaircase.WhiskerLaw

/-- A strict 2-category on `P` with cells `G`: vertical composition `vcomp`
and whiskering, with the laws of Mathlib's `Bicategory` when its associators
and unitors are identities. -/
structure TwoCategory (G : Cells.{u, v, w} P) where
  id : ∀ {A B : O}, P.Hom A B → G.Cell A B
  vcomp : ∀ {A B : O} (f g : G.Cell A B), G.tgt f = G.src g → G.Cell A B
  whiskerLeft : ∀ {A B C : O}, P.Hom A B → G.Cell B C → G.Cell A C
  whiskerRight : ∀ {A B C : O}, G.Cell A B → P.Hom B C → G.Cell A C
  src_id : ∀ {A B : O} (S : P.Hom A B), G.src (id S) = S
  tgt_id : ∀ {A B : O} (S : P.Hom A B), G.tgt (id S) = S
  src_vcomp : ∀ {A B : O} (f g : G.Cell A B) h, G.src (vcomp f g h) = G.src f
  tgt_vcomp : ∀ {A B : O} (f g : G.Cell A B) h, G.tgt (vcomp f g h) = G.tgt g
  src_whiskerLeft : ∀ {A B C : O} (u : P.Hom A B) (f : G.Cell B C),
    G.src (whiskerLeft u f) = u ≫ G.src f
  tgt_whiskerLeft : ∀ {A B C : O} (u : P.Hom A B) (f : G.Cell B C),
    G.tgt (whiskerLeft u f) = u ≫ G.tgt f
  src_whiskerRight : ∀ {A B C : O} (f : G.Cell A B) (v : P.Hom B C),
    G.src (whiskerRight f v) = G.src f ≫ v
  tgt_whiskerRight : ∀ {A B C : O} (f : G.Cell A B) (v : P.Hom B C),
    G.tgt (whiskerRight f v) = G.tgt f ≫ v
  id_vcomp : ∀ {A B : O} (f : G.Cell A B) h, vcomp (id (G.src f)) f h = f
  vcomp_id : ∀ {A B : O} (f : G.Cell A B) h, vcomp f (id (G.tgt f)) h = f
  vcomp_assoc : ∀ {A B : O} (f g k : G.Cell A B) h1 h2 h3 h4,
    vcomp (vcomp f g h1) k h2 = vcomp f (vcomp g k h3) h4
  whiskerLeft_id : ∀ {A B C : O} (u : P.Hom A B) (S : P.Hom B C),
    whiskerLeft u (id S) = id (u ≫ S)
  whiskerLeft_vcomp : ∀ {A B C : O} (u : P.Hom A B) (f g : G.Cell B C) h h',
    whiskerLeft u (vcomp f g h) = vcomp (whiskerLeft u f) (whiskerLeft u g) h'
  id_whiskerLeft : ∀ {A B : O} (f : G.Cell A B), whiskerLeft (P.id A) f = f
  comp_whiskerLeft : ∀ {A B C D : O} (u : P.Hom A B) (u' : P.Hom B C)
    (f : G.Cell C D), whiskerLeft (u ≫ u') f = whiskerLeft u (whiskerLeft u' f)
  id_whiskerRight : ∀ {A B C : O} (S : P.Hom A B) (v : P.Hom B C),
    whiskerRight (id S) v = id (S ≫ v)
  vcomp_whiskerRight : ∀ {A B C : O} (f g : G.Cell A B) h (v : P.Hom B C) h',
    whiskerRight (vcomp f g h) v = vcomp (whiskerRight f v) (whiskerRight g v) h'
  whiskerRight_id : ∀ {A B : O} (f : G.Cell A B), whiskerRight f (P.id B) = f
  whiskerRight_comp : ∀ {A B C D : O} (f : G.Cell A B) (v : P.Hom B C)
    (v' : P.Hom C D), whiskerRight f (v ≫ v') = whiskerRight (whiskerRight f v) v'
  whisker_assoc : ∀ {A B C D : O} (u : P.Hom A B) (f : G.Cell B C)
    (v : P.Hom C D), whiskerRight (whiskerLeft u f) v = whiskerLeft u (whiskerRight f v)
  whisker_exchange : ∀ {A B C : O} (f : G.Cell A B) (g : G.Cell B C) h1 h2,
    vcomp (whiskerLeft (G.src f) g) (whiskerRight f (G.tgt g)) h1
      = vcomp (whiskerRight f (G.src g)) (whiskerLeft (G.tgt f) g) h2

namespace Staircase

variable {G : Cells.{u, v, w} P} (s : Staircase G)

@[simp] theorem src_id' {A B : O} (S : P.Hom A B) : G.src (s.id S) = S := s.src_id S
@[simp] theorem tgt_id' {A B : O} (S : P.Hom A B) : G.tgt (s.id S) = S := s.tgt_id S

@[simp] theorem src_inside' {A B C D : O} (f : G.Cell A D) (g : G.Cell B C) u m v hf hg :
    G.src (s.inside f g u m v hf hg) = G.src f := s.src_inside f g u m v hf hg
@[simp] theorem tgt_inside' {A B C D : O} (f : G.Cell A D) (g : G.Cell B C) u m v hf hg :
    G.tgt (s.inside f g u m v hf hg) = u ≫ G.tgt g ≫ v := s.tgt_inside f g u m v hf hg
@[simp] theorem src_right' {A B C D : O} (f : G.Cell A C) (g : G.Cell B D) u m v hf hg :
    G.src (s.right f g u m v hf hg) = G.src f ≫ v := s.src_right f g u m v hf hg
@[simp] theorem tgt_right' {A B C D : O} (f : G.Cell A C) (g : G.Cell B D) u m v hf hg :
    G.tgt (s.right f g u m v hf hg) = u ≫ G.tgt g := s.tgt_right f g u m v hf hg
@[simp] theorem src_left' {A B C D : O} (f : G.Cell B D) (g : G.Cell A C) u m v hf hg :
    G.src (s.left f g u m v hf hg) = u ≫ G.src f := s.src_left f g u m v hf hg
@[simp] theorem tgt_left' {A B C D : O} (f : G.Cell B D) (g : G.Cell A C) u m v hf hg :
    G.tgt (s.left f g u m v hf hg) = G.tgt g ≫ v := s.tgt_left f g u m v hf hg
@[simp] theorem src_both' {A B C D : O} (f : G.Cell B C) (g : G.Cell A D) u m v hf hg :
    G.src (s.both f g u m v hf hg) = u ≫ G.src f ≫ v := s.src_both f g u m v hf hg
@[simp] theorem tgt_both' {A B C D : O} (f : G.Cell B C) (g : G.Cell A D) u m v hf hg :
    G.tgt (s.both f g u m v hf hg) = G.tgt g := s.tgt_both f g u m v hf hg

theorem inside_congr {A B C D : O} {f f' : G.Cell A D} {g g' : G.Cell B C}
    {u u' : P.Hom A B} {m m' : P.Hom B C} {v v' : P.Hom C D} {hf hg hf' hg'}
    (ef : f = f') (eg : g = g') (eu : u = u') (em : m = m') (ev : v = v') :
    s.inside f g u m v hf hg = s.inside f' g' u' m' v' hf' hg' := by
  subst ef eg eu em ev; rfl

theorem right_congr {A B C D : O} {f f' : G.Cell A C} {g g' : G.Cell B D}
    {u u' : P.Hom A B} {m m' : P.Hom B C} {v v' : P.Hom C D} {hf hg hf' hg'}
    (ef : f = f') (eg : g = g') (eu : u = u') (em : m = m') (ev : v = v') :
    s.right f g u m v hf hg = s.right f' g' u' m' v' hf' hg' := by
  subst ef eg eu em ev; rfl

theorem left_congr {A B C D : O} {f f' : G.Cell B D} {g g' : G.Cell A C}
    {u u' : P.Hom A B} {m m' : P.Hom B C} {v v' : P.Hom C D} {hf hg hf' hg'}
    (ef : f = f') (eg : g = g') (eu : u = u') (em : m = m') (ev : v = v') :
    s.left f g u m v hf hg = s.left f' g' u' m' v' hf' hg' := by
  subst ef eg eu em ev; rfl

/-- `g` whiskered by `u` and `v`, i.e. fitted inside the identity on
`u ≫ G.src g ≫ v`. -/
def W {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D) : G.Cell A D :=
  s.inside (s.id (u ≫ G.src g ≫ v)) g u (G.src g) v (s.tgt_id _) rfl

/-- The vertical composite, the fit of `g` along the whole target of `f`. -/
def vcomp {A B : O} (f g : G.Cell A B) (h : G.tgt f = G.src g) : G.Cell A B :=
  s.inside f g (P.id A) (G.src g) (P.id B) (by simp [h]) rfl

@[simp] theorem src_W {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D) :
    G.src (s.W u g v) = u ≫ G.src g ≫ v := by simp [W]
@[simp] theorem tgt_W {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D) :
    G.tgt (s.W u g v) = u ≫ G.tgt g ≫ v := by simp [W]
@[simp] theorem src_vcomp {A B : O} (f g : G.Cell A B) h :
    G.src (s.vcomp f g h) = G.src f := by simp [vcomp]
@[simp] theorem tgt_vcomp {A B : O} (f g : G.Cell A B) h :
    G.tgt (s.vcomp f g h) = G.tgt g := by simp [vcomp]

theorem vcomp_congr {A B : O} {f f' g g' : G.Cell A B} {h h'}
    (ef : f = f') (eg : g = g') : s.vcomp f g h = s.vcomp f' g' h' := by
  subst ef eg; rfl

theorem W_congr {A B C D : O} {u u' : P.Hom A B} {g g' : G.Cell B C} {v v' : P.Hom C D}
    (eu : u = u') (eg : g = g') (ev : v = v') : s.W u g v = s.W u' g' v' := by
  subst eu eg ev; rfl

theorem W_one {A B : O} (g : G.Cell A B) : s.W (P.id A) g (P.id B) = g :=
  (s.inside_congr (by simp) rfl rfl rfl rfl).trans (s.fit_unitality_source g (by simp) rfl)

/-- Fitting inside the target is composing with the whiskered cell. -/
theorem inside_eq {A B C D : O} (f : G.Cell A D) (g : G.Cell B C)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg :
    s.inside f g u m v hf hg = s.vcomp f (s.W u g v) (by simp [hf, hg]) := by
  have e1 := s.fit_unitality_target f (P.id A) (u ≫ G.src g ≫ v) (P.id D)
    (by simp [hf, hg]) (s.src_id _)
  have e2 := s.fit_associativity f (s.id (u ≫ G.src g ≫ v)) g (P.id A)
    (u ≫ G.src g ≫ v) (P.id D) u (G.src g) v (by simp [hf, hg]) (s.src_id _)
    (s.tgt_id _) rfl (by simp) (by simp)
  refine (s.inside_congr e1.symm rfl (by simp) hg.symm (by simp)).trans (e2.trans ?_)
  exact s.inside_congr rfl rfl rfl (by simp [W]) rfl

theorem W_W {A B C D E F : O} (u : P.Hom A B) (u' : P.Hom B C) (g : G.Cell C D)
    (v' : P.Hom D E) (v : P.Hom E F) :
    s.W u (s.W u' g v') v = s.W (u ≫ u') g (v' ≫ v) := by
  have e2 := s.fit_associativity (s.id (u ≫ (u' ≫ G.src g ≫ v') ≫ v))
    (s.id (u' ≫ G.src g ≫ v')) g u (u' ≫ G.src g ≫ v') v u' (G.src g) v'
    (by simp) (s.src_id _) (s.tgt_id _) rfl (by simp) (by simp)
  have e1 := s.fit_unitality_target (s.id (u ≫ (u' ≫ G.src g ≫ v') ≫ v)) u
    (u' ≫ G.src g ≫ v') v (by simp) (s.src_id _)
  refine Eq.trans ?_ (e2.symm.trans ?_)
  · exact s.inside_congr (by simp) rfl rfl (by simp) rfl
  · exact s.inside_congr (e1.trans (congrArg s.id (by simp))) rfl rfl rfl rfl

theorem W_vcomp {A B C D : O} (u : P.Hom A B) (f g : G.Cell B C) (v : P.Hom C D) h h' :
    s.W u (s.vcomp f g h) v = s.vcomp (s.W u f v) (s.W u g v) h' := by
  have e := s.fit_associativity (s.id (u ≫ G.src f ≫ v)) f g u (G.src f) v
    (P.id _) (G.src g) (P.id _) (by simp) rfl (by simp [h]) rfl (by simp [h]) (by simp)
  refine Eq.trans ?_ (e.symm.trans ?_)
  · exact s.inside_congr (by simp) rfl rfl (by simp) rfl
  · exact (s.inside_congr rfl rfl (by simp) rfl (by simp)).trans
      (s.inside_eq (s.W u f v) g u (G.src g) v (by simp [h]) rfl)

theorem vcomp_assoc {A B : O} (f g k : G.Cell A B) h1 h2 h3 h4 :
    s.vcomp (s.vcomp f g h1) k h2 = s.vcomp f (s.vcomp g k h3) h4 := by
  have e := s.fit_associativity f g k (P.id _) (G.src g) (P.id _) (P.id _) (G.src k)
    (P.id _) (by simp [h1]) rfl (by simp [h3]) rfl (by simp [h3]) (by simp)
  exact (s.inside_congr rfl rfl (by simp) rfl (by simp)).trans
    (e.trans (s.inside_congr rfl rfl rfl (by simp) rfl))

theorem id_vcomp {A B : O} (f : G.Cell A B) h : s.vcomp (s.id (G.src f)) f h = f :=
  s.fit_unitality_source f _ _

theorem vcomp_id {A B : O} (f : G.Cell A B) h : s.vcomp f (s.id (G.tgt f)) h = f :=
  (s.inside_congr rfl rfl rfl (by simp) rfl).trans
    (s.fit_unitality_target f (P.id A) (G.tgt f) (P.id B) (by simp) (s.src_id _))

/-- The law `fit_identity` of the Python follows from `fit_whisker` and
`fit_unitality`. -/
theorem fit_identity {A B C : O} (u : P.Hom A B) (v : P.Hom B C) h1 h2 :
    s.right (s.id u) (s.id v) u (P.id B) v h1 h2 = s.id (u ≫ v) := by
  have e := s.fit_whisker (s.id u) v (by simp) (by simp) (by simp) rfl
  refine (s.right_congr rfl rfl (by simp) rfl rfl).trans (e.trans ?_)
  exact (s.inside_congr (by simp) rfl rfl (by simp) rfl).trans
    (s.fit_unitality_target (s.id (u ≫ v)) (P.id A) u v (by simp) (s.src_id _))

/-- A cell sticking out on the right is a whiskered vertical composite. -/
theorem right_eq {A B C D : O} (f : G.Cell A C) (g : G.Cell B D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg :
    s.right f g u m v hf hg
      = s.vcomp (s.W (P.id A) f v) (s.W u g (P.id D)) (by simp [hf, hg]) := by
  have e1 := s.fit_right f g u m v hf hg (by simp [hf]) (by simp) (by simp) (by simp [hg])
  have e2 := s.fit_whisker f v (by simp) (by simp) (by simp) rfl
  refine e1.trans ((s.inside_eq _ _ _ _ _ _ _).trans (s.vcomp_congr ?_ ?_))
  · exact (s.right_congr rfl rfl hf.symm rfl rfl).trans
      (e2.trans (s.inside_congr (by simp) rfl rfl rfl rfl))
  · exact s.W_congr rfl rfl rfl

/-- A cell fitted in an identity on the left is a whiskered cell. -/
theorem right_id_eq {A B D : O} (u : P.Hom A B) (f : G.Cell B D) h1 h2 :
    s.right (s.id u) f u (P.id B) (G.src f) h1 h2 = s.W u f (P.id D) := by
  have e1 := s.fit_right (s.id u) f u (P.id B) (G.src f) h1 h2 (by simp) (by simp)
    (by simp) (by simp)
  have e2 := s.fit_identity u (G.src f) (by simp) (by simp)
  exact e1.trans (s.inside_congr ((s.right_congr rfl rfl (by simp) rfl rfl).trans
    (e2.trans (congrArg s.id (by simp : u ≫ G.src f = u ≫ G.src f ≫ P.id D))))
    rfl rfl (by simp) rfl)

theorem left_eq {A B C D : O} (f : G.Cell B D) (g : G.Cell A C)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg :
    s.left f g u m v hf hg
      = s.vcomp (s.W u f (P.id D)) (s.W (P.id A) g v) (by simp [hf, hg]) := by
  have e1 := s.fit_left f g u m v hf hg (by simp) (by simp) (by simp [hf]) (by simp [hg])
  refine e1.trans ((s.inside_eq _ _ _ _ _ _ _).trans (s.vcomp_congr ?_ rfl))
  exact s.right_id_eq u f _ _

theorem both_eq {A B C D : O} (f : G.Cell B C) (g : G.Cell A D)
    (u : P.Hom A B) (m : P.Hom B C) (v : P.Hom C D) hf hg :
    s.both f g u m v hf hg = s.vcomp (s.W u f v) g (by simp [hf, hg]) := by
  have e1 := s.fit_both f g u m v hf hg (by simp) (by simp) (by simp [hf]) (by simp [hg])
  have e2 := s.fit_whisker f v (by simp) (by simp) (by simp) rfl
  refine e1.trans ((s.left_eq _ _ _ _ _ _ _).trans (s.vcomp_congr ?_ (s.W_one g)))
  refine (s.W_congr rfl (e2.trans (s.inside_congr
    (congrArg s.id (by simp : G.src f ≫ v = P.id B ≫ G.src f ≫ v)) rfl rfl rfl rfl :
      _ = s.W (P.id B) f v)) rfl).trans ?_
  exact (s.W_W _ _ _ _ _).trans (s.W_congr (by simp) rfl (by simp))

theorem W_idc {A B C D : O} (u : P.Hom A B) (S : P.Hom B C) (v : P.Hom C D) :
    s.W u (s.id S) v = s.id (u ≫ S ≫ v) :=
  (s.inside_congr (congrArg s.id (by simp)) rfl rfl (s.src_id S) rfl).trans
    (s.fit_unitality_target _ u S v (by simp) (s.src_id S))

/-- The whiskered cells commute past each other. -/
theorem W_exchange {A B C : O} (f : G.Cell A B) (g : G.Cell B C) h1 h2 :
    s.vcomp (s.W (G.src f) g (P.id C)) (s.W (P.id A) f (G.tgt g)) h1
      = s.vcomp (s.W (P.id A) f (G.src g)) (s.W (G.tgt f) g (P.id C)) h2 := by
  have e := s.fit_exchange (s.id (G.src f ≫ G.src g)) f g (P.id A) (G.src f) (P.id B)
    (G.src g) (P.id C) (by simp) rfl (by simp) rfl (by simp) (by simp)
  refine (s.inside_eq (s.W (G.src f) g (P.id C)) f (P.id A) (G.src f) (G.tgt g)
    (by simp) rfl).symm.trans (Eq.trans ?_ (e.symm.trans (Eq.trans ?_
      (s.inside_eq (s.W (P.id A) f (G.src g)) g (G.tgt f) (G.src g) (P.id C) (by simp) rfl))))
  · exact s.inside_congr (s.inside_congr (congrArg s.id (by simp)) rfl (by simp) rfl rfl)
      rfl rfl rfl (by simp)
  · exact s.inside_congr (s.inside_congr (congrArg s.id (by simp)) rfl rfl rfl (by simp))
      rfl (by simp) rfl rfl

theorem id_vcomp' {A B : O} (f : G.Cell A B) (S : P.Hom A B) (e : G.src f = S) :
    s.vcomp (s.id S) f (by simp [e]) = f := by
  subst e; exact s.id_vcomp f _

theorem vcomp_id' {A B : O} (f : G.Cell A B) (S : P.Hom A B) (e : G.tgt f = S) :
    s.vcomp f (s.id S) (by simp [e]) = f := by
  subst e; exact s.vcomp_id f _

/-- Two whiskered cells side by side commute, the form of the interchange law
that a diagram uses for two consecutive layers. -/
theorem W_swap {A X Y X' Y' B : O} (u : P.Hom A X) (f : G.Cell X Y) (w : P.Hom Y X')
    (g : G.Cell X' Y') (v : P.Hom Y' B) h1 h2 :
    s.vcomp (s.W u f (w ≫ G.src g ≫ v)) (s.W (u ≫ G.tgt f ≫ w) g v) h1
      = s.vcomp (s.W (u ≫ G.src f ≫ w) g v) (s.W u f (w ≫ G.tgt g ≫ v)) h2 := by
  have e := s.fit_exchange (s.id (u ≫ G.src f ≫ w ≫ G.src g ≫ v)) f g u (G.src f) w
    (G.src g) v (by simp) rfl (by simp) rfl (by simp) (by simp)
  refine (s.inside_eq _ g _ _ _ (by simp) rfl).symm.trans (Eq.trans ?_ (e.trans (Eq.trans ?_
      (s.inside_eq _ f _ _ _ (by simp) rfl))))
  · exact s.inside_congr (s.inside_congr (congrArg s.id (by simp)) rfl rfl rfl rfl)
      rfl rfl rfl rfl
  · exact s.inside_congr (s.inside_congr (congrArg s.id (by simp)) rfl rfl rfl rfl)
      rfl rfl rfl rfl

end Staircase

namespace TwoCategory

variable {G : Cells.{u, v, w} P} (t : TwoCategory G)

@[simp] theorem src_id' {A B : O} (S : P.Hom A B) : G.src (t.id S) = S := t.src_id S
@[simp] theorem tgt_id' {A B : O} (S : P.Hom A B) : G.tgt (t.id S) = S := t.tgt_id S
@[simp] theorem src_vcomp' {A B : O} (f g : G.Cell A B) h :
    G.src (t.vcomp f g h) = G.src f := t.src_vcomp f g h
@[simp] theorem tgt_vcomp' {A B : O} (f g : G.Cell A B) h :
    G.tgt (t.vcomp f g h) = G.tgt g := t.tgt_vcomp f g h
@[simp] theorem src_whiskerLeft' {A B C : O} (u : P.Hom A B) (f : G.Cell B C) :
    G.src (t.whiskerLeft u f) = u ≫ G.src f := t.src_whiskerLeft u f
@[simp] theorem tgt_whiskerLeft' {A B C : O} (u : P.Hom A B) (f : G.Cell B C) :
    G.tgt (t.whiskerLeft u f) = u ≫ G.tgt f := t.tgt_whiskerLeft u f
@[simp] theorem src_whiskerRight' {A B C : O} (f : G.Cell A B) (v : P.Hom B C) :
    G.src (t.whiskerRight f v) = G.src f ≫ v := t.src_whiskerRight f v
@[simp] theorem tgt_whiskerRight' {A B C : O} (f : G.Cell A B) (v : P.Hom B C) :
    G.tgt (t.whiskerRight f v) = G.tgt f ≫ v := t.tgt_whiskerRight f v

theorem vcomp_congr {A B : O} {f f' g g' : G.Cell A B} {h h'}
    (ef : f = f') (eg : g = g') : t.vcomp f g h = t.vcomp f' g' h' := by
  subst ef eg; rfl

/-- `g` whiskered by `u` on the left and `v` on the right. -/
def W {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D) : G.Cell A D :=
  t.whiskerLeft u (t.whiskerRight g v)

@[simp] theorem src_W {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D) :
    G.src (t.W u g v) = u ≫ G.src g ≫ v := by simp [W]
@[simp] theorem tgt_W {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D) :
    G.tgt (t.W u g v) = u ≫ G.tgt g ≫ v := by simp [W]

theorem W_congr {A B C D : O} {u u' : P.Hom A B} {g g' : G.Cell B C} {v v' : P.Hom C D}
    (eu : u = u') (eg : g = g') (ev : v = v') : t.W u g v = t.W u' g' v' := by
  subst eu eg ev; rfl

theorem W_one {A B : O} (g : G.Cell A B) : t.W (P.id A) g (P.id B) = g := by
  simp only [W, t.whiskerRight_id, t.id_whiskerLeft]

theorem W_W {A B C D E F : O} (u : P.Hom A B) (u' : P.Hom B C) (g : G.Cell C D)
    (v' : P.Hom D E) (v : P.Hom E F) :
    t.W u (t.W u' g v') v = t.W (u ≫ u') g (v' ≫ v) := by
  simp only [W, t.whisker_assoc, t.comp_whiskerLeft, t.whiskerRight_comp]

theorem W_idc {A B C D : O} (u : P.Hom A B) (S : P.Hom B C) (v : P.Hom C D) :
    t.W u (t.id S) v = t.id (u ≫ S ≫ v) := by
  simp only [W, t.id_whiskerRight, t.whiskerLeft_id]

theorem W_vcomp {A B C D : O} (u : P.Hom A B) (f g : G.Cell B C) (v : P.Hom C D) h h' :
    t.W u (t.vcomp f g h) v = t.vcomp (t.W u f v) (t.W u g v) h' := by
  simp only [W]
  rw [t.vcomp_whiskerRight f g h v (by simp [h]),
    t.whiskerLeft_vcomp u _ _ (by simp [h]) (by simp [h])]

theorem vcomp_id' {A B : O} (f : G.Cell A B) (S : P.Hom A B) (e : G.tgt f = S) :
    t.vcomp f (t.id S) (by simp [e]) = f := by
  subst e; exact t.vcomp_id f _

theorem id_vcomp' {A B : O} (f : G.Cell A B) (S : P.Hom A B) (e : G.src f = S) :
    t.vcomp (t.id S) f (by simp [e]) = f := by
  subst e; exact t.id_vcomp f _

theorem W_exchange {A B C : O} (f : G.Cell A B) (g : G.Cell B C) h1 h2 :
    t.vcomp (t.W (P.id A) f (G.src g)) (t.W (G.tgt f) g (P.id C)) h1
      = t.vcomp (t.W (G.src f) g (P.id C)) (t.W (P.id A) f (G.tgt g)) h2 := by
  simp only [W, t.whiskerRight_id, t.id_whiskerLeft]
  exact (t.whisker_exchange f g _ _).symm

end TwoCategory

/-- The 2-category of a staircase category: the vertical composite is the fit
along a whole staircase, and whiskering is fitting inside an identity. -/
def Staircase.toTwo {G : Cells.{u, v, w} P} (s : Staircase G) : TwoCategory G where
  id := s.id
  vcomp := s.vcomp
  whiskerLeft u f := s.W u f (P.id _)
  whiskerRight f v := s.W (P.id _) f v
  src_id := s.src_id
  tgt_id := s.tgt_id
  src_vcomp := by simp
  tgt_vcomp := by simp
  src_whiskerLeft := by simp
  tgt_whiskerLeft := by simp
  src_whiskerRight := by simp
  tgt_whiskerRight := by simp
  id_vcomp := s.id_vcomp
  vcomp_id := s.vcomp_id
  vcomp_assoc := s.vcomp_assoc
  whiskerLeft_id u S := (s.W_idc u S _).trans (congrArg s.id (by simp))
  whiskerLeft_vcomp u f g h h' := s.W_vcomp u f g _ h h'
  id_whiskerLeft f := s.W_one f
  comp_whiskerLeft u u' f := (s.W_congr rfl rfl (by simp)).trans (s.W_W u u' f _ _).symm
  id_whiskerRight S v := (s.W_idc _ S v).trans (congrArg s.id (by simp))
  vcomp_whiskerRight f g h v h' := s.W_vcomp _ f g v h h'
  whiskerRight_id f := s.W_one f
  whiskerRight_comp f v v' := (s.W_congr (by simp) rfl rfl).trans (s.W_W _ _ f v v').symm
  whisker_assoc u f v :=
    (s.W_W _ u f _ v).trans ((s.W_congr (by simp) rfl (by simp)).trans (s.W_W u _ f v _).symm)
  whisker_exchange f g h1 h2 := s.W_exchange f g h1 h2

namespace TwoCategory

variable {G : Cells.{u, v, w} P} (t : TwoCategory G)

/-- The staircase category of a 2-category: a fit whiskers each cell by the
steps where the other sticks out, then composes them vertically. -/
def ofTwo : Staircase G where
  id := t.id
  inside f g u _ v hf hg := t.vcomp f (t.W u g v) (by simp [hf, hg])
  right f g u _ v hf hg := t.vcomp (t.W (P.id _) f v) (t.W u g (P.id _)) (by simp [hf, hg])
  left f g u _ v hf hg := t.vcomp (t.W u f (P.id _)) (t.W (P.id _) g v) (by simp [hf, hg])
  both f g u _ v hf hg := t.vcomp (t.W u f v) g (by simp [hf, hg])
  src_id := t.src_id
  tgt_id := t.tgt_id
  src_inside := by simp
  tgt_inside := by simp
  src_right := by simp
  tgt_right := by simp
  src_left := by simp
  tgt_left := by simp
  src_both := by simp
  tgt_both := by simp
  fit_unitality_target f u m v hf _ :=
    (t.vcomp_congr rfl (t.W_idc u m v)).trans (t.vcomp_id' f _ hf)
  fit_unitality_source f _ _ := (t.vcomp_congr rfl (t.W_one f)).trans (t.id_vcomp' f _ rfl)
  fit_associativity f g h u m v p n q hf hg hg' hh h1 h2 := by
    refine (t.vcomp_assoc _ _ _ _ _ (by simp [hg', hh]) (by simp [hf, hg])).trans
      (t.vcomp_congr rfl ?_)
    exact ((t.W_vcomp u g _ v _ (by simp [hg', hh])).trans
      (t.vcomp_congr rfl (t.W_W u p h q v))).symm
  fit_exchange f g h u m v n w h1 hg h2 hh h3 h4 := by
    refine (t.vcomp_assoc _ _ _ _ _ (by simp [hh]) (by simp [h1, hg])).trans
      (Eq.trans (t.vcomp_congr rfl ?_)
        (t.vcomp_assoc _ _ _ _ _ (by simp [hg]) (by simp [h3, hh])).symm)
    have e := t.W_exchange (t.W (P.id _) g v) h (by simp) (by simp)
    have e' := congrArg (fun x => t.W u x w) e
    rw [t.W_vcomp _ _ _ _ _ (by simp [hh]), t.W_vcomp _ _ _ _ _ (by simp)] at e'
    refine Eq.trans (t.vcomp_congr ?_ ?_) (e'.trans (t.vcomp_congr ?_ ?_))
    · rw [t.W_W, t.W_W]; exact t.W_congr (by simp) rfl (by simp [hh])
    · rw [t.W_W]; exact t.W_congr (by simp) rfl (by simp)
    · rw [t.W_W]; exact t.W_congr (by simp [hg]) rfl (by simp)
    · rw [t.W_W, t.W_W]; exact t.W_congr (by simp) rfl (by simp)
  fit_whisker f v _ _ _ _ :=
    ((t.vcomp_congr rfl (t.W_idc _ v _)).trans (t.vcomp_id' _ _ (by simp))).trans
      (t.id_vcomp' _ _ (by simp)).symm
  fit_right f g u m v hf _ _ _ _ _ :=
    t.vcomp_congr ((t.vcomp_congr rfl (t.W_idc _ v _)).trans
      (t.vcomp_id' _ _ (by simp [hf]))).symm rfl
  fit_left f g u m v _ _ _ _ _ _ :=
    t.vcomp_congr ((t.vcomp_congr (t.W_idc _ u _) rfl).trans
      (t.id_vcomp' _ _ (by simp))).symm rfl
  fit_both f g u m v _ _ _ _ _ _ := by
    have hX : t.vcomp (t.W (P.id _) f v) (t.W (G.tgt f) (t.id v) (P.id _)) (by simp)
        = t.W (P.id _) f v := (t.vcomp_congr rfl (t.W_idc (G.tgt f) v (P.id _))).trans
      (t.vcomp_id' (t.W (P.id _) f v) _ (by simp))
    refine t.vcomp_congr ?_ (t.W_one g).symm
    exact ((t.W_congr (by simp) rfl (by simp)).trans (t.W_W u (P.id _) f v (P.id _)).symm).trans
      (t.W_congr rfl hX.symm rfl)

end TwoCategory

/-- A 2-category is the 2-category of its staircase category. -/
theorem TwoCategory.toTwo_ofTwo {G : Cells.{u, v, w} P} (t : TwoCategory G) :
    t.ofTwo.toTwo = t := by
  have hv : ∀ {A B : O} (f g : G.Cell A B) h, t.ofTwo.toTwo.vcomp f g h = t.vcomp f g h :=
    fun f g _ => t.vcomp_congr rfl (t.W_one g)
  have hl : ∀ {A B C : O} (u : P.Hom A B) (f : G.Cell B C),
      t.ofTwo.toTwo.whiskerLeft u f = t.whiskerLeft u f := fun u f =>
    (t.id_vcomp' _ _ (by simp)).trans
      (by simp only [TwoCategory.W, t.whiskerRight_id])
  have hr : ∀ {A B C : O} (f : G.Cell A B) (v : P.Hom B C),
      t.ofTwo.toTwo.whiskerRight f v = t.whiskerRight f v := fun f v =>
    (t.id_vcomp' _ _ (by simp)).trans
      (by simp only [TwoCategory.W, t.id_whiskerLeft])
  cases t with
  | mk id vcomp wl wr =>
    simp only [Staircase.toTwo, TwoCategory.ofTwo] at hv hl hr ⊢
    congr
    · funext A B f g h; exact hv f g h
    · funext A B C u f; exact hl u f
    · funext A B C f v; exact hr f v

/-- A staircase category is the staircase category of its 2-category. -/
theorem Staircase.ofTwo_toTwo {G : Cells.{u, v, w} P} (s : Staircase G) :
    s.toTwo.ofTwo = s := by
  have hW : ∀ {A B C D : O} (u : P.Hom A B) (g : G.Cell B C) (v : P.Hom C D),
      s.toTwo.W u g v = s.W u g v := fun u g v =>
    (s.W_W u _ g v _).trans (s.W_congr (by simp) rfl (by simp))
  have hi : ∀ {A B C D : O} (f : G.Cell A D) (g : G.Cell B C) u m v hf hg,
      s.toTwo.ofTwo.inside f g u m v hf hg = s.inside f g u m v hf hg :=
    fun f g u m v hf hg => by
      dsimp only [TwoCategory.ofTwo, Staircase.toTwo]; exact (s.vcomp_congr rfl (hW u g v)).trans (s.inside_eq f g u m v hf hg).symm
  have hr : ∀ {A B C D : O} (f : G.Cell A C) (g : G.Cell B D) u m v hf hg,
      s.toTwo.ofTwo.right f g u m v hf hg = s.right f g u m v hf hg :=
    fun f g u m v hf hg => by
      dsimp only [TwoCategory.ofTwo, Staircase.toTwo]; exact (s.vcomp_congr (hW _ f v) (hW u g _)).trans (s.right_eq f g u m v hf hg).symm
  have hl : ∀ {A B C D : O} (f : G.Cell B D) (g : G.Cell A C) u m v hf hg,
      s.toTwo.ofTwo.left f g u m v hf hg = s.left f g u m v hf hg :=
    fun f g u m v hf hg => by
      dsimp only [TwoCategory.ofTwo, Staircase.toTwo]; exact (s.vcomp_congr (hW u f _) (hW _ g v)).trans (s.left_eq f g u m v hf hg).symm
  have hb : ∀ {A B C D : O} (f : G.Cell B C) (g : G.Cell A D) u m v hf hg,
      s.toTwo.ofTwo.both f g u m v hf hg = s.both f g u m v hf hg :=
    fun f g u m v hf hg => by
      dsimp only [TwoCategory.ofTwo, Staircase.toTwo]; exact (s.vcomp_congr (hW u f v) rfl).trans (s.both_eq f g u m v hf hg).symm
  obtain ⟨⟨id, inside, right, left, both⟩, _⟩ := s
  · simp only [Staircase.toTwo, TwoCategory.ofTwo] at hi hr hl hb ⊢
    congr
    · funext A B C D f g u m v hf hg; exact hi f g u m v hf hg
    · funext A B C D f g u m v hf hg; exact hr f g u m v hf hg
    · funext A B C D f g u m v hf hg; exact hl f g u m v hf hg
    · funext A B C D f g u m v hf hg; exact hb f g u m v hf hg

/-! ## `fit_whisker` is not redundant

One object and one wire: a staircase is its length, a cell its source, its
target and a counter. Every fit adds the counters, but a fit that sticks out
on the right of a cell with different source and target adds one more. All
the laws but `fit_whisker` hold, `fit_identity` included, and `fit_whisker`
fails on a cell from `0` to `1` whiskered by one wire. -/

namespace Counterexample

/-- One object, staircases its lengths. -/
def wire : Cat.{0, 0} Unit where
  Hom _ _ := Nat
  id _ := 0
  comp f g := f + g
  id_comp := Nat.zero_add
  comp_id := Nat.add_zero
  assoc := Nat.add_assoc

/-- A cell is a source, a target and a counter. -/
def cells : Cells.{0, 0, 0} wire where
  Cell _ _ := Nat × Nat × Nat
  src c := c.1
  tgt c := c.2.1

/-- One more when a cell with different source and target sticks out. -/
def extra (f : Nat × Nat × Nat) (v : Nat) : Nat := if f.1 ≠ f.2.1 ∧ v ≠ 0 then 1 else 0

def id (S : Nat) : Nat × Nat × Nat := (S, S, 0)
def inside (f g : Nat × Nat × Nat) (u _m v : Nat) : Nat × Nat × Nat :=
  (f.1, u + g.2.1 + v, f.2.2 + g.2.2)
def right (f g : Nat × Nat × Nat) (u _m v : Nat) : Nat × Nat × Nat :=
  (f.1 + v, u + g.2.1, f.2.2 + g.2.2 + extra f v)
def left (f g : Nat × Nat × Nat) (u _m v : Nat) : Nat × Nat × Nat :=
  (u + f.1, g.2.1 + v, f.2.2 + g.2.2)
def both (f g : Nat × Nat × Nat) (u _m v : Nat) : Nat × Nat × Nat :=
  (u + f.1 + v, g.2.1, f.2.2 + g.2.2 + extra f v)

theorem fit_unitality_target (f : Nat × Nat × Nat) (u m v : Nat) (hf : f.2.1 = u + (m + v)) :
    inside f (id m) u m v = f := by
  obtain ⟨a, b, c⟩ := f; simp only [inside, id] at *; ext <;> simp <;> omega

theorem fit_unitality_source (f : Nat × Nat × Nat) : inside (id f.1) f 0 f.1 0 = f := by
  obtain ⟨a, b, c⟩ := f; simp [inside, id]

theorem fit_associativity (f g h : Nat × Nat × Nat) (u m v p n q : Nat) :
    inside (inside f g u m v) h (u + p) n (q + v) = inside f (inside g h p n q) u m v := by
  simp only [inside]; ext <;> simp <;> omega

theorem fit_exchange (f g h : Nat × Nat × Nat) (u m v n w : Nat) :
    inside (inside f g u m (v + (n + w))) h (u + (g.2.1 + v)) n w
      = inside (inside f h (u + (m + v)) n w) g u m (v + (h.2.1 + w)) := by
  simp only [inside]; ext <;> simp <;> omega

theorem fit_right (f g : Nat × Nat × Nat) (u m v : Nat) :
    right f g u m v = inside (right f (id v) (u + m) 0 v) g u (m + v) 0 := by
  simp only [right, inside, id]; ext <;> simp <;> omega

theorem fit_left (f g : Nat × Nat × Nat) (u m v : Nat) :
    left f g u m v = inside (right (id u) f u 0 f.1) g 0 (u + m) v := by
  simp only [left, inside, right, id, extra]; ext <;> simp <;> omega

theorem fit_both (f g : Nat × Nat × Nat) (u m v : Nat) :
    both f g u m v = left (right f (id v) f.2.1 0 v) g u (m + v) 0 := by
  simp only [both, left, right, id]; ext <;> simp <;> omega

theorem fit_identity (u v : Nat) : right (id u) (id v) u 0 v = id (u + v) := by
  simp [right, id, extra]

theorem not_fit_whisker :
    right (0, 1, 0) (id 1) 1 0 1 ≠ inside (id (0 + 1)) (0, 1, 0) 0 0 1 := by
  decide

/-- The model satisfies every law but `fit_whisker`. -/
def pre : PreStaircase cells where
  id := id
  inside f g u m v _ _ := inside f g u m v
  right f g u m v _ _ := right f g u m v
  left f g u m v _ _ := left f g u m v
  both f g u m v _ _ := both f g u m v
  src_id _ := rfl
  tgt_id _ := rfl
  src_inside _ _ _ _ _ _ _ := rfl
  tgt_inside _ g u _ v _ _ := Nat.add_assoc u g.2.1 v
  src_right _ _ _ _ _ _ _ := rfl
  tgt_right _ _ _ _ _ _ _ := rfl
  src_left _ _ _ _ _ _ _ := rfl
  tgt_left _ _ _ _ _ _ _ := rfl
  src_both f _ u _ v _ _ := (Nat.add_assoc u f.1 v)
  tgt_both _ _ _ _ _ _ _ := rfl
  fit_unitality_target f u m v hf _ := fit_unitality_target f u m v hf
  fit_unitality_source f _ _ := fit_unitality_source f
  fit_associativity f g h u m v p n q _ _ _ _ _ _ := fit_associativity f g h u m v p n q
  fit_exchange f g h u m v n w _ _ _ _ _ _ := fit_exchange f g h u m v n w
  fit_right f g u m v _ _ _ _ _ _ := fit_right f g u m v
  fit_left f g u m v _ _ _ _ _ _ := fit_left f g u m v
  fit_both f g u m v _ _ _ _ _ _ := fit_both f g u m v

/-- `fit_whisker` fails in the model. -/
theorem pre_not_whisker : ¬ pre.WhiskerLaw := fun h =>
  not_fit_whisker (@h () () () (0, 1, 0) (1 : Nat) (by rfl) (by rfl) (by rfl)
    (by rfl))

end Counterexample

end DisCoLean.Double
