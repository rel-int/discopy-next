import DisCoLean.Double.Monoidal

/-!
# The double category of squares of a staircase category

A strict double category `DoubleCat`, i.e. `discopy.abc.DoubleCategory`, has
objects, a category `V` of arrows, a category `H` of proarrows and squares,
each with arrows `dom` above and `cod` below and proarrows `left` and `right`:

    A --- dom --> B
    ^             ^
    left    f     right
    |             |
    C --- cod --> D

The squares are graded by their four corners, as the cells of `Staircase`
are by their two ends, so that every law is an equation between squares of
the same type. `comp` is the Python `then`, i.e. `>>`, and `tensor` is `@`.
The law `corners` of the Python holds by typing.

`StaircaseCat.dbl` is the forgetful functor `U_dbl`: it keeps `V` and `H`,
and a square with sides `X`, `Y`, `L`, `R` is a cell from `L ≫ X` to `Y ≫ R`.
`dbl_comp` and `dbl_tensor` say how it composes: `f >> g` is `f` whiskered by
the left of `g` then `g` whiskered by the right of `f`, and `f @ g` is `f`
whiskered by the top of `g` then `g` whiskered by the bottom of `f`.
-/

namespace DisCoLean.Double

universe u

/-- A strict double category, with the laws of `abc.DoubleCategory`. -/
structure DoubleCat where
  Ob : Type u
  V : Cat.{u, u} Ob
  H : Cat.{u, u} Ob
  Sq : Ob → Ob → Ob → Ob → Type u
  dom : ∀ {A B C D : Ob}, Sq A B C D → V.Hom A B
  cod : ∀ {A B C D : Ob}, Sq A B C D → V.Hom C D
  left : ∀ {A B C D : Ob}, Sq A B C D → H.Hom C A
  right : ∀ {A B C D : Ob}, Sq A B C D → H.Hom D B
  id : ∀ {A B : Ob}, V.Hom A B → Sq A B A B
  unit : ∀ {A B : Ob}, H.Hom A B → Sq B B A A
  comp : ∀ {A B C D E F : Ob} (f : Sq A B C D) (g : Sq C D E F), cod f = dom g → Sq A B E F
  tensor : ∀ {A B C D E F : Ob} (f : Sq A B D E) (g : Sq B C E F), right f = left g →
    Sq A C D F
  dom_id : ∀ {A B : Ob} (X : V.Hom A B), dom (id X) = X
  cod_id : ∀ {A B : Ob} (X : V.Hom A B), cod (id X) = X
  left_id : ∀ {A B : Ob} (X : V.Hom A B), left (id X) = H.id A
  right_id : ∀ {A B : Ob} (X : V.Hom A B), right (id X) = H.id B
  dom_unit : ∀ {A B : Ob} (L : H.Hom A B), dom (unit L) = V.id B
  cod_unit : ∀ {A B : Ob} (L : H.Hom A B), cod (unit L) = V.id A
  left_unit : ∀ {A B : Ob} (L : H.Hom A B), left (unit L) = L
  right_unit : ∀ {A B : Ob} (L : H.Hom A B), right (unit L) = L
  dom_comp : ∀ {A B C D E F : Ob} (f : Sq A B C D) (g : Sq C D E F) h,
    dom (comp f g h) = dom f
  cod_comp : ∀ {A B C D E F : Ob} (f : Sq A B C D) (g : Sq C D E F) h,
    cod (comp f g h) = cod g
  left_comp : ∀ {A B C D E F : Ob} (f : Sq A B C D) (g : Sq C D E F) h,
    left (comp f g h) = left g ≫ left f
  right_comp : ∀ {A B C D E F : Ob} (f : Sq A B C D) (g : Sq C D E F) h,
    right (comp f g h) = right g ≫ right f
  dom_tensor : ∀ {A B C D E F : Ob} (f : Sq A B D E) (g : Sq B C E F) h,
    dom (tensor f g h) = dom f ≫ dom g
  cod_tensor : ∀ {A B C D E F : Ob} (f : Sq A B D E) (g : Sq B C E F) h,
    cod (tensor f g h) = cod f ≫ cod g
  left_tensor : ∀ {A B C D E F : Ob} (f : Sq A B D E) (g : Sq B C E F) h,
    left (tensor f g h) = left f
  right_tensor : ∀ {A B C D E F : Ob} (f : Sq A B D E) (g : Sq B C E F) h,
    right (tensor f g h) = right g
  id_comp : ∀ {A B C D : Ob} (f : Sq A B C D) h, comp (id (dom f)) f h = f
  comp_id : ∀ {A B C D : Ob} (f : Sq A B C D) h, comp f (id (cod f)) h = f
  comp_assoc : ∀ {A B C D E F G K : Ob} (f : Sq A B C D) (g : Sq C D E F) (k : Sq E F G K)
    h1 h2 h3 h4, comp (comp f g h1) k h2 = comp f (comp g k h3) h4
  unit_tensor : ∀ {A B C D : Ob} (f : Sq A B C D) h, tensor (unit (left f)) f h = f
  tensor_unit : ∀ {A B C D : Ob} (f : Sq A B C D) h, tensor f (unit (right f)) h = f
  tensor_assoc : ∀ {A B C D E F G K : Ob} (f : Sq A B E F) (g : Sq B C F G) (k : Sq C D G K)
    h1 h2 h3 h4, tensor (tensor f g h1) k h2 = tensor f (tensor g k h3) h4
  /-- A 2×2 grid read by rows or by columns. -/
  interchanging : ∀ {A B C D E F G K I : Ob} (f : Sq A B D E) (g : Sq B C E F)
    (h : Sq D E G K) (k : Sq E F K I) h1 h2 h3 h4 h5 h6,
    comp (tensor f g h1) (tensor h k h2) h3 = tensor (comp f h h4) (comp g k h5) h6
  tensor_unitality : ∀ {A B C : Ob} (X : V.Hom A B) (Y : V.Hom B C) h,
    tensor (id X) (id Y) h = id (X ≫ Y)
  unit_composition : ∀ {A B C : Ob} (L : H.Hom A B) (M : H.Hom B C) h,
    comp (unit M) (unit L) h = unit (L ≫ M)
  unit_identity : ∀ (A : Ob), id (V.id A) = unit (H.id A)

namespace DoubleCat

/-- A strict double functor. -/
structure Hom (D E : DoubleCat.{u}) where
  ob : D.Ob → E.Ob
  V : Cat.Functor D.V E.V ob
  H : Cat.Functor D.H E.H ob
  sq : ∀ {A B C C' : D.Ob}, D.Sq A B C C' → E.Sq (ob A) (ob B) (ob C) (ob C')
  dom_sq : ∀ {A B C C' : D.Ob} (f : D.Sq A B C C'), E.dom (sq f) = V.map (D.dom f)
  cod_sq : ∀ {A B C C' : D.Ob} (f : D.Sq A B C C'), E.cod (sq f) = V.map (D.cod f)
  left_sq : ∀ {A B C C' : D.Ob} (f : D.Sq A B C C'), E.left (sq f) = H.map (D.left f)
  right_sq : ∀ {A B C C' : D.Ob} (f : D.Sq A B C C'), E.right (sq f) = H.map (D.right f)
  sq_id : ∀ {A B : D.Ob} (X : D.V.Hom A B), sq (D.id X) = E.id (V.map X)
  sq_unit : ∀ {A B : D.Ob} (L : D.H.Hom A B), sq (D.unit L) = E.unit (H.map L)
  sq_comp : ∀ {A B C C' F F' : D.Ob} (f : D.Sq A B C C') (g : D.Sq C C' F F') h h',
    sq (D.comp f g h) = E.comp (sq f) (sq g) h'
  sq_tensor : ∀ {A B C C' F F' : D.Ob} (f : D.Sq A B C' F) (g : D.Sq B C F F') h h',
    sq (D.tensor f g h) = E.tensor (sq f) (sq g) h'

end DoubleCat

namespace Staircase

variable {O : Type u} {P : Cat.{u, u} O} {G : Cells.{u, u, u} P} (s : Staircase G)

/-- Two cells in the middle of a composite of four can be replaced by two
others with the same composite. -/
theorem vc_mid {A B : O} (a b c d b' c' : G.Cell A B) (hab : G.tgt a = G.src b)
    (hbc : G.tgt b = G.src c) (hcd : G.tgt c = G.src d) (hab' : G.tgt a = G.src b')
    (hbc' : G.tgt b' = G.src c') (hcd' : G.tgt c' = G.src d) (e : s.vc b c = s.vc b' c') :
    s.vc (s.vc a b) (s.vc c d) = s.vc (s.vc a b') (s.vc c' d) := by
  rw [s.vc_assoc a b _ hab (by rw [s.src_vc _ _ hcd]; exact hbc), ← s.vc_assoc b c d hbc hcd, e,
    s.vc_assoc b' c' d hbc' hcd', ← s.vc_assoc a b' _ hab' (by rw [s.src_vc _ _ hcd']; exact hbc')]

end Staircase

namespace StaircaseCat

variable (C : StaircaseCat.{u})

/-- A square of a staircase category: a cell from `L ≫ X` to `Y ≫ R`. -/
structure Square (A B C' D : C.Ob) where
  X : C.V.Hom A B
  Y : C.V.Hom C' D
  L : C.H.Hom C' A
  R : C.H.Hom D B
  cell : C.G.Cell C' B
  src_cell : C.G.src cell = C.iH.map L ≫ C.iV.map X
  tgt_cell : C.G.tgt cell = C.iV.map Y ≫ C.iH.map R

variable {C}

theorem Square.ext' {A B C' D : C.Ob} {f g : C.Square A B C' D} (eX : f.X = g.X)
    (eY : f.Y = g.Y) (eL : f.L = g.L) (eR : f.R = g.R) (ec : f.cell = g.cell) : f = g := by
  cases f; cases g; simp only at eX eY eL eR ec; subst eX eY eL eR ec; rfl

/-- The cells of `f >> g`, the composite in `dbl`. -/
noncomputable def sqComp {A B C' D E F : C.Ob} (f : C.Square A B C' D) (g : C.Square C' D E F) :
    C.G.Cell E B :=
  C.S.vc (C.S.W (C.iH.map g.L) f.cell (C.P.id B)) (C.S.W (C.P.id E) g.cell (C.iH.map f.R))

/-- The cells of `f @ g`, the tensor in `dbl`. -/
noncomputable def sqTensor {A B C' D E F : C.Ob} (f : C.Square A B D E) (g : C.Square B C' E F) :
    C.G.Cell D C' :=
  C.S.vc (C.S.W (C.P.id D) f.cell (C.iV.map g.X)) (C.S.W (C.iV.map f.Y) g.cell (C.P.id C'))

theorem sqComp_ok {A B C' D E F : C.Ob} (f : C.Square A B C' D) (g : C.Square C' D E F)
    (h : f.Y = g.X) :
    C.G.tgt (C.S.W (C.iH.map g.L) f.cell (C.P.id B))
      = C.G.src (C.S.W (C.P.id E) g.cell (C.iH.map f.R)) := by
  simp [f.tgt_cell, g.src_cell, h]

theorem sqTensor_ok {A B C' D E F : C.Ob} (f : C.Square A B D E) (g : C.Square B C' E F)
    (h : f.R = g.L) :
    C.G.tgt (C.S.W (C.P.id D) f.cell (C.iV.map g.X))
      = C.G.src (C.S.W (C.iV.map f.Y) g.cell (C.P.id C')) := by
  simp [f.tgt_cell, g.src_cell, h]

namespace Square

/-- The identity square on an arrow. -/
def id {A B : C.Ob} (X : C.V.Hom A B) : C.Square A B A B :=
  ⟨X, X, C.H.id _, C.H.id _, C.S.id (C.iV.map X),
    by simp [C.iH.map_id], by simp [C.iH.map_id]⟩

/-- The identity square on a proarrow. -/
def unit {A B : C.Ob} (L : C.H.Hom A B) : C.Square B B A A :=
  ⟨C.V.id _, C.V.id _, L, L, C.S.id (C.iH.map L),
    by simp [C.iV.map_id], by simp [C.iV.map_id]⟩

/-- `f >> g`. -/
noncomputable def comp {A B C' D E F : C.Ob} (f : C.Square A B C' D) (g : C.Square C' D E F)
    (h : f.Y = g.X) : C.Square A B E F :=
  ⟨f.X, g.Y, g.L ≫ f.L, g.R ≫ f.R, sqComp f g,
    by rw [sqComp, C.S.src_vc _ _ (sqComp_ok f g h)]; simp [f.src_cell, C.iH.map_comp],
    by rw [sqComp, C.S.tgt_vc _ _ (sqComp_ok f g h)]; simp [g.tgt_cell, C.iH.map_comp]⟩

/-- `f @ g`. -/
noncomputable def tensor {A B C' D E F : C.Ob} (f : C.Square A B D E) (g : C.Square B C' E F)
    (h : f.R = g.L) : C.Square A C' D F :=
  ⟨f.X ≫ g.X, f.Y ≫ g.Y, f.L, g.R, sqTensor f g,
    by rw [sqTensor, C.S.src_vc _ _ (sqTensor_ok f g h)]; simp [f.src_cell, C.iV.map_comp],
    by rw [sqTensor, C.S.tgt_vc _ _ (sqTensor_ok f g h)]; simp [g.tgt_cell, C.iV.map_comp]⟩

theorem W_ids {A B : C.Ob} (u : C.P.Hom A A) (f : C.G.Cell A B) (v : C.P.Hom B B)
    (hu : u = C.P.id A) (hv : v = C.P.id B) : C.S.W u f v = f := by
  subst hu hv; exact C.S.W_one f

theorem id_comp {A B C' D : C.Ob} (f : C.Square A B C' D) h : comp (id f.X) f h = f := by
  refine Square.ext' rfl rfl (by simp [id, comp]) (by simp [id, comp]) ?_
  show C.S.vc (C.S.W _ (C.S.id _) _) (C.S.W _ f.cell _) = f.cell
  rw [C.S.W_idc, W_ids _ _ _ rfl (by simp [id, C.iH.map_id])]
  exact C.S.id_vc _ _ (by simp [f.src_cell])

theorem comp_id {A B C' D : C.Ob} (f : C.Square A B C' D) h : comp f (id f.Y) h = f := by
  refine Square.ext' rfl rfl (by simp [id, comp]) (by simp [id, comp]) ?_
  show C.S.vc (C.S.W _ f.cell _) (C.S.W _ (C.S.id _) _) = f.cell
  rw [C.S.W_idc, W_ids _ _ _ (by simp [id, C.iH.map_id]) rfl]
  exact C.S.vc_id _ _ (by simp [f.tgt_cell])

theorem unit_tensor {A B C' D : C.Ob} (f : C.Square A B C' D) h :
    tensor (unit f.L) f h = f := by
  refine Square.ext' (by simp [unit, tensor]) (by simp [unit, tensor]) rfl rfl ?_
  show C.S.vc (C.S.W _ (C.S.id _) _) (C.S.W _ f.cell _) = f.cell
  rw [C.S.W_idc, W_ids _ _ _ (by simp [unit, C.iV.map_id]) rfl]
  exact C.S.id_vc _ _ (by simp [f.src_cell])

theorem tensor_unit {A B C' D : C.Ob} (f : C.Square A B C' D) h :
    tensor f (unit f.R) h = f := by
  refine Square.ext' (by simp [unit, tensor]) (by simp [unit, tensor]) rfl rfl ?_
  show C.S.vc (C.S.W _ f.cell _) (C.S.W _ (C.S.id _) _) = f.cell
  rw [C.S.W_idc, W_ids _ _ _ rfl (by simp [unit, C.iV.map_id])]
  exact C.S.vc_id _ _ (by simp [f.tgt_cell])

theorem tensor_unitality {A B C' : C.Ob} (X : C.V.Hom A B) (Y : C.V.Hom B C') h :
    tensor (id X) (id Y) h = id (X ≫ Y) := by
  refine Square.ext' rfl rfl rfl rfl ?_
  show C.S.vc (C.S.W _ (C.S.id _) _) (C.S.W _ (C.S.id _) _) = C.S.id _
  rw [C.S.W_idc, C.S.W_idc, C.S.id_vc _ _ (by simp [id])]
  exact congrArg C.S.id (by simp [id, C.iV.map_comp])

theorem unit_composition {A B C' : C.Ob} (L : C.H.Hom A B) (M : C.H.Hom B C') h :
    comp (unit M) (unit L) h = unit (L ≫ M) := by
  refine Square.ext' rfl rfl rfl rfl ?_
  show C.S.vc (C.S.W _ (C.S.id _) _) (C.S.W _ (C.S.id _) _) = C.S.id _
  rw [C.S.W_idc, C.S.W_idc, C.S.id_vc _ _ (by simp [unit])]
  exact congrArg C.S.id (by simp [unit, C.iH.map_comp])

/-- The normal form of the whiskers: identities and composites in `P`. -/
macro "wnorm" : tactic => `(tactic| simp only [C.iH.map_comp, C.iV.map_comp,
  Cat.id_comp', Cat.comp_id', Cat.assoc'])

theorem comp_assoc {A B C' D E F G K : C.Ob} (f : C.Square A B C' D) (g : C.Square C' D E F)
    (k : C.Square E F G K) h1 h2 h3 h4 :
    comp (comp f g h1) k h2 = comp f (comp g k h3) h4 := by
  refine Square.ext' rfl rfl (by simp [comp]) (by simp [comp]) ?_
  show C.S.vc (C.S.W (C.iH.map k.L) (sqComp f g) (C.P.id B))
      (C.S.W (C.P.id G) k.cell (C.iH.map (g.R ≫ f.R)))
    = C.S.vc (C.S.W (C.iH.map (k.L ≫ g.L)) f.cell (C.P.id B))
      (C.S.W (C.P.id G) (sqComp g k) (C.iH.map f.R))
  rw [sqComp, sqComp, C.S.W_vc _ _ _ _ (sqComp_ok f g h1), C.S.W_vc _ _ _ _ (sqComp_ok g k h3),
    C.S.W_W, C.S.W_W, C.S.W_W, C.S.W_W]
  wnorm
  exact C.S.vc_assoc _ _ _ (by simp [f.tgt_cell, g.src_cell, h1])
    (by simp [g.tgt_cell, k.src_cell, h3])

theorem tensor_assoc {A B C' D E F G K : C.Ob} (f : C.Square A B E F) (g : C.Square B C' F G)
    (k : C.Square C' D G K) h1 h2 h3 h4 :
    tensor (tensor f g h1) k h2 = tensor f (tensor g k h3) h4 := by
  refine Square.ext' (by simp [tensor]) (by simp [tensor]) rfl rfl ?_
  show C.S.vc (C.S.W (C.P.id E) (sqTensor f g) (C.iV.map k.X))
      (C.S.W (C.iV.map (f.Y ≫ g.Y)) k.cell (C.P.id D))
    = C.S.vc (C.S.W (C.P.id E) f.cell (C.iV.map (g.X ≫ k.X)))
      (C.S.W (C.iV.map f.Y) (sqTensor g k) (C.P.id D))
  rw [sqTensor, sqTensor, C.S.W_vc _ _ _ _ (sqTensor_ok f g h1),
    C.S.W_vc _ _ _ _ (sqTensor_ok g k h3), C.S.W_W, C.S.W_W, C.S.W_W, C.S.W_W]
  wnorm
  exact C.S.vc_assoc _ _ _ (by simp [f.tgt_cell, g.src_cell, h1])
    (by simp [g.tgt_cell, k.src_cell, h3])

theorem interchanging {A B C' D E F G K I : C.Ob} (f : C.Square A B D E)
    (g : C.Square B C' E F) (h : C.Square D E G K) (k : C.Square E F K I) h1 h2 h3 h4 h5 h6 :
    comp (tensor f g h1) (tensor h k h2) h3 = tensor (comp f h h4) (comp g k h5) h6 := by
  refine Square.ext' rfl rfl rfl rfl ?_
  show C.S.vc (C.S.W (C.iH.map h.L) (sqTensor f g) (C.P.id C'))
      (C.S.W (C.P.id G) (sqTensor h k) (C.iH.map g.R))
    = C.S.vc (C.S.W (C.P.id G) (sqComp f h) (C.iV.map g.X))
      (C.S.W (C.iV.map h.Y) (sqComp g k) (C.P.id C'))
  rw [sqTensor, sqTensor, sqComp, sqComp, C.S.W_vc _ _ _ _ (sqTensor_ok f g h1),
    C.S.W_vc _ _ _ _ (sqTensor_ok h k h2), C.S.W_vc _ _ _ _ (sqComp_ok f h h4),
    C.S.W_vc _ _ _ _ (sqComp_ok g k h5)]
  simp only [C.S.W_W]
  have e := C.S.W_swap_vc (C.P.id G) h.cell (C.P.id E) g.cell (C.P.id C')
  rw [h.src_cell, h.tgt_cell, g.src_cell, g.tgt_cell] at e
  simp only [h1, h2, h4, h5, C.iH.map_comp, C.iV.map_comp, Cat.id_comp', Cat.comp_id',
    Cat.assoc'] at e ⊢
  exact C.S.vc_mid _ _ _ _ _ _ (by simp [f.tgt_cell, g.src_cell, h1, h2, h4, h5])
    (by simp [g.tgt_cell, h.src_cell, h1, h2, h4, h5]) (by simp [h.tgt_cell, k.src_cell, h1, h2, h4, h5])
    (by simp [f.tgt_cell, h.src_cell, h1, h2, h4, h5]) (by simp [h.tgt_cell, g.src_cell, h1, h2, h4, h5])
    (by simp [g.tgt_cell, k.src_cell, h1, h2, h4, h5]) e.symm

theorem unit_identity (A : C.Ob) : id (C.V.id A) = unit (C.H.id A) :=
  Square.ext' rfl rfl rfl rfl (congrArg C.S.id (by simp [C.iV.map_id, C.iH.map_id]))

end Square

variable (C) in
/-- The forgetful functor `U_dbl` on objects: the double category of squares. -/
@[reducible] noncomputable def dbl : DoubleCat.{u} where
  Ob := C.Ob
  V := C.V
  H := C.H
  Sq := C.Square
  dom f := f.X
  cod f := f.Y
  left f := f.L
  right f := f.R
  id := Square.id
  unit := Square.unit
  comp := Square.comp
  tensor := Square.tensor
  dom_id _ := rfl
  cod_id _ := rfl
  left_id _ := rfl
  right_id _ := rfl
  dom_unit _ := rfl
  cod_unit _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl
  dom_comp _ _ _ := rfl
  cod_comp _ _ _ := rfl
  left_comp _ _ _ := rfl
  right_comp _ _ _ := rfl
  dom_tensor _ _ _ := rfl
  cod_tensor _ _ _ := rfl
  left_tensor _ _ _ := rfl
  right_tensor _ _ _ := rfl
  id_comp := Square.id_comp
  comp_id := Square.comp_id
  comp_assoc := Square.comp_assoc
  unit_tensor := Square.unit_tensor
  tensor_unit := Square.tensor_unit
  tensor_assoc := Square.tensor_assoc
  interchanging := Square.interchanging
  tensor_unitality := Square.tensor_unitality
  unit_composition := Square.unit_composition
  unit_identity := Square.unit_identity

end StaircaseCat

end DisCoLean.Double
