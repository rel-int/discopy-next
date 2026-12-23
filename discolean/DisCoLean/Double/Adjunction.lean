import DisCoLean.Double.FreeDouble

/-!
# The two free-forgetful adjunctions

The morphisms of signatures, of staircase categories and of double
categories have identities and composition, in diagrammatic order, and
`StaircaseCat.Hom.sig` and `StaircaseCat.Hom.dbl` are the forgetful functors
`U_sig` and `U_dbl` on morphisms. The unit of each adjunction is the transpose
of the identity, and the transpose of any morphism `ψ` is `U ψ` after the unit
(`Free.transpose_eq`, `FreeDbl.transpose_eq`). With the two round trips of
`lift` and `transpose`, the unit is universal (`Free.universal`,
`FreeDbl.universal`): the free construction is a functor (`fmap`) and the
bijection of hom-sets is natural on both sides (`transpose_comp`,
`transpose_fmap`), i.e. an adjunction `F ⊣ U`.
-/

namespace DisCoLean.Double

universe u

namespace Cat.Functor

variable {O O' O'' : Type u} {C : Cat.{u, u} O} {D : Cat.{u, u} O'} {E : Cat.{u, u} O''}

/-- The identity functor. -/
def id (C : Cat.{u, u} O) : Functor C C (fun A => A) := ⟨fun x => x, fun _ => rfl, fun _ _ => rfl⟩

/-- `F` then `G`. -/
def comp {ob : O → O'} {ob' : O' → O''} (F : Functor C D ob) (G : Functor D E ob') :
    Functor C E (fun A => ob' (ob A)) where
  map x := G.map (F.map x)
  map_id A := by rw [F.map_id, G.map_id]
  map_comp x y := by rw [F.map_comp, G.map_comp]

end Cat.Functor

namespace Path

variable {O O' O'' : Type u} {E : O → O → Type u} {E' : O' → O' → Type u}
  {E'' : O'' → O'' → Type u}

theorem map_map (ob : O → O') (f : ∀ {A B : O}, E A B → E' (ob A) (ob B)) (ob' : O' → O'')
    (g : ∀ {A B : O'}, E' A B → E'' (ob' A) (ob' B)) {A B : O} (p : Path E A B) :
    map ob' g (map ob f p) = map (fun A => ob' (ob A)) (fun e => g (f e)) p := by
  induction p with
  | nil => rfl
  | cons p e ih => exact congrArg (cons · _) ih

theorem map_id' {A B : O} (p : Path E A B) : map (fun A => A) (fun e => e) p = p := by
  induction p with
  | nil => rfl
  | cons p e ih => exact congrArg (cons · e) ih

theorem fold_single_cat {O : Type u} {E : O → O → Type u} {A B : O} (p : Path E A B) :
    Path.fold (Path.cat E) (fun A => A) (fun e => Path.single e) p = p :=
  (Path.fold_unique (Path.cat E) (fun A => A) (fun p => p) (fun _ => rfl) (fun _ _ => rfl) p).symm

end Path

theorem Step.map_map {O O' O'' : Type u} {V H : O → O → Type u} {V' H' : O' → O' → Type u}
    {V'' H'' : O'' → O'' → Type u} (ob : O → O') (fV : ∀ {A B : O}, V A B → V' (ob A) (ob B))
    (fH : ∀ {A B : O}, H A B → H' (ob A) (ob B)) (ob' : O' → O'')
    (gV : ∀ {A B : O'}, V' A B → V'' (ob' A) (ob' B))
    (gH : ∀ {A B : O'}, H' A B → H'' (ob' A) (ob' B)) {A B : O} (e : Step V H A B) :
    Step.map ob' gV gH (Step.map ob fV fH e)
      = Step.map (fun A => ob' (ob A)) (fun x => gV (fV x)) (fun y => gH (fH y)) e := by
  cases e <;> rfl

theorem Step.map_id {O : Type u} {V H : O → O → Type u} {A B : O} (e : Step V H A B) :
    Step.map (fun A => A) (fun x => x) (fun y => y) e = e := by
  cases e <;> rfl

namespace Signature

/-- The identity morphism of signatures. -/
def Hom.id (S : Signature.{u}) : Hom S S where
  ob A := A
  V x := x
  H y := y
  box b := b
  dom_box _ := ((Free.Path.map_congr' _ Step.map_id _).trans (Path.map_id' _)).symm
  cod_box _ := ((Free.Path.map_congr' _ Step.map_id _).trans (Path.map_id' _)).symm

/-- `f` then `g`. -/
def Hom.comp {S T R : Signature.{u}} (f : Hom S T) (g : Hom T R) : Hom S R where
  ob A := g.ob (f.ob A)
  V x := g.V (f.V x)
  H y := g.H (f.H y)
  box b := g.box (f.box b)
  dom_box b := by
    rw [g.dom_box, f.dom_box, Path.map_map]
    exact Free.Path.map_congr' _ (Step.map_map _ _ _ _ _ _) _
  cod_box b := by
    rw [g.cod_box, f.cod_box, Path.map_map]
    exact Free.Path.map_congr' _ (Step.map_map _ _ _ _ _ _) _

theorem Hom.id_comp {S T : Signature.{u}} (f : Hom S T) : (Hom.id S).comp f = f :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.comp_id {S T : Signature.{u}} (f : Hom S T) : f.comp (Hom.id T) = f :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.comp_assoc {S T R Q : Signature.{u}} (f : Hom S T) (g : Hom T R) (h : Hom R Q) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end Signature

namespace DoubleCat

/-- The identity double functor. -/
def Hom.id (D : DoubleCat.{u}) : Hom D D where
  ob A := A
  V := Cat.Functor.id D.V
  H := Cat.Functor.id D.H
  sq f := f
  dom_sq _ := rfl
  cod_sq _ := rfl
  left_sq _ := rfl
  right_sq _ := rfl
  sq_id _ := rfl
  sq_unit _ := rfl
  sq_comp _ _ _ _ := rfl
  sq_tensor _ _ _ _ := rfl

/-- `F` then `G`. -/
def Hom.comp {D E K : DoubleCat.{u}} (F : Hom D E) (G : Hom E K) : Hom D K where
  ob A := G.ob (F.ob A)
  V := F.V.comp G.V
  H := F.H.comp G.H
  sq f := G.sq (F.sq f)
  dom_sq f := by rw [G.dom_sq, F.dom_sq]; rfl
  cod_sq f := by rw [G.cod_sq, F.cod_sq]; rfl
  left_sq f := by rw [G.left_sq, F.left_sq]; rfl
  right_sq f := by rw [G.right_sq, F.right_sq]; rfl
  sq_id X := by rw [F.sq_id, G.sq_id]; rfl
  sq_unit L := by rw [F.sq_unit, G.sq_unit]; rfl
  sq_comp f g h h' := by
    rw [F.sq_comp f g h (by rw [F.cod_sq, F.dom_sq, h]), G.sq_comp]
  sq_tensor f g h h' := by
    rw [F.sq_tensor f g h (by rw [F.right_sq, F.left_sq, h]), G.sq_tensor]

theorem Hom.id_comp {D E : DoubleCat.{u}} (F : Hom D E) : (Hom.id D).comp F = F :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.comp_id {D E : DoubleCat.{u}} (F : Hom D E) : F.comp (Hom.id E) = F :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.comp_assoc {D E K L : DoubleCat.{u}} (F : Hom D E) (G : Hom E K) (H : Hom K L) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end DoubleCat

namespace StaircaseCat

/-- The identity morphism of staircase categories. -/
def Hom.id (C : StaircaseCat.{u}) : Hom C C where
  ob A := A
  V := Cat.Functor.id C.V
  H := Cat.Functor.id C.H
  P := Cat.Functor.id C.P
  P_iV _ := rfl
  P_iH _ := rfl
  cell c := c
  src_cell _ := rfl
  tgt_cell _ := rfl
  cell_id _ := rfl
  cell_vcomp _ _ _ _ := rfl
  cell_W _ _ _ := rfl

/-- `f` then `g`. -/
def Hom.comp {C D E : StaircaseCat.{u}} (f : Hom C D) (g : Hom D E) : Hom C E where
  ob A := g.ob (f.ob A)
  V := f.V.comp g.V
  H := f.H.comp g.H
  P := f.P.comp g.P
  P_iV x := by show g.P.map (f.P.map _) = _; rw [f.P_iV, g.P_iV]; rfl
  P_iH x := by show g.P.map (f.P.map _) = _; rw [f.P_iH, g.P_iH]; rfl
  cell c := g.cell (f.cell c)
  src_cell c := by rw [g.src_cell, f.src_cell]; rfl
  tgt_cell c := by rw [g.tgt_cell, f.tgt_cell]; rfl
  cell_id S := by rw [f.cell_id, g.cell_id]; rfl
  cell_vcomp a b h h' := by
    rw [f.cell_vcomp a b h (by rw [f.tgt_cell, f.src_cell, h]), g.cell_vcomp]
  cell_W u c v := by rw [f.cell_W, g.cell_W]; rfl

theorem Hom.id_comp {C D : StaircaseCat.{u}} (f : Hom C D) : (Hom.id C).comp f = f :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.comp_id {C D : StaircaseCat.{u}} (f : Hom C D) : f.comp (Hom.id D) = f :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.comp_assoc {C D E K : StaircaseCat.{u}} (f : Hom C D) (g : Hom D E) (h : Hom E K) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

variable {C D E : StaircaseCat.{u}}

/-- A morphism sends the composite of a path to the composite of its image. -/
theorem Hom.P_ev (ψ : Hom C D) {A B : C.Ob} (p : Path (Step C.V.Hom C.H.Hom) A B) :
    ψ.P.map (C.ev p)
      = D.ev (Path.map ψ.ob (Step.map ψ.ob (fun x => ψ.V.map x) (fun y => ψ.H.map y)) p) := by
  unfold ev
  rw [Cat.Functor.map_fold, Path.fold_map]
  refine Free.Path.fold_congr' _ _ (fun e => ?_) p
  cases e with
  | inl x => exact ψ.P_iV x
  | inr y => exact ψ.P_iH y

/-- `U_sig` on morphisms. -/
def Hom.sig (ψ : Hom C D) : Signature.Hom C.sig D.sig where
  ob := ψ.ob
  V x := ψ.V.map x
  H y := ψ.H.map y
  box b := ⟨_, _, ψ.cell b.2.2.1, by rw [ψ.src_cell, b.2.2.2.1, ψ.P_ev],
    by rw [ψ.tgt_cell, b.2.2.2.2, ψ.P_ev]⟩
  dom_box _ := rfl
  cod_box _ := rfl

theorem Hom.sig_id (C : StaircaseCat.{u}) : (Hom.id C).sig = Signature.Hom.id C.sig :=
  Signature.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => heq_of_eq
    (C.sig_box_ext ((Free.Path.map_congr' _ Step.map_id _).trans (Path.map_id' _))
      ((Free.Path.map_congr' _ Step.map_id _).trans (Path.map_id' _)) rfl))

theorem Hom.sig_comp (f : Hom C D) (g : Hom D E) : (f.comp g).sig = f.sig.comp g.sig := by
  refine Signature.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun b => heq_of_eq ?_)
  refine E.sig_box_ext ?_ ?_ rfl <;>
  · dsimp only [Hom.sig, Signature.Hom.comp]
    rw [Path.map_map]; exact Free.Path.map_congr' _ (fun e => by cases e <;> rfl) _

/-- A morphism preserves the total vertical composite of composable cells. -/
theorem Hom.cell_vc (ψ : Hom C D) {A B : C.Ob} (a b : C.G.Cell A B) (h : C.G.tgt a = C.G.src b) :
    ψ.cell (C.S.vc a b) = D.S.vc (ψ.cell a) (ψ.cell b) := by
  have h' : D.G.tgt (ψ.cell a) = D.G.src (ψ.cell b) := by rw [ψ.tgt_cell, ψ.src_cell, h]
  rw [C.S.vc_eq _ _ h, ψ.cell_vcomp _ _ h h', ← D.S.vc_eq]

/-- `U_dbl` on morphisms. -/
noncomputable def Hom.dbl (ψ : Hom C D) : DoubleCat.Hom C.dbl D.dbl where
  ob := ψ.ob
  V := ψ.V
  H := ψ.H
  sq f := ⟨ψ.V.map f.X, ψ.V.map f.Y, ψ.H.map f.L, ψ.H.map f.R, ψ.cell f.cell,
    by rw [ψ.src_cell, f.src_cell, ψ.P.map_comp, ψ.P_iH, ψ.P_iV],
    by rw [ψ.tgt_cell, f.tgt_cell, ψ.P.map_comp, ψ.P_iV, ψ.P_iH]⟩
  dom_sq _ := rfl
  cod_sq _ := rfl
  left_sq _ := rfl
  right_sq _ := rfl
  sq_id X := Square.ext' rfl rfl (ψ.H.map_id _) (ψ.H.map_id _)
    (by show ψ.cell (C.S.id _) = _; rw [ψ.cell_id, ψ.P_iV]; rfl)
  sq_unit L := Square.ext' (ψ.V.map_id _) (ψ.V.map_id _) rfl rfl
    (by show ψ.cell (C.S.id _) = _; rw [ψ.cell_id, ψ.P_iH]; rfl)
  sq_comp f g h h' := Square.ext' rfl rfl (ψ.H.map_comp _ _) (ψ.H.map_comp _ _) (by
    show ψ.cell (sqComp f g) = sqComp _ _
    rw [sqComp, ψ.cell_vc _ _ (sqComp_ok f g h), ψ.cell_W, ψ.cell_W]
    simp only [ψ.P_iH, ψ.P.map_id]; rfl)
  sq_tensor f g h h' := Square.ext' (ψ.V.map_comp _ _) (ψ.V.map_comp _ _) rfl rfl (by
    show ψ.cell (sqTensor f g) = sqTensor _ _
    rw [sqTensor, ψ.cell_vc _ _ (sqTensor_ok f g h), ψ.cell_W, ψ.cell_W]
    simp only [ψ.P_iV, ψ.P.map_id]; rfl)

theorem Hom.dbl_id (C : StaircaseCat.{u}) : (Hom.id C).dbl = DoubleCat.Hom.id C.dbl :=
  DoubleCat.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem Hom.dbl_comp (f : Hom C D) (g : Hom D E) : (f.comp g).dbl = f.dbl.comp g.dbl :=
  DoubleCat.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem ev_append {A B D : C.Ob} (p : Path (Step C.V.Hom C.H.Hom) A B)
    (q : Path (Step C.V.Hom C.H.Hom) B D) : C.ev (p ++ q) = C.ev p ≫ C.ev q :=
  Path.fold_append _ _ _ p q

theorem ev_inl {O : Type u} {V H : O → O → Type u} (ob : O → C.Ob)
    (fV : ∀ {A B : O}, V A B → C.V.Hom (ob A) (ob B)) (fH : ∀ {A B : O}, H A B → C.H.Hom (ob A) (ob B))
    {A B : O} (X : Path V A B) :
    C.ev (Path.map ob (Step.map ob fV fH)
        (Path.map (fun A => A) (fun x => (Sum.inl x : Step V H _ _)) X))
      = C.iV.map (Path.fold C.V ob fV X) := by
  unfold ev
  rw [Path.map_map, Path.fold_map, Cat.Functor.map_fold]; rfl

theorem ev_inr {O : Type u} {V H : O → O → Type u} (ob : O → C.Ob)
    (fV : ∀ {A B : O}, V A B → C.V.Hom (ob A) (ob B)) (fH : ∀ {A B : O}, H A B → C.H.Hom (ob A) (ob B))
    {A B : O} (L : Path H A B) :
    C.ev (Path.map ob (Step.map ob fV fH)
        (Path.map (fun A => A) (fun y => (Sum.inr y : Step V H _ _)) L))
      = C.iH.map (Path.fold C.H ob fH L) := by
  unfold ev
  rw [Path.map_map, Path.fold_map, Cat.Functor.map_fold]; rfl

end StaircaseCat

namespace Free

open StaircaseCat

variable {S T R : Signature.{u}} {C D : StaircaseCat.{u}}

/-- The unit of `F_sig ⊣ U_sig`: each box as its generating cell. -/
noncomputable def unit (S : Signature.{u}) : Signature.Hom S (free S).sig :=
  transpose (Hom.id (free S))

/-- The transpose of a morphism is its image under `U_sig` after the unit. -/
theorem transpose_eq (ψ : Hom (free S) C) : transpose ψ = (unit S).comp ψ.sig := by
  refine Signature.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun b => heq_of_eq ?_)
  refine C.sig_box_ext ?_ ?_ rfl <;>
  · dsimp only [unit, transpose, Hom.sig, Signature.Hom.comp]
    rw [Path.map_map]; exact Free.Path.map_congr' _ (fun e => by cases e <;> rfl) _

/-- The unit is universal: a morphism of signatures into `U_sig C` is `U_sig`
of exactly one morphism from `F_sig S` after the unit. -/
theorem universal (φ : Signature.Hom S C.sig) :
    (unit S).comp (lift φ).sig = φ
      ∧ ∀ ψ : Hom (free S) C, (unit S).comp ψ.sig = φ → ψ = lift φ :=
  ⟨(transpose_eq _).symm.trans (transpose_lift φ),
    fun ψ h => (lift_transpose ψ).symm.trans (congrArg lift ((transpose_eq ψ).trans h))⟩

/-- `F_sig` on morphisms. -/
noncomputable def fmap (f : Signature.Hom S T) : Hom (free S) (free T) := lift (f.comp (unit T))

/-- The unit is natural. -/
theorem unit_natural (f : Signature.Hom S T) : (unit S).comp (fmap f).sig = f.comp (unit T) :=
  (universal _).1

theorem fmap_id (S : Signature.{u}) : fmap (Signature.Hom.id S) = Hom.id (free S) :=
  ((universal _).2 _ (by
    rw [Hom.sig_id, Signature.Hom.comp_id, Signature.Hom.id_comp])).symm

theorem fmap_comp (f : Signature.Hom S T) (g : Signature.Hom T R) :
    fmap (f.comp g) = (fmap f).comp (fmap g) :=
  ((universal _).2 _ (by
    rw [Hom.sig_comp, ← Signature.Hom.comp_assoc, unit_natural, Signature.Hom.comp_assoc,
      unit_natural, Signature.Hom.comp_assoc])).symm

/-- The bijection `transpose` is natural in the staircase category. -/
theorem transpose_comp (ψ : Hom (free S) C) (χ : Hom C D) :
    transpose (ψ.comp χ) = (transpose ψ).comp χ.sig := by
  rw [transpose_eq, transpose_eq, Hom.sig_comp, Signature.Hom.comp_assoc]

/-- The bijection `transpose` is natural in the signature. -/
theorem transpose_fmap (f : Signature.Hom S T) (ψ : Hom (free T) C) :
    transpose ((fmap f).comp ψ) = f.comp (transpose ψ) := by
  rw [transpose_eq, transpose_eq, Hom.sig_comp, ← Signature.Hom.comp_assoc, unit_natural,
    Signature.Hom.comp_assoc]

end Free

namespace FreeDbl

open StaircaseCat

variable {D E K : DoubleCat.{u}} {C C' : StaircaseCat.{u}}

/-- The unit of `F_dbl ⊣ U_dbl`: each square as its generating cell. -/
noncomputable def unit (D : DoubleCat.{u}) : DoubleCat.Hom D (free D).dbl :=
  transpose (Hom.id (free D))

/-- The transpose of a morphism is its image under `U_dbl` after the unit. -/
theorem transpose_eq (ψ : Hom (free D) C) : transpose ψ = (unit D).comp ψ.dbl :=
  DoubleCat.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- The unit is universal: a double functor into `U_dbl C` is `U_dbl` of
exactly one morphism from `F_dbl D` after the unit. -/
theorem universal (φ : DoubleCat.Hom D C.dbl) :
    (unit D).comp (lift φ).dbl = φ
      ∧ ∀ ψ : Hom (free D) C, (unit D).comp ψ.dbl = φ → ψ = lift φ :=
  ⟨(transpose_eq _).symm.trans (transpose_lift φ),
    fun ψ h => (lift_transpose ψ).symm.trans (congrArg lift ((transpose_eq ψ).trans h))⟩

/-- `F_dbl` on morphisms. -/
noncomputable def fmap (F : DoubleCat.Hom D E) : Hom (free D) (free E) := lift (F.comp (unit E))

/-- The unit is natural. -/
theorem unit_natural (F : DoubleCat.Hom D E) : (unit D).comp (fmap F).dbl = F.comp (unit E) :=
  (universal _).1

theorem fmap_id (D : DoubleCat.{u}) : fmap (DoubleCat.Hom.id D) = Hom.id (free D) :=
  ((universal _).2 _ (by
    rw [Hom.dbl_id, DoubleCat.Hom.comp_id, DoubleCat.Hom.id_comp])).symm

theorem fmap_comp (F : DoubleCat.Hom D E) (G : DoubleCat.Hom E K) :
    fmap (F.comp G) = (fmap F).comp (fmap G) :=
  ((universal _).2 _ (by
    rw [Hom.dbl_comp, ← DoubleCat.Hom.comp_assoc, unit_natural, DoubleCat.Hom.comp_assoc,
      unit_natural, DoubleCat.Hom.comp_assoc])).symm

/-- The bijection `transpose` is natural in the staircase category. -/
theorem transpose_comp (ψ : Hom (free D) C) (χ : Hom C C') :
    transpose (ψ.comp χ) = (transpose ψ).comp χ.dbl := by
  rw [transpose_eq, transpose_eq, Hom.dbl_comp, DoubleCat.Hom.comp_assoc]

/-- The bijection `transpose` is natural in the double category. -/
theorem transpose_fmap (F : DoubleCat.Hom D E) (ψ : Hom (free E) C) :
    transpose ((fmap F).comp ψ) = F.comp (transpose ψ) := by
  rw [transpose_eq, transpose_eq, Hom.dbl_comp, ← DoubleCat.Hom.comp_assoc, unit_natural,
    DoubleCat.Hom.comp_assoc]

end FreeDbl

end DisCoLean.Double
