import DisCoLean.Double.Seven

/-!
# The free double category among the squares of the free staircase category

For a signature of squares `Q`, `ι Q` is the double functor from the free
double category `Free_dbl Q` to the squares `U_dbl F_sig Q` of the free
staircase category that sends each square of `Q` to its box. `image`: its
image is the squares built from the boxes and identities by `>>` and `@`
(`Binary`).

`pinwheel_flat`: in any staircase category, a pinwheel whose centre has no
width is `(a >> d) @ (unit a.R >> c >> unit e.L) @ (b >> e)`, the same five
cells in the same order. So a pinwheel of tiles blocks `>>` and `@` only when
its tiles are not degenerate.
-/

namespace DisCoLean.Double

universe u

namespace Embedding

open StaircaseCat

variable (Q : SqSig.{u})

/-- `Free_dbl Q → U_dbl F_sig Q`. -/
noncomputable def ι : DoubleCat.Hom (FreeSq.free Q) (FreeIso.FS Q).dbl := FreeSq.lift (FreeIso.τ Q)

variable {Q}

/-- The squares of `F_sig Q` built from the boxes of `Q` and identities by
`>>` and `@`. -/
inductive Binary : ∀ {A B C D : Q.Ob}, (FreeIso.FS Q).Square A B C D → Prop
  | gen {A B C D : Q.Ob} (b : Q.Sq A B C D) : Binary ((FreeIso.τ Q).sq b)
  | id {A B : Q.Ob} (X : Path Q.V A B) : Binary (Square.id (C := FreeIso.FS Q) X)
  | unit {A B : Q.Ob} (L : Path Q.H A B) : Binary (Square.unit (C := FreeIso.FS Q) L)
  | comp {A B C D E F : Q.Ob} {f : (FreeIso.FS Q).Square A B C D}
      {g : (FreeIso.FS Q).Square C D E F} h : Binary f → Binary g → Binary (Square.comp f g h)
  | tensor {A B C D E F : Q.Ob} {f : (FreeIso.FS Q).Square A B D E}
      {g : (FreeIso.FS Q).Square B C E F} h : Binary f → Binary g → Binary (Square.tensor f g h)

theorem ι_V {A B : Q.Ob} (p : Path Q.V A B) : (ι Q).V.map p = p := Path.fold_single_cat p

theorem ι_H {A B : Q.Ob} (p : Path Q.H A B) : (ι Q).H.map p = p := Path.fold_single_cat p

theorem binary_eval {A B C D : Q.Ob} (t : FreeSq.Term Q A B C D) (h : t.wf) :
    Binary (FreeSq.eval (FreeIso.τ Q) t h).1 := by
  induction t with
  | gen b => exact .gen b
  | id X => exact .id _
  | unit L => exact .unit _
  | comp f g ihf ihg =>
    exact .comp ((FreeSq.eval (FreeIso.τ Q) f h.1).2.2.1.trans
      ((congrArg _ h.2.2).trans (FreeSq.eval (FreeIso.τ Q) g h.2.1).2.1.symm)) (ihf h.1) (ihg h.2.1)
  | tensor f g ihf ihg =>
    exact .tensor ((FreeSq.eval (FreeIso.τ Q) f h.1).2.2.2.2.trans
      ((congrArg _ h.2.2).trans (FreeSq.eval (FreeIso.τ Q) g h.2.1).2.2.2.1.symm)) (ihf h.1) (ihg h.2.1)

/-- The image of `ι Q` is the squares that `>>` and `@` build from the boxes. -/
theorem image {A B C D : Q.Ob} (s : (FreeIso.FS Q).Square A B C D) :
    (∃ f, (ι Q).sq f = s) ↔ Binary s := by
  constructor
  · rintro ⟨f, rfl⟩
    induction f using FreeSq.ind with
    | mk' t h => exact binary_eval t h
  · intro hs
    induction hs with
    | gen b => exact ⟨FreeSq.gen b, rfl⟩
    | id X => exact ⟨(FreeSq.free Q).id X, ((ι Q).sq_id X).trans (congrArg _ (ι_V X))⟩
    | unit L => exact ⟨(FreeSq.free Q).unit L, ((ι Q).sq_unit L).trans (congrArg _ (ι_H L))⟩
    | @comp _ _ _ _ _ _ f g h _ _ ihf ihg =>
      obtain ⟨f', rfl⟩ := ihf
      obtain ⟨g', rfl⟩ := ihg
      have e : (FreeSq.free Q).cod f' = (FreeSq.free Q).dom g' := by
        have e1 := (ι Q).cod_sq f'
        have e2 := (ι Q).dom_sq g'
        rw [ι_V] at e1 e2
        exact e1.symm.trans (h.trans e2)
      exact ⟨(FreeSq.free Q).comp f' g' e, (ι Q).sq_comp f' g' e h⟩
    | @tensor _ _ _ _ _ _ f g h _ _ ihf ihg =>
      obtain ⟨f', rfl⟩ := ihf
      obtain ⟨g', rfl⟩ := ihg
      have e : (FreeSq.free Q).right f' = (FreeSq.free Q).left g' := by
        have e1 := (ι Q).right_sq f'
        have e2 := (ι Q).left_sq g'
        rw [ι_H] at e1 e2
        exact e1.symm.trans (h.trans e2)
      exact ⟨(FreeSq.free Q).tensor f' g' e, (ι Q).sq_tensor f' g' e h⟩

section flat

variable {C : StaircaseCat.{u}} {P00 P20 P30 P01 P11 P12 P32 P03 P13 P33 : C.Ob}
  {a : C.Square P00 P20 P01 P11} {b : C.Square P20 P30 P12 P32} {c : C.Square P11 P11 P12 P12}
  {d : C.Square P01 P11 P03 P13} {e : C.Square P12 P32 P13 P33}

/-- A pinwheel whose centre has no width is built by `>>` and `@`, from the
same five cells in the same order: `(a >> d) @ (unit a.R >> c >> unit e.L) @ (b >> e)`. -/
theorem pinwheel_flat (cX : c.X = C.V.id P11) (cY : c.Y = C.V.id P12) (h1 : a.Y = d.X ≫ c.X)
    (h2 : d.R = e.L ≫ c.L) (h3 : b.L = c.R ≫ a.R) (h4 : e.X = c.Y ≫ b.Y) :
    Square.pinwheel h1 h2 h3 h4 = Square.tensor (Square.tensor
      (Square.comp a d (h1.trans (by rw [cX]; simp)))
      (Square.comp (Square.comp (Square.unit a.R) c (by show C.V.id _ = c.X; exact cX.symm))
        (Square.unit e.L) (by show c.Y = C.V.id _; exact cY))
      (by show d.R ≫ a.R = e.L ≫ c.L ≫ a.R; rw [h2]; simp))
      (Square.comp b e (by rw [h4, cY]; simp))
      (by show e.L ≫ c.R ≫ a.R = e.L ≫ b.L; rw [h3]) := by
  refine Square.ext' (by simp [Square.pinwheel, Square.tensor, Square.comp, Square.unit])
    (by simp [Square.pinwheel, Square.tensor, Square.comp, Square.unit]) rfl rfl ?_
  show C.S.vc _ (C.S.vc _ (C.S.vc _ (C.S.vc _ _))) = C.S.vc _ _
  simp only [Square.tensor, Square.comp, Square.unit, sqTensor, sqComp, Square.pinHead]
  simp [Staircase.vcs, Staircase.W_W, Staircase.W_idc, Staircase.W_vc, Staircase.id_vc,
    Staircase.vc_id, Staircase.vc_assoc, Staircase.src_vc, Staircase.tgt_vc, a.tgt_cell,
    b.src_cell, b.tgt_cell, c.src_cell, c.tgt_cell, d.src_cell, d.tgt_cell, e.src_cell, cX, cY,
    h1, h2, h3, h4, C.iH.map_comp, C.iV.map_id]

end flat

end Embedding

end DisCoLean.Double
