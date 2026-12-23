import DisCoLean.Double.Seven

/-!
# The free double category among the squares of the free staircase category

For a signature of squares `Q`, `ι Q` is the double functor from the free
double category `Free_dbl Q` to the squares `U_dbl F_sig Q` of the free
staircase category that sends each square of `Q` to its box. `image`: its
image is the squares built from the boxes and identities by `>>` and `@`
(`Binary`).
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

end Embedding

end DisCoLean.Double
