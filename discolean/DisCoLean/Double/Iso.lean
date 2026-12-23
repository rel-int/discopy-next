import DisCoLean.Double.FreeSquares

/-!
# The free staircase category on a free double category

A signature of squares `Q` is also a staircase signature `Q.toSig`, a square
with sides `X`, `Y`, `L`, `R` being a box from `L ≫ X` to `Y ≫ R`. Statement 5:
the free staircase category on the free double category on `Q` is the free
staircase category on `Q.toSig`, `F_dbl (Free_dbl Q) ≅ F_sig Q`
(`FreeIso.iso`). The two morphisms send each generator to the other's, and
each composite is the identity by the uniqueness half of the universal
properties: that of `F_sig` for one, those of `F_dbl` and `Free_dbl` for the
other.
-/

namespace DisCoLean.Double

universe u

/-- A signature of squares as a staircase signature. -/
@[reducible] def SqSig.toSig (Q : SqSig.{u}) : Signature.{u} where
  Ob := Q.Ob
  V := Q.V
  H := Q.H
  Box C B := (A : Q.Ob) × (D : Q.Ob) × Q.Sq A B C D
  dom b := Path.map (fun A => A) (fun y => (Sum.inr y : Step Q.V Q.H _ _)) (Q.left b.2.2)
    ++ Path.map (fun A => A) (fun x => (Sum.inl x : Step Q.V Q.H _ _)) (Q.dom b.2.2)
  cod b := Path.map (fun A => A) (fun x => (Sum.inl x : Step Q.V Q.H _ _)) (Q.cod b.2.2)
    ++ Path.map (fun A => A) (fun y => (Sum.inr y : Step Q.V Q.H _ _)) (Q.right b.2.2)

namespace FreeIso

open StaircaseCat

variable (Q : SqSig.{u})

/-- `F_sig Q`. -/
noncomputable abbrev FS := Free.free Q.toSig

/-- `F_dbl (Free_dbl Q)`. -/
noncomputable abbrev FD := FreeDbl.free (FreeSq.free Q)

/-- Each box of `Q.toSig` as its square, a generator of `F_dbl (Free_dbl Q)`. -/
noncomputable def σ : Signature.Hom Q.toSig (FD Q).sig where
  ob A := A
  V x := Path.single x
  H y := Path.single y
  box b := ⟨_, _, FreeDbl.gen (FreeSq.gen b.2.2), by
      show (Cat.coprod.iH (Path.cat Q.V) (Path.cat Q.H)).map (Q.left b.2.2)
        ≫ (Cat.coprod.iV (Path.cat Q.V) (Path.cat Q.H)).map (Q.dom b.2.2) = _
      rw [Path.map_append, ev_append, ev_inr, ev_inl, Path.fold_single_cat,
        Path.fold_single_cat],
    by
      show (Cat.coprod.iV (Path.cat Q.V) (Path.cat Q.H)).map (Q.cod b.2.2)
        ≫ (Cat.coprod.iH (Path.cat Q.V) (Path.cat Q.H)).map (Q.right b.2.2) = _
      rw [Path.map_append, ev_append, ev_inr, ev_inl, Path.fold_single_cat,
        Path.fold_single_cat]⟩
  dom_box _ := rfl
  cod_box _ := rfl

/-- Each square of `Q` as its box, a square of the double category of `F_sig Q`. -/
noncomputable def τ : SqSig.Map Q (FS Q).dbl where
  ob A := A
  V x := Path.single x
  H y := Path.single y
  sq b := ⟨_, _, _, _, Free.gen ⟨_, _, b⟩,
    by erw [Path.fold_single_cat, Path.fold_single_cat]; rfl,
    (Free.tgt_gen _).trans (by erw [Path.fold_single_cat, Path.fold_single_cat])⟩
  dom_sq _ := rfl
  cod_sq _ := rfl
  left_sq _ := rfl
  right_sq _ := rfl

/-- `F_sig Q → F_dbl (Free_dbl Q)`. -/
noncomputable def α : StaircaseCat.Hom (FS Q) (FD Q) := Free.lift (σ Q)

/-- `F_dbl (Free_dbl Q) → F_sig Q`. -/
noncomputable def β : StaircaseCat.Hom (FD Q) (FS Q) := FreeDbl.lift (FreeSq.lift (τ Q))

theorem α_β : (α Q).comp (β Q) = Hom.id (FS Q) := by
  have e : Free.transpose ((α Q).comp (β Q)) = Free.transpose (Hom.id (FS Q)) := by
    refine Signature.Hom.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun b => heq_of_eq ?_)
    refine (FS Q).sig_box_ext rfl rfl ?_
    show (β Q).cell ((Free.lift (σ Q)).cell (Free.gen b)) = Free.gen b
    rw [Free.lift_gen]; rfl
  rw [← Free.lift_transpose ((α Q).comp (β Q)), e, Free.lift_transpose]

theorem αβ_V {A B : Q.Ob} (p : Path Q.V A B) : (α Q).V.map ((β Q).V.map p) = p := by
  show Path.fold (Path.cat Q.V) (fun A => A) (fun x => Path.single x)
    (Path.fold (Path.cat Q.V) (fun A => A) (fun x => Path.single x) p) = p
  rw [Path.fold_single_cat, Path.fold_single_cat]

theorem αβ_H {A B : Q.Ob} (p : Path Q.H A B) : (α Q).H.map ((β Q).H.map p) = p := by
  show Path.fold (Path.cat Q.H) (fun A => A) (fun x => Path.single x)
    (Path.fold (Path.cat Q.H) (fun A => A) (fun x => Path.single x) p) = p
  rw [Path.fold_single_cat, Path.fold_single_cat]

theorem β_α : (β Q).comp (α Q) = Hom.id (FD Q) := by
  have e : FreeSq.transpose (FreeDbl.transpose ((β Q).comp (α Q)))
      = FreeSq.transpose (FreeDbl.transpose (Hom.id (FD Q))) := by
    refine SqSig.Map.ext' rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun b => heq_of_eq ?_)
    refine Square.ext' (αβ_V Q _) (αβ_V Q _) (αβ_H Q _) (αβ_H Q _) ?_
    show (α Q).cell ((β Q).cell (FreeDbl.gen (FreeSq.gen b))) = FreeDbl.gen (FreeSq.gen b)
    exact Free.lift_gen (σ Q) ⟨_, _, b⟩
  have e' : FreeDbl.transpose ((β Q).comp (α Q)) = FreeDbl.transpose (Hom.id (FD Q)) := by
    rw [← FreeSq.lift_transpose (FreeDbl.transpose ((β Q).comp (α Q))), e,
      FreeSq.lift_transpose]
  rw [← FreeDbl.lift_transpose ((β Q).comp (α Q)), e', FreeDbl.lift_transpose]

/-- Statement 5: `F_dbl (Free_dbl Q) ≅ F_sig Q`. -/
theorem iso : (α Q).comp (β Q) = Hom.id (FS Q) ∧ (β Q).comp (α Q) = Hom.id (FD Q) :=
  ⟨α_β Q, β_α Q⟩

end FreeIso

end DisCoLean.Double
