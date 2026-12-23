import DisCoLean.Double.Iso

/-!
# The squares of a free staircase category are a free algebra

The adjunction `F_dbl ⊣ U_dbl` gives a monad `T = U_dbl F_dbl` on double
categories: `T D` has the squares of the free staircase category on `D`, i.e.
the arrangements of squares of `D` with a square outline, up to the laws of a
2-category. A `T`-algebra is a double category `A` with a composite
`act : T A → A` for each such arrangement, which sends a single square to
itself (`unit_law`) and does not depend on how the arrangement is nested
(`assoc`).

- `Monad.μ_η`, `Monad.μ_map_η` and `Monad.μ_assoc` are the laws of the
  monad, with `μ` natural (`Monad.μ_natural`). They follow from the
  uniqueness of lifts alone.
- `Alg.free D` is `T D` with `μ`: the free `T`-algebra on `D`. A double
  functor `D → A` extends to exactly one morphism of algebras
  `T D → A` (`Alg.free_universal`).
- `Alg.freeSq Q`, for a signature of squares `Q`, is `U_dbl F_sig Q` with
  the composites it gets from `F_dbl (Free_dbl Q) ≅ F_sig Q`. A map of
  signatures of squares from `Q` into an algebra extends to exactly one
  morphism of algebras from it (`Alg.freeSq_universal`).
-/

namespace DisCoLean.Double

universe u

open StaircaseCat

namespace Monad

/-- `T = U_dbl F_dbl`: the squares of the free staircase category. -/
@[reducible] noncomputable def T (D : DoubleCat.{u}) : DoubleCat.{u} := (FreeDbl.free D).dbl

/-- `T` on double functors. -/
noncomputable def map {D E : DoubleCat.{u}} (F : DoubleCat.Hom D E) : DoubleCat.Hom (T D) (T E) :=
  (FreeDbl.fmap F).dbl

/-- The counit `F_dbl U_dbl C → C`: each square of `C` as itself. -/
noncomputable def ε (C : StaircaseCat.{u}) : StaircaseCat.Hom (FreeDbl.free C.dbl) C :=
  FreeDbl.lift (DoubleCat.Hom.id C.dbl)

/-- The multiplication `T T D → T D`: an arrangement of arrangements as one. -/
noncomputable def μ (D : DoubleCat.{u}) : DoubleCat.Hom (T (T D)) (T D) := (ε (FreeDbl.free D)).dbl

variable {D E : DoubleCat.{u}}

theorem map_id (D : DoubleCat.{u}) : map (DoubleCat.Hom.id D) = DoubleCat.Hom.id (T D) := by
  unfold map; rw [FreeDbl.fmap_id, Hom.dbl_id]

theorem map_comp {K : DoubleCat.{u}} (F : DoubleCat.Hom D E) (G : DoubleCat.Hom E K) :
    map (F.comp G) = (map F).comp (map G) := by
  unfold map; rw [FreeDbl.fmap_comp, Hom.dbl_comp]

theorem unit_ε (C : StaircaseCat.{u}) :
    (FreeDbl.unit C.dbl).comp (ε C).dbl = DoubleCat.Hom.id C.dbl :=
  (FreeDbl.universal _).1

/-- Two morphisms out of a free staircase category that agree on the
generators are equal. -/
theorem ext_free {C : StaircaseCat.{u}} {ψ χ : StaircaseCat.Hom (FreeDbl.free D) C}
    (h : (FreeDbl.unit D).comp ψ.dbl = (FreeDbl.unit D).comp χ.dbl) : ψ = χ :=
  ((FreeDbl.universal _).2 ψ h).trans ((FreeDbl.universal _).2 χ rfl).symm

theorem μ_η (D : DoubleCat.{u}) : (FreeDbl.unit (T D)).comp (μ D) = DoubleCat.Hom.id (T D) :=
  unit_ε (FreeDbl.free D)

theorem μ_map_η (D : DoubleCat.{u}) :
    (map (FreeDbl.unit D)).comp (μ D) = DoubleCat.Hom.id (T D) := by
  have e : (FreeDbl.fmap (FreeDbl.unit D)).comp (ε (FreeDbl.free D))
      = StaircaseCat.Hom.id (FreeDbl.free D) := ext_free (by
    rw [Hom.dbl_comp, ← DoubleCat.Hom.comp_assoc, FreeDbl.unit_natural,
      DoubleCat.Hom.comp_assoc, unit_ε, Hom.dbl_id])
  unfold map μ; rw [← Hom.dbl_comp, e, Hom.dbl_id]

theorem μ_natural (F : DoubleCat.Hom D E) : (map (map F)).comp (μ E) = (μ D).comp (map F) := by
  have e : (FreeDbl.fmap (FreeDbl.fmap F).dbl).comp (ε (FreeDbl.free E))
      = (ε (FreeDbl.free D)).comp (FreeDbl.fmap F) := ext_free (by
    rw [Hom.dbl_comp, Hom.dbl_comp, ← DoubleCat.Hom.comp_assoc, ← DoubleCat.Hom.comp_assoc,
      FreeDbl.unit_natural, unit_ε, DoubleCat.Hom.comp_assoc, unit_ε, DoubleCat.Hom.comp_id,
      DoubleCat.Hom.id_comp])
  unfold μ map; rw [← Hom.dbl_comp, e, Hom.dbl_comp]

theorem μ_assoc (D : DoubleCat.{u}) : (map (μ D)).comp (μ D) = (μ (T D)).comp (μ D) := by
  have e : (FreeDbl.fmap (ε (FreeDbl.free D)).dbl).comp (ε (FreeDbl.free D))
      = (ε (FreeDbl.free (T D))).comp (ε (FreeDbl.free D)) := ext_free (by
    rw [Hom.dbl_comp, Hom.dbl_comp, ← DoubleCat.Hom.comp_assoc, ← DoubleCat.Hom.comp_assoc,
      FreeDbl.unit_natural, unit_ε, DoubleCat.Hom.comp_assoc, unit_ε, DoubleCat.Hom.comp_id,
      DoubleCat.Hom.id_comp])
  unfold μ map; rw [← Hom.dbl_comp, e, Hom.dbl_comp]

end Monad

open DisCoLean.Double.Monad

/-- A `T`-algebra: a double category with a composite for every arrangement
of its squares with a square outline, which is the square itself on a single
square and does not depend on the nesting. -/
structure Alg where
  carrier : DoubleCat.{u}
  act : DoubleCat.Hom (T carrier) carrier
  unit_law : (FreeDbl.unit carrier).comp act = DoubleCat.Hom.id carrier
  assoc : (map act).comp act = (μ carrier).comp act

namespace Alg

/-- A morphism of algebras: a double functor that preserves composites. -/
structure Hom (A B : Alg.{u}) where
  map : DoubleCat.Hom A.carrier B.carrier
  comm : A.act.comp map = (Monad.map map).comp B.act

/-- The free algebra on a double category: `T D`, with the composites of
`μ`. -/
@[reducible] noncomputable def free (D : DoubleCat.{u}) : Alg.{u} := ⟨T D, μ D, μ_η D, μ_assoc D⟩

/-- The morphism of algebras out of `T D` that extends a double functor. -/
noncomputable def lift {D : DoubleCat.{u}} (A : Alg.{u}) (φ : DoubleCat.Hom D A.carrier) :
    Hom (free D) A where
  map := (Monad.map φ).comp A.act
  comm := by
    show (μ D).comp ((Monad.map φ).comp A.act) = _
    rw [← DoubleCat.Hom.comp_assoc, ← μ_natural, DoubleCat.Hom.comp_assoc, ← A.assoc,
      ← DoubleCat.Hom.comp_assoc, ← map_comp]

/-- `T D` is the free algebra on `D`: a double functor `φ : D → A` is the
restriction to the generators of exactly one morphism of algebras. -/
theorem free_universal {D : DoubleCat.{u}} (A : Alg.{u}) (φ : DoubleCat.Hom D A.carrier) :
    (FreeDbl.unit D).comp (lift A φ).map = φ
      ∧ ∀ h : Hom (free D) A, (FreeDbl.unit D).comp h.map = φ → h.map = (lift A φ).map := by
  refine ⟨?_, fun h e => ?_⟩
  · show (FreeDbl.unit D).comp ((Monad.map φ).comp A.act) = φ
    rw [← DoubleCat.Hom.comp_assoc]
    erw [FreeDbl.unit_natural]
    rw [DoubleCat.Hom.comp_assoc, A.unit_law, DoubleCat.Hom.comp_id]
  · have key : ∀ k : DoubleCat.Hom (T D) A.carrier,
        (μ D).comp k = (Monad.map k).comp A.act → (FreeDbl.unit D).comp k = φ →
          k = (Monad.map φ).comp A.act := fun k c e => by
      calc k = (DoubleCat.Hom.id (T D)).comp k := (DoubleCat.Hom.id_comp _).symm
        _ = ((Monad.map (FreeDbl.unit D)).comp (μ D)).comp k := by rw [μ_map_η]
        _ = (Monad.map (FreeDbl.unit D)).comp ((μ D).comp k) := DoubleCat.Hom.comp_assoc _ _ _
        _ = (Monad.map (FreeDbl.unit D)).comp ((Monad.map k).comp A.act) := by rw [c]
        _ = (Monad.map ((FreeDbl.unit D).comp k)).comp A.act := by
          rw [← DoubleCat.Hom.comp_assoc, ← map_comp]
        _ = (Monad.map φ).comp A.act := by rw [e]
    exact key h.map h.comm e

/-- An algebra moved along an isomorphism `i`, `j` of double categories. -/
@[reducible] noncomputable def transport (A : Alg.{u}) {X : DoubleCat.{u}} (i : DoubleCat.Hom X A.carrier)
    (j : DoubleCat.Hom A.carrier X) (hij : i.comp j = DoubleCat.Hom.id X)
    (hji : j.comp i = DoubleCat.Hom.id A.carrier) : Alg.{u} where
  carrier := X
  act := (Monad.map i).comp (A.act.comp j)
  unit_law := by
    rw [← DoubleCat.Hom.comp_assoc]
    erw [FreeDbl.unit_natural]
    rw [DoubleCat.Hom.comp_assoc, ← DoubleCat.Hom.comp_assoc (FreeDbl.unit _), A.unit_law,
      DoubleCat.Hom.id_comp, hij]
  assoc := by
    have hm : ∀ {K : DoubleCat.{u}} (Y : DoubleCat.Hom (T A.carrier) K),
        (Monad.map j).comp ((Monad.map i).comp Y) = Y := fun Y => by
      rw [← DoubleCat.Hom.comp_assoc, ← map_comp, hji, map_id, DoubleCat.Hom.id_comp]
    have ha : ∀ {K : DoubleCat.{u}} (Y : DoubleCat.Hom A.carrier K),
        (Monad.map A.act).comp (A.act.comp Y) = (μ A.carrier).comp (A.act.comp Y) := fun Y => by
      rw [← DoubleCat.Hom.comp_assoc, A.assoc, DoubleCat.Hom.comp_assoc]
    have hn : ∀ {K : DoubleCat.{u}} (Y : DoubleCat.Hom (T A.carrier) K),
        (Monad.map (Monad.map i)).comp ((μ A.carrier).comp Y)
          = (μ X).comp ((Monad.map i).comp Y) := fun Y => by
      rw [← DoubleCat.Hom.comp_assoc, μ_natural, DoubleCat.Hom.comp_assoc]
    rw [map_comp, map_comp]
    simp only [DoubleCat.Hom.comp_assoc]
    rw [hm, ha, hn]

theorem αβ_dbl (Q : SqSig.{u}) :
    (FreeIso.α Q).dbl.comp (FreeIso.β Q).dbl = DoubleCat.Hom.id (FreeIso.FS Q).dbl := by
  rw [← StaircaseCat.Hom.dbl_comp, (FreeIso.iso Q).1, StaircaseCat.Hom.dbl_id]

theorem βα_dbl (Q : SqSig.{u}) :
    (FreeIso.β Q).dbl.comp (FreeIso.α Q).dbl = DoubleCat.Hom.id (FreeIso.FD Q).dbl := by
  rw [← StaircaseCat.Hom.dbl_comp, (FreeIso.iso Q).2, StaircaseCat.Hom.dbl_id]

/-- `U_dbl F_sig Q`, the squares of the free staircase category on a
signature of squares, with the composites it gets from
`F_dbl (Free_dbl Q) ≅ F_sig Q`. -/
@[reducible] noncomputable def freeSq (Q : SqSig.{u}) : Alg.{u} :=
  transport (free (FreeSq.free Q)) (FreeIso.α Q).dbl (FreeIso.β Q).dbl (αβ_dbl Q) (βα_dbl Q)

/-- The generators of `freeSq Q`: the free double category on `Q` into the
squares of the free staircase category. -/
noncomputable def gen (Q : SqSig.{u}) : DoubleCat.Hom (FreeSq.free Q) (freeSq Q).carrier :=
  (FreeDbl.unit (FreeSq.free Q)).comp (FreeIso.β Q).dbl

/-- `U_dbl F_sig Q` is the free algebra on `Q`: a map of signatures of
squares from `Q` into an algebra `A` is the restriction to the generators of
exactly one morphism of algebras `freeSq Q → A`. -/
theorem freeSq_universal (Q : SqSig.{u}) (A : Alg.{u}) (m : SqSig.Map Q A.carrier) :
    ∃ h : Hom (freeSq Q) A, FreeSq.transpose ((gen Q).comp h.map) = m
      ∧ ∀ h' : Hom (freeSq Q) A, FreeSq.transpose ((gen Q).comp h'.map) = m → h'.map = h.map := by
  let i := (FreeIso.α Q).dbl
  let j := (FreeIso.β Q).dbl
  have hji : j.comp i = DoubleCat.Hom.id (T (FreeSq.free Q)) := βα_dbl Q
  have hij : i.comp j = DoubleCat.Hom.id (FreeIso.FS Q).dbl := αβ_dbl Q
  let k := lift A (FreeSq.lift m)
  have hk := free_universal A (FreeSq.lift m)
  refine ⟨⟨i.comp k.map, ?_⟩, ?_, fun h' e => ?_⟩
  · show ((Monad.map i).comp ((μ (FreeSq.free Q)).comp j)).comp (i.comp k.map) = _
    rw [DoubleCat.Hom.comp_assoc, DoubleCat.Hom.comp_assoc, ← DoubleCat.Hom.comp_assoc j, hji,
      DoubleCat.Hom.id_comp, k.comm, ← DoubleCat.Hom.comp_assoc, ← map_comp]
  · show FreeSq.transpose (((FreeDbl.unit _).comp j).comp (i.comp k.map)) = m
    rw [DoubleCat.Hom.comp_assoc, ← DoubleCat.Hom.comp_assoc j, hji, DoubleCat.Hom.id_comp, hk.1,
      FreeSq.transpose_lift]
  · have c : ((Monad.map i).comp ((μ (FreeSq.free Q)).comp j)).comp h'.map
        = (Monad.map h'.map).comp A.act := h'.comm
    let k' : Hom (free (FreeSq.free Q)) A := ⟨j.comp h'.map, by
      show (μ (FreeSq.free Q)).comp (j.comp h'.map) = (Monad.map (j.comp h'.map)).comp A.act
      rw [map_comp, DoubleCat.Hom.comp_assoc, ← c, ← DoubleCat.Hom.id_comp
        ((μ (FreeSq.free Q)).comp (j.comp h'.map)), ← map_id, ← hji, map_comp]
      simp only [DoubleCat.Hom.comp_assoc]⟩
    have e' : (FreeDbl.unit (FreeSq.free Q)).comp k'.map = FreeSq.lift m := by
      show (FreeDbl.unit _).comp (j.comp h'.map) = _
      rw [← DoubleCat.Hom.comp_assoc, ← FreeSq.lift_transpose ((FreeDbl.unit _ ).comp _ |>.comp _)]
      · exact congrArg FreeSq.lift e
    have hk' := hk.2 k' e'
    show h'.map = i.comp k.map
    rw [← DoubleCat.Hom.id_comp h'.map, ← hij, DoubleCat.Hom.comp_assoc]
    exact congrArg i.comp hk'

end Alg

end DisCoLean.Double
