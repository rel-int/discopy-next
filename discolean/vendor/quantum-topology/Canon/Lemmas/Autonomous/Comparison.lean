/-
The comparison isomorphisms of a strong monoidal functor between rigid monoidal categories on
the values of object terms.
-/
import Canon.Autonomous.Free
import Canon.Lemmas.CategoryTheory.ExactPairingHom

/-!
# Comparison isomorphisms on object terms

A strong monoidal functor `F` between rigid monoidal categories, with isomorphisms
`F (ρ a) ≅ σ a` on the variables, has a canonical isomorphism `F ⟦t⟧ ≅ ⟦t⟧` for every object
term `t` (`compIso`).  The family `φ` in `Interpretation.IsComparison` is this family, determined
by its values on the variables (`Interpretation.isComparison_iff`), and a family of morphisms
between two such functors which is compatible with the tensor structure and natural at the
evaluations of the chosen duals matches the comparison isomorphisms as soon as it matches them
on the variables (`compIso_comp_of_family`).  Comparisons compose
(`Interpretation.IsComparison.comp`).
-/

universe u u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {α : Type u} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The comparison isomorphisms `F ⟦t⟧ ≅ ⟦t⟧` of a strong monoidal functor `F` between rigid
monoidal categories, for the object terms `t`, extending given isomorphisms on the variables:
the unit and tensor comparisons of `F` on the unit and on tensor products, and on a dual the
isomorphism induced on the dual partners by the image under `F` of the chosen exact pairing and
the chosen exact pairing of the target. -/
def compIso (F : C ⥤ D) [F.Monoidal] {ρ : α → C} {σ : α → D} (e : ∀ a, F.obj (ρ a) ≅ σ a) :
    ∀ t : ObjTerm α, F.obj (t.eval ρ) ≅ t.eval σ
  | .var a => e a
  | .unit => (Functor.Monoidal.εIso F).symm
  | .tensor s t => (Functor.Monoidal.μIso F (s.eval ρ) (t.eval ρ)).symm ≪≫
      (compIso F e s ⊗ᵢ compIso F e t)
  | .leftDual t =>
      Functor.Monoidal.mapMateIso F (X := (ᘁ(t.eval ρ) : C)) (Y := t.eval ρ)
        (A := (ᘁ(t.eval σ) : D)) (B := t.eval σ) (compIso F e t)
  | .rightDual t =>
      Functor.Monoidal.mapRightMateIso F (X := t.eval ρ) (Y := (t.eval ρ)ᘁ)
        (A := t.eval σ) (B := (t.eval σ)ᘁ) (compIso F e t)

/-- A strong monoidal functor `F` carries the interpretation `i` to the interpretation `j` up to
the isomorphisms `φ` exactly when `φ` is the family of comparison isomorphisms extending its
values on the variables and it turns `F (i f)` into `j f` for every morphism variable `f`. -/
theorem Interpretation.isComparison_iff {S : Signature.{u}} (i : Interpretation S C)
    (F : C ⥤ D) [F.Monoidal] (j : Interpretation S D)
    (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj) :
    i.IsComparison F j φ ↔ (∀ t, φ t = compIso F (fun a => φ (.var a)) t) ∧
      ∀ f, F.map (i.hom f) ≫ (φ (S.cod f)).hom = (φ (S.dom f)).hom ≫ j.hom f := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun t => ?_, h5⟩
    induction t with
    | var a => rfl
    | unit => exact h1
    | tensor s t ihs iht =>
      exact (h2 s t).trans (congrArg₂
        (fun x y => (Functor.Monoidal.μIso F (s.eval i.obj) (t.eval i.obj)).symm ≪≫ (x ⊗ᵢ y))
        ihs iht)
    | leftDual t ih =>
      exact Iso.ext (Functor.Monoidal.eq_mapMateIso_hom_of_μ_comp_map_evaluation F
        (X := (ᘁ(t.eval i.obj) : C)) (Y := t.eval i.obj) (A := (ᘁ(t.eval j.obj) : D))
        (B := t.eval j.obj) (compIso F (fun a => φ (.var a)) t) (φ (.leftDual t)).hom
        (ih ▸ h4 t))
    | rightDual t ih =>
      exact Iso.ext (Functor.Monoidal.eq_mapRightMateIso_hom_of_μ_comp_map_evaluation F
        (X := t.eval i.obj) (Y := (t.eval i.obj)ᘁ) (A := t.eval j.obj)
        (B := (t.eval j.obj)ᘁ) (compIso F (fun a => φ (.var a)) t) (φ (.rightDual t)).hom
        (ih ▸ h3 t))
  · rintro ⟨hφ, h5⟩
    refine ⟨hφ _, fun s t => ?_, fun t => ?_, fun t => ?_, h5⟩
    · exact (hφ (.tensor s t)).trans (congrArg₂
        (fun x y => (Functor.Monoidal.μIso F (s.eval i.obj) (t.eval i.obj)).symm ≪≫ (x ⊗ᵢ y))
        (hφ s).symm (hφ t).symm)
    · rw [hφ (.rightDual t), hφ t]
      exact Functor.Monoidal.μ_comp_map_evaluation_eq_mapRightMateIso F
        (X := t.eval i.obj) (Y := (t.eval i.obj)ᘁ) (A := t.eval j.obj) (B := (t.eval j.obj)ᘁ)
        (compIso F (fun a => φ (.var a)) t)
    · rw [hφ (.leftDual t), hφ t]
      exact Functor.Monoidal.μ_comp_map_evaluation_eq_mapMateIso F
        (X := (ᘁ(t.eval i.obj) : C)) (Y := t.eval i.obj) (A := (ᘁ(t.eval j.obj) : D))
        (B := t.eval j.obj) (compIso F (fun a => φ (.var a)) t)

/-- Let `a` be a monoidal family between two strong monoidal functors `F` and `G` which is
natural at the evaluations of the chosen left and right duals, and which matches given
isomorphisms of the values of `F` and `G` on the variables.  Then it matches their comparison
isomorphisms on all object terms. -/
theorem compIso_comp_of_family {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    {a : ∀ X, F.obj X ⟶ G.obj X} (ha : IsMonoidalFamily a)
    (hr : ∀ X : C, F.map (ε_ X Xᘁ) ≫ a (𝟙_ C) = a (Xᘁ ⊗ X) ≫ G.map (ε_ X Xᘁ))
    (hl : ∀ X : C, F.map (ε_ (ᘁX) X) ≫ a (𝟙_ C) = a (X ⊗ ᘁX) ≫ G.map (ε_ (ᘁX) X))
    {ρ : α → C} {σ : α → D} (eF : ∀ x, F.obj (ρ x) ≅ σ x) (eG : ∀ x, G.obj (ρ x) ≅ σ x)
    (he : ∀ x, a (ρ x) ≫ (eG x).hom = (eF x).hom) (t : ObjTerm α) :
    a (t.eval ρ) ≫ (compIso G eG t).hom = (compIso F eF t).hom := by
  induction t with
  | var x => exact he x
  | unit =>
    change a (𝟙_ C) ≫ η G = η F
    rw [ha.app_unit]
    simp
  | tensor s t ihs iht =>
    change a (s.eval ρ ⊗ t.eval ρ) ≫ δ G _ _ ≫
        ((compIso G eG s).hom ⊗ₘ (compIso G eG t).hom) =
      δ F _ _ ≫ ((compIso F eF s).hom ⊗ₘ (compIso F eF t).hom)
    rw [reassoc_of% ha.app_tensor_comp_δ, tensorHom_comp_tensorHom, ihs, iht]
  | leftDual t ih =>
    exact ha.app_comp_mapMateIso (X := (ᘁ(t.eval ρ) : C)) (Y := t.eval ρ)
      (A := (ᘁ(t.eval σ) : D)) (B := t.eval σ) (hl _) _ _ ih
  | rightDual t ih =>
    exact ha.app_comp_mapRightMateIso (X := t.eval ρ) (Y := (t.eval ρ)ᘁ)
      (A := t.eval σ) (B := (t.eval σ)ᘁ) (hr _) _ _ ih

omit [RigidCategory C] [RigidCategory D] in
/-- Two strong monoidal functors that carry a pairing to a pairing, each up to given morphisms
on the two partners, do so in composition. -/
private theorem μ_comp_map_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    (F : C ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal] {X Y : C} {X' Y' : D} {X'' Y'' : E}
    (e : X ⊗ Y ⟶ 𝟙_ C) (e' : X' ⊗ Y' ⟶ 𝟙_ D) (e'' : X'' ⊗ Y'' ⟶ 𝟙_ E)
    (a : F.obj X ⟶ X') (b : F.obj Y ⟶ Y') (a' : G.obj X' ⟶ X'') (b' : G.obj Y' ⟶ Y'')
    (h : μ F X Y ≫ F.map e = (a ⊗ₘ b) ≫ e' ≫ ε F)
    (h' : μ G X' Y' ≫ G.map e' = (a' ⊗ₘ b') ≫ e'' ≫ ε G) :
    μ (F ⋙ G) X Y ≫ (F ⋙ G).map e =
      ((G.map a ≫ a') ⊗ₘ (G.map b ≫ b')) ≫ e'' ≫ ε (F ⋙ G) := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_ε, Functor.comp_map, Category.assoc,
    ← G.map_comp, h, G.map_comp, G.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc,
    reassoc_of% h', tensorHom_comp_tensorHom_assoc]

/-- Comparisons compose: if `F` carries the interpretation `i` to `j` up to the isomorphisms `φ`
and `G` carries `j` to `k` up to `ψ`, then `F ⋙ G` carries `i` to `k` up to the composites
`G (φ t) ≫ ψ t`. -/
theorem Interpretation.IsComparison.comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [RigidCategory E] {S : Signature.{u}} {i : Interpretation S C} {j : Interpretation S D}
    {k : Interpretation S E} {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal]
    {φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval i.obj) ≅ t.eval j.obj}
    {ψ : ∀ t : ObjTerm S.Obj, G.obj (t.eval j.obj) ≅ t.eval k.obj}
    (hφ : i.IsComparison F j φ) (hψ : j.IsComparison G k ψ) :
    i.IsComparison (F ⋙ G) k (fun t => G.mapIso (φ t) ≪≫ ψ t) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hφ
  obtain ⟨g1, g2, g3, g4, g5⟩ := hψ
  refine ⟨?_, fun s t => ?_, fun t => ?_, fun t => ?_, fun f => ?_⟩
  · change G.mapIso (φ ObjTerm.unit) ≪≫ ψ ObjTerm.unit = _
    rw [f1, g1]
    ext
    exact (Functor.OplaxMonoidal.comp_η F G).symm
  · change G.mapIso (φ (ObjTerm.tensor s t)) ≪≫ ψ (ObjTerm.tensor s t) = _
    rw [f2, g2]
    ext
    change G.map (δ F _ _ ≫ ((φ s).hom ⊗ₘ (φ t).hom)) ≫ δ G _ _ ≫ ((ψ s).hom ⊗ₘ (ψ t).hom) =
      δ (F ⋙ G) _ _ ≫ ((G.map (φ s).hom ≫ (ψ s).hom) ⊗ₘ (G.map (φ t).hom ≫ (ψ t).hom))
    rw [Functor.OplaxMonoidal.comp_δ, ← tensorHom_comp_tensorHom, G.map_comp, Category.assoc,
      Category.assoc, Functor.OplaxMonoidal.δ_natural_assoc]
  · exact μ_comp_map_comp F G _ _ _ _ _ _ _ (f3 t) (g3 t)
  · exact μ_comp_map_comp F G _ _ _ _ _ _ _ (f4 t) (g4 t)
  · change G.map (F.map (i.hom f)) ≫ G.map (φ (S.cod f)).hom ≫ (ψ (S.cod f)).hom =
      (G.map (φ (S.dom f)).hom ≫ (ψ (S.dom f)).hom) ≫ k.hom f
    rw [← G.map_comp_assoc, f5, G.map_comp_assoc, g5, Category.assoc]

end Autonomous
