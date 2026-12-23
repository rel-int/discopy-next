import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.NatIso
import DisCoLean.Lawvere.Graphic

/-! # Reflexive graphs are the right actions of `Δ₁`

Lawvere, *Display of graphics and their applications* (1989), §I: the category of reflexive
graphs is equivalent to the category of right actions of the three-element monoid
`Δ₁ = {1, ∂₀, ∂₁}`, with equivariant maps. A reflexive graph acts on its edges by
`e ∂₀ = refl (src e)` and `e ∂₁ = refl (tgt e)`; an action is the reflexive graph whose edges are
its elements and whose points are the elements fixed by `∂₀`. -/

open CategoryTheory

open scoped RightActions

universe u

namespace DisCoLean.Lawvere.Graphic

namespace ReflGraph

/-- A map of reflexive graphs: maps of points and edges preserving source, target and loops. -/
@[ext]
structure Hom (G H : ReflGraph.{u}) where
  /-- On points. -/
  fV : G.V → H.V
  /-- On edges. -/
  fE : G.E → H.E
  src : ∀ e, H.src (fE e) = fV (G.src e)
  tgt : ∀ e, H.tgt (fE e) = fV (G.tgt e)
  refl : ∀ v, fE (G.refl v) = H.refl (fV v)

instance : Category ReflGraph.{u} where
  Hom := Hom
  id G := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.fV ∘ f.fV, g.fE ∘ f.fE, fun e => by simp [g.src, f.src],
    fun e => by simp [g.tgt, f.tgt], fun v => by simp [f.refl, g.refl]⟩

theorem hom_ext {G H : ReflGraph.{u}} {f g : G ⟶ H} (hV : f.fV = g.fV) (hE : f.fE = g.fE) :
    f = g :=
  Hom.ext hV hE

@[simp] theorem id_fV (G : ReflGraph.{u}) : (𝟙 G : G ⟶ G).fV = id := rfl
@[simp] theorem id_fE (G : ReflGraph.{u}) : (𝟙 G : G ⟶ G).fE = id := rfl
@[simp] theorem comp_fV {G H K : ReflGraph.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).fV = g.fV ∘ f.fV := rfl
@[simp] theorem comp_fE {G H K : ReflGraph.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).fE = g.fE ∘ f.fE := rfl

/-- The right action of `Δ₁` on the edges. -/
instance mulAction (G : ReflGraph.{u}) : MulAction Delta1ᵐᵒᵖ G.E where
  smul a e := G.act e a.unop
  one_smul e := G.act_one e
  mul_smul a b e := G.act_mul e b.unop a.unop

theorem smul_eq (G : ReflGraph.{u}) (e : G.E) (a : Delta1) : e <• a = G.act e a := rfl

theorem Hom.act {G H : ReflGraph.{u}} (f : G ⟶ H) (e : G.E) (a : Delta1) :
    f.fE (G.act e a) = H.act (f.fE e) a := by
  cases a
  · rfl
  · show f.fE (G.refl (G.src e)) = H.refl (H.src (f.fE e))
    rw [f.refl, f.src]
  · show f.fE (G.refl (G.tgt e)) = H.refl (H.tgt (f.fE e))
    rw [f.refl, f.tgt]

end ReflGraph

/-- A right action of `Δ₁`. -/
structure DeltaSet where
  /-- The elements. -/
  X : Type u
  [act : MulAction Delta1ᵐᵒᵖ X]

attribute [instance] DeltaSet.act

namespace DeltaSet

/-- An equivariant map. -/
@[ext]
structure Hom (A B : DeltaSet.{u}) where
  /-- The underlying map. -/
  f : A.X → B.X
  eqv : ∀ x (a : Delta1), f (x <• a) = f x <• a

instance : Category DeltaSet.{u} where
  Hom := Hom
  id A := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.f ∘ f.f, fun x a => by simp [f.eqv, g.eqv]⟩

theorem hom_ext {A B : DeltaSet.{u}} {f g : A ⟶ B} (h : f.f = g.f) : f = g := Hom.ext h

@[simp] theorem id_f (A : DeltaSet.{u}) : (𝟙 A : A ⟶ A).f = id := rfl
@[simp] theorem comp_f {A B C : DeltaSet.{u}} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).f = g.f ∘ f.f :=
  rfl

end DeltaSet

/-- A reflexive graph as a right action of `Δ₁` on its edges. -/
@[simps]
def toDeltaSet : ReflGraph.{u} ⥤ DeltaSet.{u} where
  obj G := ⟨G.E⟩
  map f := ⟨f.fE, fun e a => f.act e a⟩

/-- A right action of `Δ₁` as a reflexive graph: its points are the elements fixed by `∂₀`. -/
@[simps]
def ofDeltaSet : DeltaSet.{u} ⥤ ReflGraph.{u} where
  obj A := ReflGraph.ofAction A.X
  map φ :=
    { fV := fun v => ⟨φ.f v.1, by
        show φ.f v.1 <• Delta1.d0 = φ.f v.1
        rw [← φ.eqv]; exact congrArg φ.f v.2⟩
      fE := φ.f
      src := fun x => Subtype.ext (φ.eqv x _).symm
      tgt := fun x => Subtype.ext (φ.eqv x _).symm
      refl := fun _ => rfl }

/-- The unit: a reflexive graph is the graph of its action, its points being the loops. -/
def unitIso : 𝟭 ReflGraph.{u} ≅ toDeltaSet ⋙ ofDeltaSet :=
  NatIso.ofComponents
    (fun G =>
      { hom :=
          { fV := fun v => ⟨G.refl v, show G.act (G.refl v) .d0 = G.refl v by
              simp [ReflGraph.act, G.src_refl]⟩
            fE := id
            src := fun e => Subtype.ext rfl
            tgt := fun e => Subtype.ext rfl
            refl := fun _ => rfl }
        inv :=
          { fV := fun e => G.src e.1
            fE := id
            src := fun x => (G.src_refl (G.src x)).symm
            tgt := fun e => by
              show G.tgt e = G.src (G.refl (G.tgt e))
              rw [G.src_refl]
            refl := fun e => e.2.symm }
        hom_inv_id := ReflGraph.hom_ext (funext G.src_refl) rfl
        inv_hom_id := ReflGraph.hom_ext (funext fun e => Subtype.ext e.2) rfl })
    (fun f => ReflGraph.hom_ext (funext fun v => Subtype.ext (f.refl v).symm) rfl)

/-- The counit: an action is the action of its graph. -/
def counitIso : ofDeltaSet ⋙ toDeltaSet ≅ 𝟭 DeltaSet.{u} :=
  NatIso.ofComponents
    (fun A =>
      { hom := ⟨id, fun x a => ReflGraph.act_ofAction A.X x a⟩
        inv := ⟨id, fun x a => (ReflGraph.act_ofAction A.X x a).symm⟩
        hom_inv_id := DeltaSet.hom_ext rfl
        inv_hom_id := DeltaSet.hom_ext rfl })
    (fun _ => DeltaSet.hom_ext rfl)

/-- §I: the category of reflexive graphs is equivalent to that of right actions of `Δ₁`. -/
def reflGraphEquivalence : ReflGraph.{u} ≌ DeltaSet.{u} :=
  CategoryTheory.Equivalence.mk toDeltaSet ofDeltaSet unitIso counitIso

end DisCoLean.Lawvere.Graphic
