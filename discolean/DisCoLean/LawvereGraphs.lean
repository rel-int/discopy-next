import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.IsConnected
import Mathlib.Tactic.FinCases

/-! # Categories of spaces may not be generalised spaces

The axioms and propositions of F. William Lawvere, *Categories of spaces may not be generalized
spaces as exemplified by directed graphs* (1986,
[TAC Reprints 9](http://www.tac.mta.ca/tac/reprints/articles/9/tr9.pdf)), pages 3 to 6.

A topos `E` over `S` comes with the inverse and direct images `Γ^* ⊣ Γ_*`, here `disc` and
`points`. Axiom 0 asks for a full and faithful right adjoint `Γ^!` of `Γ_*`, Axiom 1 for a left
adjoint `Γ_!` of `Γ^*` that preserves finite products, Axiom 2 for the truth-value object to be
connected, `Γ_! Ω ≅ 1`. Since a left adjoint is unique up to isomorphism, Axioms 1 and 2 are stated
together for one `Γ_!`.

The two graph toposes are presheaves: reflexive graphs on the monoid `Δ₁` of the three monotone
endomaps of `{0, 1}`, as the paper writes them, and irreflexive graphs on the parallel pair
`· ⇉ ·`. Their truth-value object is Mathlib's presheaf of sieves.

Proposition 2 (reflexive graphs satisfy Axioms 0 to 2, irreflexive graphs neither Axiom 0 nor
Axiom 1) and Proposition 3 (irreflexive graphs are the `L`-partite graphs) are proved here.
Proposition 1, that a localic topos does not satisfy both Axioms 1 and 2, is not: its core
`not_subsingleton_of_mono` is, and what remains is that a left exact `Γ_!` preserves
monomorphisms and that `1 + 1` embeds in `Ω`.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe w v v' u u'

namespace DisCoLean.LawvereGraphs

variable {E : Type u} {S : Type u'} [Category.{v} E] [Category.{v'} S]

/-- Axiom 0: `Γ_*` has a full and faithful right adjoint `Γ^!`, the codiscrete spaces, so that
`E ⟶ S` is local. -/
def Axiom0 (points : E ⥤ S) : Prop :=
  ∃ (codisc : S ⥤ E) (_ : points ⊣ codisc), codisc.Full ∧ codisc.Faithful

/-- Axiom 1: `Γ^*` has a left adjoint `Γ_!`, the components, and it preserves finite products. -/
def Axiom1 (disc : S ⥤ E) : Prop :=
  ∃ (pieces : E ⥤ S) (_ : pieces ⊣ disc), PreservesFiniteProducts pieces

/-- Axioms 1 and 2: a left adjoint `Γ_!` of `Γ^*` that preserves finite products and sends the
truth-value object `Ω` to a terminal object. -/
def Axioms12 (disc : S ⥤ E) (Ω : E) : Prop :=
  ∃ (pieces : E ⥤ S) (_ : pieces ⊣ disc), PreservesFiniteProducts pieces ∧
    Nonempty (IsTerminal (pieces.obj Ω))

/-- The proof of Proposition 1, for any category: a functor to sets that preserves the terminal
object, binary coproducts and monomorphisms cannot send `Ω` to a point when `1 + 1` embeds in `Ω`.
The paper takes the embedding of `2 = 1 + 1` as the pullback of `true` along the map classifying
it, and gets monomorphisms preserved from pullbacks. -/
theorem not_subsingleton_of_mono [HasTerminal E] [HasBinaryCoproduct (⊤_ E) (⊤_ E)] {Ω : E}
    (two : (⊤_ E) ⨿ (⊤_ E) ⟶ Ω) [Mono two] (F : E ⥤ Type w)
    [PreservesLimit (Functor.empty.{0} E) F] [PreservesColimit (pair (⊤_ E) (⊤_ E)) F]
    [F.PreservesMonomorphisms] : ¬Subsingleton (F.obj Ω) := by
  intro h
  have t : IsTerminal (F.obj (⊤_ E)) := isLimitOfHasTerminalOfPreservesLimit F
  have x : F.obj (⊤_ E) := (Types.isTerminalEquivUnique _ t).default
  have colim := isColimitOfHasBinaryCoproductOfPreservesColimit F (⊤_ E) (⊤_ E)
  obtain ⟨-, -, disjoint⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨colim⟩
  have inj : Function.Injective (F.map two) := (mono_iff_injective _).1 inferInstance
  have := inj (h.elim (F.map two (F.map coprod.inl x)) (F.map two (F.map coprod.inr x)))
  exact Set.disjoint_iff.1 disjoint.disjoint ⟨⟨x, rfl⟩, ⟨x, this.symm⟩⟩

/-! ## Graphs -/

/-- `Δ₁`, the monoid of the three monotone endomaps of `{0, 1}`. -/
def Δ₁ : Submonoid (Function.End (Fin 2)) where
  carrier := {f | Monotone f}
  mul_mem' hf hg := hf.comp hg
  one_mem' := monotone_id

/-- Reflexive graphs, `S^{Δ₁ᵒᵖ}`: right actions of `Δ₁`. A vertex is a fixed point of a constant;
the two constants give the source and target of an edge. -/
abbrev ReflexiveGraph := (SingleObj Δ₁)ᵒᵖ ⥤ Type

/-- Irreflexive graphs, `S^{· ⇉ ·}`, as presheaves on the parallel pair: edges at `one`, vertices
at `zero`, the two maps from edges to vertices the images of `left` and `right`. -/
abbrev IrreflexiveGraph := WalkingParallelPairᵒᵖ ⥤ Type

/-- The objects `X ⟶ B` with discrete fibres, page 6: the square from `Γ^* Γ_* X ⟶ X` to
`Γ^* Γ_* B ⟶ B` is a pullback. These form the topos `S(B)`. -/
def DiscreteFibres {disc : S ⥤ E} {points : E ⥤ S} (adj : disc ⊣ points) (B : E) :
    ObjectProperty (Over B) := fun f =>
  IsPullback (adj.counit.app f.left) (disc.map (points.map f.hom)) f.hom (adj.counit.app B)

instance : Fintype (Function.End (Fin 2)) := inferInstanceAs (Fintype (Fin 2 → Fin 2))
instance : DecidableEq (Function.End (Fin 2)) := inferInstanceAs (DecidableEq (Fin 2 → Fin 2))
instance : DecidablePred (· ∈ Δ₁) := fun f =>
  inferInstanceAs (Decidable (∀ a b : Fin 2, a ≤ b → f a ≤ f b))

/-- A product in `Δ₁` is the identity only when both factors are: the other two are constants. -/
theorem Δ₁.mul_eq_one : ∀ {x y : Δ₁}, x * y = 1 ↔ x = 1 ∧ y = 1 := by
  decide

/-- The graph `L` of Proposition 3: one vertex and one loop, the edge of `Δ[1]` with its two ends
identified. Its elements are the vertex `false` and the loop `true`; a constant sends both to the
vertex. -/
def L : ReflexiveGraph where
  obj _ := Bool
  map f := TypeCat.ofHom fun b => b && decide ((show Δ₁ from f.unop) = 1)
  map_id _ := by ext b; simp [SingleObj.id_as_one]
  map_comp f g := by
    ext b
    simp only [unop_comp, SingleObj.comp_as_mul]
    cases b
    · rfl
    · change decide _ = (decide _ && decide _)
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 Δ₁.mul_eq_one

/-! ## Reflexive graphs -/

/-- The constant endomap `i` of `{0, 1}`, an element of `Δ₁`: the vertex `i` of the edge. -/
def Δ₁.c (i : Fin 2) : Δ₁ := ⟨fun _ => i, fun _ _ _ => le_rfl⟩

/-- `c i`, as an endomorphism of the object of `SingleObj Δ₁`. -/
abbrev cHom (i : Fin 2) : SingleObj.star Δ₁ ⟶ SingleObj.star Δ₁ := Δ₁.c i

/-- `c i`, as an endomorphism of the object of `(SingleObj Δ₁)ᵒᵖ`. -/
abbrev cOp (i : Fin 2) : (op (SingleObj.star Δ₁) : (SingleObj Δ₁)ᵒᵖ) ⟶ op (SingleObj.star Δ₁) :=
  Quiver.Hom.op (show SingleObj.star Δ₁ ⟶ SingleObj.star Δ₁ from Δ₁.c i)

/-- A constant absorbs what follows it: `c i ∘ y = c i`. -/
theorem cOp_comp (i : Fin 2) (y : (op (SingleObj.star Δ₁) : (SingleObj Δ₁)ᵒᵖ) ⟶ op (SingleObj.star Δ₁)) :
    cOp i ≫ y = cOp i := rfl

/-- The codiscrete reflexive graph on a set `A`: an edge is a pair of vertices, `Fin 2 → A`. -/
def codisc : Type ⥤ ReflexiveGraph where
  obj A :=
    { obj := fun _ => Fin 2 → A
      map := fun f => TypeCat.ofHom fun x => x ∘ (f.unop : Δ₁).1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g := { app := fun _ => TypeCat.ofHom fun x i => g (x i) }

/-- The vertices of a reflexive graph (its sections) and the codiscrete graphs: `Γ_* ⊣ Γ^!`. -/
noncomputable def sectionsCodiscAdj :
    Functor.sectionsFunctor (SingleObj Δ₁)ᵒᵖ ⊣ codisc :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F A =>
        { toFun := fun g =>
            { app := fun _ => TypeCat.ofHom fun x i =>
                g ⟨fun _ => F.map (cOp i) x, fun f => by
                  dsimp only
                  rw [← ConcreteCategory.comp_apply, ← F.map_comp, cOp_comp]⟩
              naturality := fun _ _ f => by
                ext x; funext i
                change g ⟨_, _⟩ = g ⟨_, _⟩
                congr 1
                apply Subtype.ext; funext j
                change F.map (cOp i) (F.map f x) = F.map (f ≫ cOp i) x
                rw [F.map_comp, ConcreteCategory.comp_apply] }
          invFun := fun φ => TypeCat.ofHom fun s => φ.app (op (SingleObj.star Δ₁)) (s.1 _) 0
          left_inv := fun g => by
            ext s
            change g ⟨_, _⟩ = g s
            congr 1
            apply Subtype.ext; funext j
            exact s.2 (cOp 0)
          right_inv := fun φ => by
            ext j x; funext i
            obtain ⟨⟨⟩⟩ := j
            exact congrFun (NatTrans.naturality_apply φ (cOp i) x) 0 }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

instance : codisc.Faithful where
  map_injective {A B} g h e := by
    ext a
    exact congrFun (congrArg (fun φ : codisc.obj A ⟶ codisc.obj B =>
      φ.app (op (SingleObj.star Δ₁)) (fun _ => a)) e) 0

instance : codisc.Full where
  map_surjective {A B} φ := ⟨TypeCat.ofHom fun a => φ.app (op (SingleObj.star Δ₁)) (fun _ => a) 0, by
    ext j x; funext i
    obtain ⟨⟨⟩⟩ := j
    exact congrFun (NatTrans.naturality_apply φ (cOp i) x) 0⟩

/-- `(SingleObj Δ₁)ᵒᵖ` is sifted: in the comma category of the diagonal under `(a, b)`, the zigzag
`(a, b) ⟶ (a c₀, b c₀) ⟵ (1, b c₀) ⟶ (c₀, b c₀) ⟵ (c₀, 1) ⟶ (c₀, c₀)` joins every object to
`(c₀, c₀)`. -/
instance : IsSifted (SingleObj Δ₁)ᵒᵖ where
  nonempty := ⟨op (SingleObj.star Δ₁)⟩
  out d := by
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩ := d
    let mk : ∀ _ _ : (op (SingleObj.star Δ₁) : (SingleObj Δ₁)ᵒᵖ) ⟶ op (SingleObj.star Δ₁),
        StructuredArrow (op (SingleObj.star Δ₁), op (SingleObj.star Δ₁)) (Functor.diag (SingleObj Δ₁)ᵒᵖ) :=
      fun a b => StructuredArrow.mk (Y := op (SingleObj.star Δ₁)) (a, b)
    have step : ∀ a b h, Zag (mk a b) (mk (a ≫ h) (b ≫ h)) := fun a b h =>
      Or.inl ⟨StructuredArrow.homMk h rfl⟩
    have base : ∀ X, Zigzag X (mk (cOp 0) (cOp 0)) := by
      intro X
      obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, ⟨a, b⟩⟩ := X
      have s1 := step a b (cOp 0)
      have s2 : Zag (mk (a ≫ cOp 0) (b ≫ cOp 0)) (mk (𝟙 _) (b ≫ cOp 0)) :=
        (step (𝟙 _) (b ≫ cOp 0) (a ≫ cOp 0)).symm
      have s3 := step (𝟙 _) (b ≫ cOp 0) (cOp 0)
      have s4 : Zag (mk (cOp 0) (b ≫ cOp 0)) (mk (cOp 0) (𝟙 _)) :=
        (step (cOp 0) (𝟙 _) (b ≫ cOp 0)).symm
      have s5 := step (cOp 0) (𝟙 _) (cOp 0)
      exact (Relation.ReflTransGen.single s1).tail s2 |>.tail s3 |>.tail s4 |>.tail s5
    exact @zigzag_isConnected _ _ ⟨mk (cOp 0) (cOp 0)⟩ fun X Y => (base X).trans (zigzag_symm.symm _ _ (base Y))

/-- The sieve `{c₀}`: it pulls back to `⊤` along `c₀` and to `⊥` along `c₁`. -/
def sieveC0 : Sieve (SingleObj.star Δ₁) where
  arrows _ f := f = cHom 0
  downward_closed {_ _ f} hf g := by
    change f = _ at hf
    subst hf
    rfl

/-- The truth values of reflexive graphs are connected. -/
theorem sieves_unique : Nonempty (Unique (colim.obj (Functor.sieves (SingleObj Δ₁)))) := by
  classical
  set F := Functor.sieves (SingleObj Δ₁)
  have hc : ∀ (S : F.obj (op (SingleObj.star Δ₁))),
      colimit.ι F _ S = colimit.ι F _ (F.map (cOp 0) S) := fun S =>
    Types.colimit_sound (F := F) (cOp 0) rfl
  have hpull : ∀ (S : Sieve (SingleObj.star Δ₁)) (i : Fin 2),
      @Eq (Sieve (SingleObj.star Δ₁)) (F.map (cOp i) S) (if S.arrows (cHom i) then ⊤ else ⊥) :=
    fun S i => by
    apply Sieve.ext; intro _ g
    change S.arrows (cHom i) ↔ _
    split_ifs with h
    · exact iff_of_true h trivial
    · exact iff_of_false h id
  have h1 : ¬sieveC0.arrows (cHom 1) := fun h => by
    have := congrArg (fun f : Δ₁ => f.1 0) h
    exact absurd this (by decide)
  have e0 : colimit.ι F (op (SingleObj.star Δ₁)) sieveC0 =
      colimit.ι F (op (SingleObj.star Δ₁)) (⊤ : Sieve (SingleObj.star Δ₁)) :=
    (Types.colimit_sound (F := F) (x := sieveC0) (cOp 0) rfl).trans
      (congrArg (colimit.ι F (op (SingleObj.star Δ₁))) ((hpull sieveC0 0).trans (by simp; rfl)))
  have e1 : colimit.ι F (op (SingleObj.star Δ₁)) sieveC0 =
      colimit.ι F (op (SingleObj.star Δ₁)) (⊥ : Sieve (SingleObj.star Δ₁)) :=
    (Types.colimit_sound (F := F) (x := sieveC0) (cOp 1) rfl).trans
      (congrArg (colimit.ι F (op (SingleObj.star Δ₁))) ((hpull sieveC0 1).trans (by simp [h1])))
  have htb := e0.symm.trans e1
  refine ⟨⟨⟨colimit.ι F (op (SingleObj.star Δ₁)) (⊤ : Sieve (SingleObj.star Δ₁))⟩, fun x => ?_⟩⟩
  obtain ⟨⟨⟨⟩⟩, S, rfl⟩ := Types.jointly_surjective' x
  change colimit.ι F (op (SingleObj.star Δ₁)) S = _
  refine (hc S).trans ?_
  have := hpull S 0
  by_cases h : S.arrows (cHom 0)
  · exact congrArg (colimit.ι F (op (SingleObj.star Δ₁))) (this.trans (by simp [h]))
  · exact (congrArg (colimit.ι F (op (SingleObj.star Δ₁))) (this.trans (by simp [h]))).trans
      htb.symm

/-- Proposition 2, reflexive graphs: Axiom 0 (`lim`, the vertices, has a full and faithful right
adjoint, the codiscrete graphs) and Axioms 1 and 2 (`colim`, the components, is left adjoint to the
constant functor, preserves finite products since `Δ₁ᵒᵖ` is sifted, and makes the five-element `Ω`
connected). -/
theorem reflexive_axioms :
    Axiom0 (lim : ReflexiveGraph ⥤ Type) ∧
      Axioms12 (Functor.const (SingleObj Δ₁)ᵒᵖ : Type ⥤ ReflexiveGraph)
        (Functor.sieves (SingleObj Δ₁)) :=
  ⟨⟨codisc, sectionsCodiscAdj.ofNatIsoLeft (Types.limNatIsoSectionsFunctor).symm, inferInstance,
      inferInstance⟩,
    ⟨colim, colimConstAdj, inferInstance,
      ⟨(Types.isTerminalEquivUnique _).symm sieves_unique.some⟩⟩⟩

/-- The edge, the irreflexive graph represented by `one`: two vertices `left` and `right`. -/
abbrev Y1 : IrreflexiveGraph := yoneda.obj WalkingParallelPair.one

/-- A map from the components of the edge to `Bool` is constant: the edge is connected. -/
theorem const_of_adj {pieces : IrreflexiveGraph ⥤ Type}
    (adj : pieces ⊣ Functor.const WalkingParallelPairᵒᵖ) (g : pieces.obj Y1 ⟶ Bool) (a b : pieces.obj Y1) :
    g a = g b := by
  set v := yonedaEquiv (adj.homEquiv _ _ g)
  have h : ∀ h : pieces.obj Y1 ⟶ Bool, yonedaEquiv (adj.homEquiv _ _ h) = h (yonedaEquiv (adj.unit.app Y1)) := by
    intro h; simp [Adjunction.homEquiv_unit, yonedaEquiv]
  have e : g = TypeCat.ofHom (fun _ => v) := by
    apply (adj.homEquiv _ _).injective
    apply yonedaEquiv.injective
    rw [h, h]; simp [v, h]
  rw [e]; rfl

theorem subsingleton_of_adj {pieces : IrreflexiveGraph ⥤ Type}
    (adj : pieces ⊣ Functor.const WalkingParallelPairᵒᵖ) : Subsingleton (pieces.obj Y1) := by
  classical
  refine ⟨fun a b => ?_⟩
  have := const_of_adj adj (TypeCat.ofHom fun x => decide (x = a)) a b
  simpa [eq_comm] using this

/-- `(left, right)`, as a test on pairs of morphisms of the parallel pair. -/
def isLR : {a b : WalkingParallelPair} → WalkingParallelPairHom a b → WalkingParallelPairHom a b → Bool
  | _, _, .left, .right => true
  | _, _, _, _ => false

/-- The vertex `(left, right)` of the product of two edges: the one vertex of its own component. -/
def corner : Y1 ⊗ Y1 ⟶ (Functor.const WalkingParallelPairᵒᵖ).obj Bool where
  app j := TypeCat.ofHom fun p => isLR p.1 p.2
  naturality := by
    rintro ⟨i⟩ ⟨j⟩ ⟨f⟩
    ext ⟨x, y⟩
    cases f <;> cases x <;> cases y <;> rfl

/-- Proposition 2, half of the irreflexive case: the components functor does not preserve
products, since the product of two edges has three components. -/
theorem irreflexive_not_axiom1 :
    ¬Axiom1 (Functor.const WalkingParallelPairᵒᵖ : Type ⥤ IrreflexiveGraph) := by
  rintro ⟨pieces, adj, hp⟩
  have := subsingleton_of_adj adj
  have e := prodComparisonIso pieces Y1 Y1
  have sub : Subsingleton (pieces.obj (Y1 ⊗ Y1)) := by
    refine ⟨fun a b => ?_⟩
    have : e.hom a = e.hom b := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simpa using congrArg e.inv this
  have hg : ∀ x : (Y1 ⊗ Y1).obj (op WalkingParallelPair.zero),
      ((adj.homEquiv _ _).symm corner) ((adj.unit.app (Y1 ⊗ Y1)).app _ x) = corner.app _ x := by
    intro x
    have := congrArg (fun φ => φ.app (op WalkingParallelPair.zero) x)
      ((adj.homEquiv _ _).apply_symm_apply corner)
    rw [Adjunction.homEquiv_unit] at this
    exact this
  have h1 := hg (WalkingParallelPairHom.left, WalkingParallelPairHom.right)
  have h2 := hg (WalkingParallelPairHom.left, WalkingParallelPairHom.left)
  rw [@Subsingleton.elim (pieces.obj (Y1 ⊗ Y1)) sub ((adj.unit.app (Y1 ⊗ Y1)).app _
      (WalkingParallelPairHom.left, WalkingParallelPairHom.right))
    ((adj.unit.app (Y1 ⊗ Y1)).app _ (WalkingParallelPairHom.left, WalkingParallelPairHom.left)),
    h2] at h1
  exact absurd h1 (by decide)

/-- `lim`, the loops of an irreflexive graph, has no right adjoint at all: the edge maps onto the
loop by an epimorphism, which `lim` sends to `∅ ⟶ 1`. -/
theorem irreflexive_lim_not_isLeftAdjoint : ¬(lim : IrreflexiveGraph ⥤ Type).IsLeftAdjoint := by
  intro
  have := Functor.preservesEpimorphisms_of_adjunction
    (Adjunction.ofIsLeftAdjoint (lim : IrreflexiveGraph ⥤ Type))
  let f : Y1 ⟶ (Functor.const WalkingParallelPairᵒᵖ).obj PUnit :=
    { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
  have : ∀ X, Epi (f.app X) := fun X => (epi_iff_surjective _).2 fun _ => by
    obtain ⟨j⟩ := X
    cases j
    exacts [⟨WalkingParallelPairHom.left, rfl⟩, ⟨𝟙 _, rfl⟩]
  have : Epi f := NatTrans.epi_of_epi_app f
  obtain ⟨x, -⟩ := (epi_iff_surjective (lim.map f)).1 inferInstance
    ((Types.limitEquivSections _).symm ⟨fun _ => PUnit.unit, fun _ => rfl⟩)
  set s := Types.limitEquivSections Y1 x
  have h1 := s.2 (Quiver.Hom.op (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one))
  have h2 := s.2 (Quiver.Hom.op (WalkingParallelPairHom.right : WalkingParallelPair.zero ⟶ WalkingParallelPair.one))
  have h := h1.trans h2.symm
  generalize s.1 (op WalkingParallelPair.one) = g at h
  cases g
  have h' : (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ _) = .right := h
  cases h'

/-- Proposition 2, the other half: `lim` has no full and faithful right adjoint, since it has no
right adjoint (`irreflexive_lim_not_isLeftAdjoint`). -/
theorem irreflexive_not_axiom0 : ¬Axiom0 (lim : IrreflexiveGraph ⥤ Type) := by
  rintro ⟨R, adj, -, -⟩
  exact irreflexive_lim_not_isLeftAdjoint adj.isLeftAdjoint

/-- Proposition 2, irreflexive graphs satisfy neither Axiom 0 nor Axiom 1. -/
theorem irreflexive_not_axioms :
    ¬Axiom0 (lim : IrreflexiveGraph ⥤ Type) ∧
      ¬Axiom1 (Functor.const WalkingParallelPairᵒᵖ : Type ⥤ IrreflexiveGraph) :=
  ⟨irreflexive_not_axiom0, irreflexive_not_axiom1⟩

/-! ## Proposition 3 -/

theorem Δ₁.cases (f : Δ₁) : f = 1 ∨ f = Δ₁.c 0 ∨ f = Δ₁.c 1 := by revert f; decide

/-- The action of `f ∈ Δ₁` on a reflexive graph. -/
abbrev act (E : ReflexiveGraph) (f : Δ₁) :
    E.obj (op (SingleObj.star Δ₁)) ⟶ E.obj (op (SingleObj.star Δ₁)) :=
  E.map (Quiver.Hom.op (show SingleObj.star Δ₁ ⟶ SingleObj.star Δ₁ from f))

/-- A constant sends both elements of `L` to its vertex. -/
theorem L_act_c (i : Fin 2) (b : Bool) : act L (Δ₁.c i) b = false := by
  fin_cases i <;> cases b <;> rfl

/-- The square of discrete fibres over `L` says that an element over the vertex of `L` is a vertex:
every map of `Δ₁` fixes it. -/
theorem discreteFibres_iff (X : Over L) :
    DiscreteFibres (constLimAdj (J := (SingleObj Δ₁)ᵒᵖ) (C := Type)) L X ↔
      ∀ e, X.hom.app (op (SingleObj.star Δ₁)) e = false → ∀ f : Δ₁, act X.left f e = e := by
  let s0 : limit L := (Types.limitEquivSections L).symm ⟨fun _ => false, fun _ => rfl⟩
  have hs0 : limit.π L (op (SingleObj.star Δ₁)) s0 = false :=
    Types.limitEquivSections_symm_apply _ _ _
  have hL : ∀ s : limit L, limit.π L (op (SingleObj.star Δ₁)) s = false := fun s => by
    rw [← limit.w_apply L (cOp 0) s]; exact L_act_c 0 _
  constructor
  · intro h e he f
    obtain ⟨-, -, hp⟩ := (Types.isPullback_iff _ _ _ _).1 (h.app (op (SingleObj.star Δ₁)))
    obtain ⟨x, hx, -⟩ := hp e s0 (he.trans hs0.symm)
    rw [← hx]
    exact limit.w_apply X.left _ x
  · intro h
    refine IsPullback.of_forall_isPullback_app fun j => ?_
    obtain ⟨⟨⟩⟩ := j
    rw [Types.isPullback_iff]
    refine ⟨?_, fun x y hxy => Types.limit_ext _ _ _ fun j => ?_, fun e s hes => ?_⟩
    · exact (limMap_π X.hom _).symm
    · obtain ⟨⟨⟩⟩ := j
      exact hxy.1
    · have he : X.hom.app _ e = false := hes.trans (hL s)
      refine ⟨(Types.limitEquivSections X.left).symm ⟨fun _ => e, fun f => h e he f.unop⟩,
        Types.limitEquivSections_symm_apply _ _ _, Types.limit_ext _ _ _ fun j => ?_⟩
      obtain ⟨⟨⟩⟩ := j
      change (limMap X.hom ≫ limit.π L _) _ = _
      rw [limMap_π, ConcreteCategory.comp_apply, Types.limitEquivSections_symm_apply]
      exact he.trans (hL s).symm

variable (G : IrreflexiveGraph)

/-- The vertices of an irreflexive graph. -/
abbrev V := G.obj (op WalkingParallelPair.zero)
/-- The edges of an irreflexive graph. -/
abbrev Ed := G.obj (op WalkingParallelPair.one)

/-- The ends of an edge: `0` its source, `1` its target. -/
def ends (i : Fin 2) (e : Ed G) : V G :=
  if i = 0 then G.map (Quiver.Hom.op WalkingParallelPairHom.left) e
  else G.map (Quiver.Hom.op WalkingParallelPairHom.right) e

/-- The action of `Δ₁` on vertices and edges once each vertex has a degenerate loop: a constant
sends an edge to its end. -/
def ract (f : Δ₁) : V G ⊕ Ed G → V G ⊕ Ed G
  | .inl v => .inl v
  | .inr e => if f.1 0 = f.1 1 then .inl (ends G (f.1 0) e) else .inr e

/-- The reflexive graph of an irreflexive graph: a degenerate loop on each vertex. -/
def refl : ReflexiveGraph where
  obj _ := V G ⊕ Ed G
  map f := TypeCat.ofHom (ract G f.unop)
  map_id _ := by ext x; cases x <;> rfl
  map_comp f g := by
    ext x
    change ract G (g.unop ≫ f.unop) x = ract G g.unop (ract G f.unop x)
    rw [SingleObj.comp_as_mul]
    generalize f.unop = a
    generalize g.unop = b
    rcases Δ₁.cases a with rfl | rfl | rfl <;> rcases Δ₁.cases b with rfl | rfl | rfl <;>
      cases x <;> rfl

/-- The edges go to the loop of `L`, the vertices to its vertex. -/
def toL : refl G ⟶ L where
  app _ := TypeCat.ofHom Sum.isRight
  naturality f _ g := by
    ext x
    obtain ⟨⟨⟩⟩ := f
    rcases g with ⟨a⟩
    rcases Δ₁.cases a with rfl | rfl | rfl <;> cases x <;> rfl

theorem ract_c (i : Fin 2) (e : Ed G) : ract G (Δ₁.c i) (.inr e) = .inl (ends G i e) := by
  simp [ract, Δ₁.c]

variable {G}

theorem ends_naturality {H : IrreflexiveGraph} (φ : G ⟶ H) (i : Fin 2) (e : Ed G) :
    φ.app _ (ends G i e) = ends H i (φ.app _ e) := by
  unfold ends
  split_ifs <;> exact NatTrans.naturality_apply φ _ e

/-- The map of reflexive graphs of a map of irreflexive graphs. -/
def reflMap {H : IrreflexiveGraph} (φ : G ⟶ H) : refl G ⟶ refl H where
  app _ := TypeCat.ofHom (Sum.map (φ.app _) (φ.app _))
  naturality _ _ g := by
    ext x
    change Sum.map (φ.app _) (φ.app _) (ract G g.unop x) = ract H g.unop (Sum.map _ _ x)
    generalize g.unop = a
    rcases Δ₁.cases a with rfl | rfl | rfl <;> cases x <;>
      simp only [ract, Sum.map_inl, Sum.map_inr] <;> first | rfl | (split_ifs <;> simp [ends_naturality])

variable (G) in
/-- Irreflexive graphs as reflexive graphs over `L`. -/
def toOver : IrreflexiveGraph ⥤ Over L where
  obj G := Over.mk (toL G)
  map φ := Over.homMk (reflMap φ) (by ext j x; cases x <;> rfl)
  map_id _ := by ext j x; cases x <;> rfl
  map_comp _ _ := by ext j x; cases x <;> rfl

instance : toOver.Faithful where
  map_injective {G H} φ ψ h := by
    ext j x
    rcases j with ⟨_ | _⟩
    · have := congrArg (fun g : toOver.obj G ⟶ toOver.obj H =>
        g.left.app (op (SingleObj.star Δ₁)) (.inl x)) h
      exact Sum.inl_injective this
    · have := congrArg (fun g : toOver.obj G ⟶ toOver.obj H =>
        g.left.app (op (SingleObj.star Δ₁)) (.inr x)) h
      exact Sum.inr_injective this

instance : toOver.Full where
  map_surjective {G H} g := by
    set γ := g.left.app (op (SingleObj.star Δ₁))
    have hw : ∀ x, Sum.isRight (γ x) = Sum.isRight x := fun x =>
      congrArg (fun k => k x) (congrArg ConcreteCategory.hom
        (congr_app (Over.w g) (op (SingleObj.star Δ₁))))
    have hnat : ∀ (a : Δ₁) x, γ (ract G a x) = ract H a (γ x) := fun a x =>
      NatTrans.naturality_apply g.left (Quiver.Hom.op (show SingleObj.star Δ₁ ⟶ _ from a)) x
    have hl : ∀ v, (γ (.inl v)).isLeft := fun v => by
      have := hw (.inl v); revert this; cases γ (.inl v) <;> simp
    have hr : ∀ e, (γ (.inr e)).isRight := fun e => by
      have := hw (.inr e); revert this; cases γ (.inr e) <;> simp
    let φ0 : V G → V H := fun v => (γ (.inl v)).getLeft (hl v)
    let φ1 : Ed G → Ed H := fun e => (γ (.inr e)).getRight (hr e)
    have h0 : ∀ v, γ (.inl v) = .inl (φ0 v) := fun v => (Sum.inl_getLeft _ _).symm
    have h1 : ∀ e, γ (.inr e) = .inr (φ1 e) := fun e => (Sum.inr_getRight _ _).symm
    have hends : ∀ (i : Fin 2) e, ends H i (φ1 e) = φ0 (ends G i e) := fun i e => by
      have := hnat (Δ₁.c i) (.inr e)
      rw [h1, ract_c, ract_c, h0] at this
      exact (Sum.inl_injective this).symm
    refine ⟨{ app := fun j => match j with
                | ⟨.zero⟩ => TypeCat.ofHom φ0
                | ⟨.one⟩ => TypeCat.ofHom φ1
              naturality := ?_ }, ?_⟩
    · rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨f⟩ <;> cases f <;> ext x
      · show φ0 (G.map (𝟙 _) x) = H.map (𝟙 _) (φ0 x)
        rw [G.map_id, H.map_id]; rfl
      · exact (hends 0 x).symm
      · exact (hends 1 x).symm
      · show φ1 (G.map (𝟙 _) x) = H.map (𝟙 _) (φ1 x)
        rw [G.map_id, H.map_id]; rfl
    · ext j x
      obtain ⟨⟨⟩⟩ := j
      cases x with
      | inl v => exact (h0 v).symm
      | inr e => exact (h1 e).symm

/-- The irreflexive graph with vertices `V₀`, edges `E₀`, sources `s` and targets `t`. -/
def mkGraph {V₀ E₀ : Type} (s t : E₀ → V₀) : IrreflexiveGraph where
  obj j := match j with
    | ⟨.zero⟩ => V₀
    | ⟨.one⟩ => E₀
  map {j k} f := match j, k, f with
    | ⟨.zero⟩, ⟨.zero⟩, _ => TypeCat.ofHom id
    | ⟨.one⟩, ⟨.one⟩, _ => TypeCat.ofHom id
    | ⟨.one⟩, ⟨.zero⟩, ⟨.left⟩ => TypeCat.ofHom s
    | ⟨.one⟩, ⟨.zero⟩, ⟨.right⟩ => TypeCat.ofHom t
  map_id := by rintro ⟨_ | _⟩ <;> rfl
  map_comp := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ ⟨f⟩ ⟨g⟩ <;> cases f <;> cases g <;> rfl

theorem toOver_discreteFibres (G : IrreflexiveGraph) :
    DiscreteFibres (constLimAdj (J := (SingleObj Δ₁)ᵒᵖ) (C := Type)) L (toOver.obj G) :=
  (discreteFibres_iff _).2 fun x hx f => by
    cases x with
    | inl v => rfl
    | inr e => exact absurd (show true = false from hx) (by decide)

/-- Irreflexive graphs as `L`-partite graphs. -/
abbrev toPartite : IrreflexiveGraph ⥤
    (DiscreteFibres (constLimAdj (J := (SingleObj Δ₁)ᵒᵖ) (C := Type)) L).FullSubcategory :=
  ObjectProperty.lift _ toOver toOver_discreteFibres

instance : toPartite.EssSurj where
  mem_essImage Y := by
    classical
    obtain ⟨X, hX⟩ := Y
    have hfix := (discreteFibres_iff X).1 hX
    have hp : ∀ (i : Fin 2) e, X.hom.app (op (SingleObj.star Δ₁)) (act X.left (Δ₁.c i) e) =
        false := fun i e => (NatTrans.naturality_apply X.hom _ e).trans (L_act_c i _)
    let P : X.left.obj (op (SingleObj.star Δ₁)) → Prop := fun e =>
      X.hom.app (op (SingleObj.star Δ₁)) e = false
    let G := mkGraph (V₀ := {e // P e}) (E₀ := {e // ¬P e})
      (fun e => ⟨act X.left (Δ₁.c 0) e.1, hp 0 _⟩) (fun e => ⟨act X.left (Δ₁.c 1) e.1, hp 1 _⟩)
    let e0 : (refl G).obj (op (SingleObj.star Δ₁)) ≅ X.left.obj (op (SingleObj.star Δ₁)) :=
      (Equiv.sumCompl P).toIso
    have hnat : ∀ (a : Δ₁) x, act X.left a (e0.hom x) = e0.hom (ract G a x) := fun a x => by
      rcases Δ₁.cases a with rfl | rfl | rfl <;> cases x with
      | inl v => exact hfix v.1 v.2 _
      | inr e =>
        first
        | rfl
        | (show X.left.map (𝟙 _) e.1 = e.1
           rw [X.left.map_id]; rfl)
    refine ⟨G, ⟨ObjectProperty.isoMk _ (Over.isoMk
      (NatIso.ofComponents (fun j => match j with | ⟨⟨⟩⟩ => e0) ?_) ?_)⟩⟩
    · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨a⟩
      ext x
      exact (hnat a x).symm
    · ext j x
      obtain ⟨⟨⟩⟩ := j
      cases x with
      | inl v => exact v.2
      | inr e => exact Bool.eq_true_of_not_eq_false e.2

/-- Proposition 3: irreflexive graphs are the `L`-partite graphs, the reflexive graphs over `L` with
discrete fibres. The equivalence adds a degenerate loop at each vertex; its inverse keeps the
elements over the vertex of `L` as vertices and those over the loop as edges. -/
theorem irreflexive_equiv_partite :
    Nonempty ((DiscreteFibres (constLimAdj (J := (SingleObj Δ₁)ᵒᵖ) (C := Type)) L).FullSubcategory
      ≌ IrreflexiveGraph) := by
  have : toPartite.IsEquivalence := { }
  exact ⟨toPartite.asEquivalence.symm⟩

end DisCoLean.LawvereGraphs
