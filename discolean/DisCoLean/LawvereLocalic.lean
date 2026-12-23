import DisCoLean.LawvereGraphs
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Topology.Category.TopCat.Basic

/-! # Proposition 1 of *Categories of spaces may not be generalized spaces*

Lawvere (1986), page 4: a localic topos over sets does not satisfy both Axioms 1 and 2. Proved
here in the spatial case, sheaves on a topological space. Lawvere means any localic topos ("with
poset site"); the proof below should go through for the canonical site of a frame with "`≠ ⊥`"
in place of "has a point", but that is not checked, and Mathlib has the site of a space only, so a
non-spatial locale is not covered. Spaces and sheaves live in the lowest universe, `TopCat.{0}` and
`Type 0`, as Lawvere's toposes are over sets.

The paper's proof says that Axiom 1 makes `Γ_!` preserve pullbacks in the localic case, and then
applies `Γ_!` to the pullback that cuts `1 + 1` out of `Ω`. This proof takes another route,
through the opens of the space `X`:

* on the empty space every sheaf has one section over every open, so a sheaf that `Γ_!` sends to a
  nonempty set, such as `Ω` under Axiom 2, maps to the constant sheaf on the empty set: Axiom 1
  and Axiom 2 cannot both hold (`nonempty_of_axioms12`);
* `Γ_!` sends the sheaf `y A` of an open `A` to a nonempty set when `A` is nonempty, and preserves
  the product `y A × y B`, whose sections lie over `A ⊓ B` only: Axiom 1 makes any two nonempty
  opens meet, i.e. `X` is irreducible (`inter_nonempty`);
* on an irreducible space, "the sieve has a nonempty member" is a natural map from `Ω` to the
  constant sheaf on `Bool`, true on the maximal sieve and false on the closure of the empty one;
  if `Γ_! Ω` is a point, every map from `Ω` to a constant sheaf sends both to the same section,
  and the two constant sections on the nonempty space `X` differ. -/

open CategoryTheory Limits Opposite TopologicalSpace

namespace DisCoLean.LawvereLocalic

open DisCoLean.LawvereGraphs

variable {X : TopCat.{0}}

/-- The constant sheaf, `Γ^*`. -/
noncomputable abbrev Δ := constantSheaf (Opens.grothendieckTopology X) (Type 0)

/-- The constant section `s` of `Γ^* S` over `V`. -/
noncomputable def cst (S : Type) (s : S) (V : Opens X) : ((Δ (X := X)).obj S).obj.obj (op V) :=
  (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj S)).app (op V) s

theorem map_cst (S : Type) (s : S) {V W : Opens X} (f : W ⟶ V) :
    ((Δ (X := X)).obj S).obj.map f.op (cst S s V) = cst S s W :=
  (NatTrans.naturality_apply (toSheafify (Opens.grothendieckTopology X)
    ((Functor.const (Opens X)ᵒᵖ).obj S)) f.op s).symm

/-- Over a nonempty open, distinct constants give distinct sections. -/
theorem cst_injective (S : Type) {V : Opens X} (hV : (V : Set X).Nonempty) {a b : S}
    (h : cst S a V = cst S b V) : a = b := by
  have := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj S))
    (X := op V) a b h
  obtain ⟨x, hx⟩ := hV
  obtain ⟨W, f, hf, -⟩ := this x hx
  exact hf

/-- Over an open with no point, a sheaf has exactly one section. -/
theorem unique_of_empty (G : Sheaf (Opens.grothendieckTopology X) (Type 0)) {V : Opens X}
    (hV : ∀ x, x ∉ V) :
    Nonempty (G.obj.obj (op V)) ∧ Subsingleton (G.obj.obj (op V)) := by
  have hG := ((isSheaf_iff_isSheaf_of_type (Opens.grothendieckTopology X) G.obj).1 G.property)
    (⊥ : Sieve V)
    (fun x hx => (hV x hx).elim)
  refine ⟨⟨hG.amalgamate (fun _ _ h => h.elim) fun _ _ _ _ _ _ _ h _ _ => h.elim⟩,
    ⟨fun a b => ?_⟩⟩
  exact hG.isSeparatedFor.ext fun _ _ h => h.elim

/-- A sheaf whose sections all lie over opens with no point maps to any sheaf. -/
noncomputable def toOfEmpty (Y G : Sheaf (Opens.grothendieckTopology X) (Type 0))
    (hY : ∀ V, Y.obj.obj (op V) → ∀ x, x ∉ V) : Y ⟶ G where
  hom :=
    { app := fun V => TypeCat.ofHom fun y => (unique_of_empty G (hY V.unop y)).1.some
      naturality := fun V W f => by
        ext y
        exact (unique_of_empty G (hY W.unop (Y.obj.map f y))).2.elim _ _ }

section Pieces

variable {pieces : Sheaf (Opens.grothendieckTopology X) (Type 0) ⥤ Type} (adj : pieces ⊣ Δ (X := X))
include adj

/-- `Γ_!` sends a sheaf whose sections all lie over opens with no point to the empty set. -/
theorem isEmpty_of_empty (Y : Sheaf (Opens.grothendieckTopology X) (Type 0))
    (hY : ∀ V, Y.obj.obj (op V) → ∀ x, x ∉ V) :
    IsEmpty (pieces.obj Y) :=
  ⟨fun y => ((adj.homEquiv _ _).symm (toOfEmpty Y ((Δ (X := X)).obj PEmpty) hY) y).elim⟩

/-- Maps that `Γ_!` identifies agree after any map to a constant sheaf. -/
theorem comp_eq_of_map_eq {Y Z : Sheaf (Opens.grothendieckTopology X) (Type 0)} {h₁ h₂ : Y ⟶ Z}
    (h : pieces.map h₁ = pieces.map h₂) {S : Type} (g : Z ⟶ (Δ (X := X)).obj S) :
    h₁ ≫ g = h₂ ≫ g := by
  rw [← (adj.homEquiv _ _).apply_symm_apply g, ← adj.homEquiv_naturality_left,
    ← adj.homEquiv_naturality_left, h]

/-- The sheaf `y V` of an open: one section over each open inside `V`. -/
def yo (V : Opens X) : Sheaf (Opens.grothendieckTopology X) (Type 0) where
  obj := yoneda.obj V
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro W S hS x hx
    have sub : ∀ (U : Opens X) (a b : (yoneda.obj V).obj (op U)), a = b :=
      fun U a b => Subsingleton.elim (α := U ⟶ V) a b
    refine ⟨homOfLE fun p hp => ?_, fun _ _ _ => sub _ _ _, fun _ _ => sub _ _ _⟩
    obtain ⟨U, f, hf, hpU⟩ := hS p hp
    exact leOfHom (x f hf) hpU

/-- `Γ_!` of the sheaf of a nonempty open is nonempty. -/
theorem nonempty_yo {A : Opens X} (hA : (A : Set X).Nonempty) : Nonempty (pieces.obj (yo A)) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  let g := fun b : Bool => (yonedaEquiv (F := ((Δ (X := X)).obj Bool).obj)).symm (cst Bool b A)
  have h : (adj.homEquiv _ _).symm (⟨g true⟩ : yo A ⟶ (Δ (X := X)).obj Bool) =
      (adj.homEquiv _ _).symm (⟨g false⟩ : yo A ⟶ (Δ (X := X)).obj Bool) := by
    ext y; exact hne.elim y
  have := congrArg (fun φ : yo A ⟶ (Δ (X := X)).obj Bool => yonedaEquiv φ.hom)
    ((adj.homEquiv _ _).symm.injective h)
  simp only [Equiv.apply_symm_apply, g] at this
  exact absurd (cst_injective Bool hA this) (by decide)

/-- Axiom 1 makes the space irreducible: two nonempty opens meet. -/
theorem inter_nonempty [PreservesFiniteProducts pieces] {A B : Opens X}
    (hA : (A : Set X).Nonempty) (hB : (B : Set X).Nonempty) :
    ((A ⊓ B : Opens X) : Set X).Nonempty := by
  by_contra hAB
  rw [Set.not_nonempty_iff_eq_empty] at hAB
  obtain ⟨a⟩ := nonempty_yo adj hA
  obtain ⟨b⟩ := nonempty_yo adj hB
  have p : pieces.obj (yo A ⨯ yo B) :=
    (PreservesLimitPair.iso pieces (yo A) (yo B)).inv ((Types.binaryProductIso _ _).inv (a, b))
  refine (isEmpty_of_empty adj (yo A ⨯ yo B) (fun V q x hx => ?_)).false p
  have hxA := leOfHom ((prod.fst : yo A ⨯ yo B ⟶ yo A).hom.app (op V) q) hx
  have hxB := leOfHom ((prod.snd : yo A ⨯ yo B ⟶ yo B).hom.app (op V) q) hx
  exact (Set.ext_iff.1 hAB x).1 ⟨hxA, hxB⟩

end Pieces

/-! ## The truth values on an irreducible space -/

/-- A sieve has a point when it has a member with a point. -/
def HasPoint {V : Opens X} (S : Sieve V) : Prop :=
  ∃ (W : Opens X) (f : W ⟶ V), S f ∧ (W : Set X).Nonempty

theorem hasPoint_pullback (irreducible : ∀ {A B : Opens X}, (A : Set X).Nonempty →
    (B : Set X).Nonempty → ((A ⊓ B : Opens X) : Set X).Nonempty) {V U : Opens X} (S : Sieve V)
    (i : U ⟶ V) (hU : (U : Set X).Nonempty) : HasPoint (S.pullback i) ↔ HasPoint S := by
  refine ⟨fun ⟨W, f, hf, hW⟩ => ⟨W, f ≫ i, hf, hW⟩, fun ⟨W, f, hf, hW⟩ => ?_⟩
  refine ⟨W ⊓ U, homOfLE inf_le_right, ?_, irreducible hW hU⟩
  have e : homOfLE inf_le_right ≫ i = homOfLE inf_le_left ≫ f := rfl
  change S.arrows (homOfLE inf_le_right ≫ i)
  rw [e]
  exact S.downward_closed hf _

open Classical in
/-- On an irreducible space, "the sieve has a point" is a map from `Ω` to the constant sheaf on
`Bool`. -/
noncomputable def hasPointMap (irreducible : ∀ {A B : Opens X}, (A : Set X).Nonempty →
    (B : Set X).Nonempty → ((A ⊓ B : Opens X) : Set X).Nonempty) :
    Sheaf.Ω (Opens.grothendieckTopology X) ⟶ (Δ (X := X)).obj Bool where
  hom :=
    { app := fun V => TypeCat.ofHom fun S => cst Bool (decide (HasPoint S.1)) V.unop
      naturality := fun V U i => by
        ext S
        by_cases hU : (U.unop : Set X).Nonempty
        · change cst Bool (decide (HasPoint (S.1.pullback i.unop))) U.unop =
            ((Δ (X := X)).obj Bool).obj.map i (cst Bool (decide (HasPoint S.1)) V.unop)
          rw [hasPoint_pullback irreducible S.1 i.unop hU]
          exact (map_cst Bool _ i.unop).symm
        · exact (unique_of_empty _ fun x hx => hU ⟨x, hx⟩).2.elim _ _ }

/-- The map of `Ω` to itself constant at the maximal sieve. -/
def topMap : Sheaf.Ω (Opens.grothendieckTopology X) ⟶ Sheaf.Ω (Opens.grothendieckTopology X) where
  hom :=
    { app := fun V => TypeCat.ofHom fun _ => ⟨(⊤ : Sieve V.unop), fun _ _ _ => trivial⟩
      naturality := fun V U i => by
        ext S
        exact Subtype.ext (Sieve.pullback_top (f := i.unop)).symm }

/-- The closure of the empty sieve has no member with a point. -/
theorem not_hasPoint_close_bot (V : Opens X) :
    ¬HasPoint ((Opens.grothendieckTopology X).close (⊥ : Sieve V)) := by
  rintro ⟨W, f, hf, x, hx⟩
  obtain ⟨U, g, hg, -⟩ := hf x hx
  exact hg

open Classical in
variable (X) in
/-- Proposition 1, the spatial case: the topos of sheaves on a topological space `X` does not
satisfy both Axioms 1 and 2. -/
theorem localic_not_axioms12 :
    ¬Axioms12 (constantSheaf (Opens.grothendieckTopology X) (Type 0))
      (Sheaf.Ω (Opens.grothendieckTopology X)) := by
  rintro ⟨pieces, adj, hp, ⟨ht⟩⟩
  have point : pieces.obj (Sheaf.Ω (Opens.grothendieckTopology X)) := ht.from PUnit PUnit.unit
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    have h := comp_eq_of_map_eq adj (h₁ := 𝟙 _) (h₂ := topMap) (ht.hom_ext _ _)
      (hasPointMap fun hA hB => inter_nonempty adj hA hB)
    have := congrArg (fun φ : _ ⟶ (Δ (X := X)).obj Bool => φ.hom.app (op ⊤)
      (⟨(Opens.grothendieckTopology X).close ⊥, (Opens.grothendieckTopology X).close_isClosed ⊥⟩ :
        ↥((Functor.closedSieves (Opens.grothendieckTopology X)).obj (op ⊤)))) h
    change cst Bool (decide (HasPoint ((Opens.grothendieckTopology X).close
      (⊥ : Sieve (⊤ : Opens X))))) ⊤ = cst Bool (decide (HasPoint (⊤ : Sieve (⊤ : Opens X)))) ⊤
      at this
    have top : HasPoint (⊤ : Sieve (⊤ : Opens X)) := ⟨⊤, 𝟙 _, trivial, x, trivial⟩
    rw [decide_eq_false (not_hasPoint_close_bot ⊤), decide_eq_true top] at this
    exact absurd (cst_injective Bool (V := ⊤) ⟨x, trivial⟩ this) (by decide)
  · exact (isEmpty_of_empty adj _ fun _ _ x _ => hX ⟨x⟩).false point

end DisCoLean.LawvereLocalic
