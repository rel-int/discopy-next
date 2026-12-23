import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.EMetricSpace.Basic

/-! # Lawvere's generalised metric spaces

The definitions and theorems of F. William Lawvere, *Metric spaces, generalized logic, and closed
categories* (Rend. Sem. Mat. Fis. Milano 43 (1973) 135–166,
[TAC Reprints 1](http://www.tac.mta.ca/tac/reprints/articles/1/tr1abs.html)), cited by the page
numbers of 1973, with a few remarks of the 2002 author commentary: sections 1 and 2 of the paper.
Its sections 3 to 5, bimodules and free spaces, are in `DisCoLean.LawvereBimodule`.

The closed category `R` of the paper is `Cost`: the quantities of `[0, ∞]`, a morphism `a ⟶ b`
when `a ≥ b`, `+` as tensor and truncated subtraction as internal hom. A category enriched in
`Cost`, in Mathlib's sense, is a `Space`: a distance with `d a a = 0` and the triangle inequality,
neither symmetric nor separated nor finite (p. 138).

From section 1 on, everything is stated for `V = R` only: the paper's general `V` reduces, for a
poset `V`, to inequalities between quantities, and its coends, ends and equalisers to infima and
suprema. Each of these reductions is the paper's own (pp. 153, 159, 161).
-/

open scoped ENNReal

open CategoryTheory MonoidalCategory

universe u v w

namespace DisCoLean.LawvereMetric

noncomputable section

/-! ## The closed category `R` (pp. 140, 145) -/

/-- A quantity of `[0, ∞]`, as an object of Lawvere's closed category `R`. -/
@[ext]
structure Cost where
  /-- The quantity. -/
  val : ℝ≥0∞

/-- A morphism `a ⟶ b` of `R` is the relation `a ≥ b`. -/
instance : Category Cost where
  Hom a b := PLift (b.val ≤ a.val)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨g.down.trans f.down⟩

instance (a b : Cost) : Subsingleton (a ⟶ b) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

theorem Cost.hom_iff {a b : Cost} : Nonempty (a ⟶ b) ↔ b.val ≤ a.val :=
  ⟨fun ⟨f⟩ => f.down, fun h => ⟨⟨h⟩⟩⟩

/-- The morphism of a proof of `a ≥ b`. -/
def Cost.homOfLE {a b : Cost} (h : b.val ≤ a.val) : a ⟶ b := ⟨h⟩

/-- Sum of quantities as tensor, zero as unit (p. 145). -/
instance : MonoidalCategory Cost where
  tensorObj a b := ⟨a.val + b.val⟩
  whiskerLeft a _ _ f := ⟨add_le_add_right f.down _⟩
  whiskerRight f b := ⟨add_le_add_left f.down _⟩
  tensorHom f g := ⟨add_le_add f.down g.down⟩
  tensorUnit := ⟨0⟩
  associator a b c := eqToIso (by ext; exact add_assoc _ _ _)
  leftUnitor a := eqToIso (by ext; exact zero_add _)
  rightUnitor a := eqToIso (by ext; exact add_zero _)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

@[simp] theorem Cost.tensor_val (a b : Cost) : (a ⊗ b).val = a.val + b.val := rfl
@[simp] theorem Cost.unit_val : (𝟙_ Cost).val = 0 := rfl

instance : SymmetricCategory Cost where
  braiding a b := eqToIso (by ext; exact add_comm _ _)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

/-- The internal hom of `R`, truncated subtraction: `Hom (a, c) = c - a`. -/
def Cost.ihom (a : Cost) : Cost ⥤ Cost where
  obj c := ⟨c.val - a.val⟩
  map f := ⟨tsub_le_tsub_right f.down _⟩

/-- `R` is closed: `a + b ≥ c` exactly when `b ≥ c - a` (p. 141). -/
instance : MonoidalClosed Cost where
  closed a :=
    { rightAdj := Cost.ihom a
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun b c =>
            { toFun := fun f => ⟨tsub_le_iff_left.2 f.down⟩
              invFun := fun g => ⟨tsub_le_iff_left.1 g.down⟩
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
          homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ } }

@[simp] theorem Cost.ihom_val (a c : Cost) : ((CategoryTheory.ihom a).obj c).val = c.val - a.val :=
  rfl

/-! ## Generalised metric spaces as `R`-categories (pp. 136, 146–147) -/

/-- A generalised metric space: an `R`-category, written out (p. 147). -/
structure Space where
  /-- The points. -/
  pt : Type u
  /-- The distance `X (a, b)` from `a` to `b`. -/
  d : pt → pt → ℝ≥0∞
  /-- The identity law `0 ≥ X (a, a)`. -/
  d_self : ∀ a, d a a = 0
  /-- The composition law `X (a, b) + X (b, c) ≥ X (a, c)`. -/
  triangle : ∀ a b c, d a c ≤ d a b + d b c

instance : CoeSort Space.{u} (Type u) := ⟨Space.pt⟩

/-- The distance of a `Cost`-category. -/
def ofEnriched (X : Type u) [EnrichedCategory Cost X] : Space.{u} where
  pt := X
  d a b := (EnrichedCategory.Hom (V := Cost) a b).val
  d_self a := le_antisymm (EnrichedCategory.id (V := Cost) a).down bot_le
  triangle a b c := (EnrichedCategory.comp (V := Cost) a b c).down

/-- The `Cost`-category of a distance. -/
def toEnriched (X : Type u) (d : X → X → ℝ≥0∞) (d_self : ∀ a, d a a = 0)
    (triangle : ∀ a b c, d a c ≤ d a b + d b c) : EnrichedCategory Cost X where
  Hom a b := ⟨d a b⟩
  id a := ⟨(d_self a).le⟩
  comp a b c := ⟨triangle a b c⟩
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- A map that decreases distances: `X (a, b) ≥ Y (f a, f b)` (p. 149). -/
def Nonexpansive (X : Space.{u}) (Y : Space.{v}) (f : X → Y) : Prop :=
  ∀ a b, Y.d (f a) (f b) ≤ X.d a b

/-- The distance-decreasing maps. -/
def Hom (X : Space.{u}) (Y : Space.{v}) : Type (max u v) := {f : X → Y // Nonexpansive X Y f}

/-- The `Cost`-category of a space. -/
instance (X : Space.{u}) : EnrichedCategory Cost X.pt := toEnriched X X.d X.d_self X.triangle

/-- The identity map. -/
def Hom.id (X : Space.{u}) : Hom X X := ⟨fun a => a, fun _ _ => le_rfl⟩

/-- The composite of distance-decreasing maps (p. 149). -/
def Hom.comp {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (g : Hom Y Z) (f : Hom X Y) :
    Hom X Z :=
  ⟨fun a => g.1 (f.1 a), fun a b => (g.2 _ _).trans (f.2 a b)⟩

/-- The opposite space, `Xᵒᵖ (a, b) = X (b, a)` (p. 147). -/
def Space.op (X : Space.{u}) : Space.{u} where
  pt := X
  d a b := X.d b a
  d_self := X.d_self
  triangle a b c := (X.triangle c b a).trans_eq (add_comm _ _)

/-- The symmetrisation `sym (X) (a, b) = X (a, b) + X (b, a)` (pp. 140, 147). -/
def Space.sym (X : Space.{u}) : Space.{u} where
  pt := X
  d a b := X.d a b + X.d b a
  d_self a := by simp [X.d_self]
  triangle a b c := by
    calc X.d a c + X.d c a ≤ (X.d a b + X.d b c) + (X.d c b + X.d b a) :=
          add_le_add (X.triangle a b c) (X.triangle c b a)
      _ = (X.d a b + X.d b a) + (X.d b c + X.d c b) := by ring

/-- The other symmetrisation, `max (X (a, b), X (b, a))` (p. 139). -/
def Space.symMax (X : Space.{u}) : Space.{u} where
  pt := X
  d a b := max (X.d a b) (X.d b a)
  d_self a := by simp [X.d_self]
  triangle a b c := max_le
    ((X.triangle a b c).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((X.triangle c b a).trans_eq (add_comm _ _) |>.trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- `R` itself as a space, `R (a, b) = b - a` (p. 148). -/
abbrev R : Space.{0} where
  pt := ℝ≥0∞
  d a b := b - a
  d_self a := tsub_self a
  triangle a b c := tsub_le_tsub_add_tsub.trans_eq (add_comm _ _)

/-- The space of a symmetric extended pseudometric. -/
abbrev ofEMetric (Y : Type u) [PseudoEMetricSpace Y] : Space.{u} where
  pt := Y
  d := edist
  d_self := edist_self
  triangle := edist_triangle

open Classical in
/-- The discrete space: distance `0` from a point to itself and `∞` otherwise (p. 155). -/
def discrete (A : Type u) : Space.{u} where
  pt := A
  d a b := if a = b then 0 else ⊤
  d_self a := if_pos rfl
  triangle a b c := by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

/-- The one-point space, the unit `k` of the tensor product of spaces (p. 152). -/
def one : Space.{u} where
  pt := PUnit
  d _ _ := 0
  d_self _ := rfl
  triangle _ _ _ := by simp

/-! ## Examples of the introduction (pp. 139–140) -/

/-- The distance `M (a, b) = M (b - a)` of an outer measure on the subsets of `α` (p. 139). -/
def measureSpace {α : Type u} (μ : MeasureTheory.OuterMeasure α) : Space.{u} where
  pt := Set α
  d a b := μ (b \ a)
  d_self a := by simp
  triangle a b c := (MeasureTheory.measure_mono (fun x hx => by
      by_cases hb : x ∈ b
      · exact Or.inl ⟨hb, hx.2⟩
      · exact Or.inr ⟨hx.1, hb⟩ : c \ a ⊆ b \ a ∪ c \ b)).trans
    (MeasureTheory.measure_union_le _ _)

/-- The non-symmetric Hausdorff distance `sup_{a ∈ A} inf_{b ∈ B} X (a, b)` on the subsets of a
space (p. 139). -/
def hausdorff (X : Space.{u}) : Space.{u} where
  pt := Set X
  d A B := ⨆ a ∈ A, ⨅ b ∈ B, X.d a b
  d_self A := le_antisymm (iSup₂_le fun a ha => (iInf₂_le a ha).trans_eq (X.d_self a)) bot_le
  triangle A B C := iSup₂_le fun a ha => by
    have key : ∀ b ∈ B, ⨅ c ∈ C, X.d a c ≤ X.d a b + ⨆ b' ∈ B, ⨅ c ∈ C, X.d b' c := by
      intro b hb
      calc ⨅ c ∈ C, X.d a c ≤ ⨅ c ∈ C, (X.d a b + X.d b c) :=
            iInf₂_mono fun c _ => X.triangle a b c
        _ = X.d a b + ⨅ c ∈ C, X.d b c := by simp only [ENNReal.add_iInf]
        _ ≤ _ := add_le_add le_rfl (le_iSup₂_of_le b hb le_rfl)
    calc ⨅ c ∈ C, X.d a c ≤ ⨅ b ∈ B, (X.d a b + ⨆ b' ∈ B, ⨅ c ∈ C, X.d b' c) := le_iInf₂ key
      _ = (⨅ b ∈ B, X.d a b) + ⨆ b' ∈ B, ⨅ c ∈ C, X.d b' c := by simp only [ENNReal.iInf_add]
      _ ≤ _ := add_le_add (le_iSup₂_of_le a ha le_rfl) le_rfl

/-! ## Closed functors (pp. 149–152) -/

/-- The space `Φ X` of a closed functor `Φ : R → R`, i.e. a monotone `l` with `l 0 = 0` and
`l (u + v) ≤ l u + l v` (pp. 150–151). -/
def Space.map (X : Space.{u}) (l : ℝ≥0∞ → ℝ≥0∞) (mono : Monotone l) (zero : l 0 = 0)
    (sub : ∀ u v, l (u + v) ≤ l u + l v) : Space.{u} where
  pt := X
  d a b := l (X.d a b)
  d_self a := by rw [X.d_self, zero]
  triangle a b c := (mono (X.triangle a b c)).trans (sub _ _)

/-- An ultrametric `d a c ≤ max (d a b) (d b c)` is a metric (p. 152). -/
def ultrametric (X : Type u) (d : X → X → ℝ≥0∞) (d_self : ∀ a, d a a = 0)
    (ultra : ∀ a b c, d a c ≤ max (d a b) (d b c)) : Space.{u} where
  pt := X
  d := d
  d_self := d_self
  triangle a b c := (ultra a b c).trans (max_le le_self_add le_add_self)

/-- The internal hom of `R_max`, the cartesian closed structure of `R` (p. 152). -/
noncomputable def maxHom (a v : ℝ≥0∞) : ℝ≥0∞ := if a < v then v else 0

/-! ## Functor spaces, Yoneda, adequacy (pp. 152–155) -/

/-- `A ⊗ X`, the `l₁` distance on the product (p. 152). -/
def Space.tensor (A : Space.{u}) (X : Space.{v}) : Space.{max u v} where
  pt := A × X
  d p q := A.d p.1 q.1 + X.d p.2 q.2
  d_self p := by simp [A.d_self, X.d_self]
  triangle p q r := by
    calc A.d p.1 r.1 + X.d p.2 r.2 ≤ (A.d p.1 q.1 + A.d q.1 r.1) + (X.d p.2 q.2 + X.d q.2 r.2) :=
          add_le_add (A.triangle _ _ _) (X.triangle _ _ _)
      _ = _ := by ring

/-- `A × X`, the `max` distance on the product (p. 152). -/
def Space.prod (A : Space.{u}) (X : Space.{v}) : Space.{max u v} where
  pt := A × X
  d p q := max (A.d p.1 q.1) (X.d p.2 q.2)
  d_self p := by simp [A.d_self, X.d_self]
  triangle p q r := max_le
    ((A.triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((X.triangle _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- `Y ^ A`: the distance-decreasing maps with the sup distance (p. 153). -/
def Space.fn (A : Space.{u}) (Y : Space.{v}) : Space.{max u v} where
  pt := Hom A Y
  d f g := ⨆ a, Y.d (f.1 a) (g.1 a)
  d_self f := by simp [Y.d_self]
  triangle f g h := iSup_le fun a =>
    (Y.triangle _ (g.1 a) _).trans (add_le_add (le_iSup_of_le a le_rfl) (le_iSup_of_le a le_rfl))

/-- The Yoneda embedding `A → R ^ Aᵒᵖ`, `a ↦ A (-, a)` (p. 153). -/
def yoneda (A : Space.{u}) (a : A) : (A.op.fn R : Space) :=
  ⟨fun x => A.d x a, fun x y => tsub_le_iff_left.2 ((A.triangle y x a).trans_eq (add_comm _ _))⟩

/-- A map `i : A → X` is adequate when the Yoneda representation of `X` restricted to `A` is
isometric: `X (x₁, x₂) = sup_a [X (i a, x₂) - X (i a, x₁)]` (p. 155). -/
def Adequate {A : Type v} (X : Space.{u}) (i : A → X) : Prop :=
  ∀ x₁ x₂, X.d x₁ x₂ = ⨆ a, (X.d (i a) x₂ - X.d (i a) x₁)

/-- A map `i : A → X` is dense when `X (x₁, x₂) = inf_a [X (x₁, i a) + X (i a, x₂)]` (p. 155). -/
def Dense {A : Type v} (X : Space.{u}) (i : A → X) : Prop :=
  ∀ x₁ x₂, X.d x₁ x₂ = ⨅ a, (X.d x₁ (i a) + X.d (i a) x₂)

/-! ## Comprehension (pp. 155–158) -/

/-- `φ_p (b) = inf_e B (p e, b)`, the distance from the image of `p` (p. 156). -/
noncomputable def distFrom {E : Type v} (B : Space.{u}) (p : E → B) (b : B) : ℝ≥0∞ :=
  ⨅ e, B.d (p e) b

/-- `{B | φ} = {b | 0 ≥ φ b}` (p. 157). -/
def comprehension {B : Space.{u}} (φ : B → ℝ≥0∞) : Set B := {b | φ b = 0}

/-! ## The truth values in `R` (2002 commentary, pp. 2–3) -/

open Classical in
/-- The inclusion of truth values in `R`: true is `0`, false is `∞`. -/
noncomputable def ofTruth (p : Prop) : ℝ≥0∞ := if p then 0 else ⊤

end

end DisCoLean.LawvereMetric
