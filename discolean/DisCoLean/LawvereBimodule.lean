import DisCoLean.LawvereMetric

/-! # Bimodules between Lawvere's metric spaces

Sections 3 to 5 of F. William Lawvere, *Metric spaces, generalized logic, and closed categories*
(1973), cited by its page numbers, on the spaces of `DisCoLean.LawvereMetric`: bimodules and their
composition, Kan quantification, Cauchy completeness, free spaces and the trace. For the poset
`V = R` the paper's coends and ends are infima and suprema, its own reduction (pp. 159, 161).
-/

open scoped ENNReal

open CategoryTheory MonoidalCategory

universe u v w

namespace DisCoLean.LawvereMetric

noncomputable section

/-- The identity map. -/
def Hom.id (X : Space.{u}) : Hom X X := ⟨fun a => a, fun _ _ => le_rfl⟩

/-- The composite of distance-decreasing maps (p. 149). -/
def Hom.comp {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} (g : Hom Y Z) (f : Hom X Y) :
    Hom X Z :=
  ⟨fun a => g.1 (f.1 a), fun a b => (g.2 _ _).trans (f.2 a b)⟩

/-! ## Bimodules (pp. 158–164) -/

/-- An `R`-bimodule `X ⇸ Y`, a distance `φ (y, x)` from the points of `Y` to those of `X` on which
both act (p. 159). -/
@[ext]
structure Bimod (X : Space.{u}) (Y : Space.{v}) where
  /-- The value `φ (y, x)`. -/
  φ : Y → X → ℝ≥0∞
  /-- The action of `Y`: `Y (y', y) + φ (y, x) ≥ φ (y', x)`. -/
  left : ∀ y' y x, φ y' x ≤ Y.d y' y + φ y x
  /-- The action of `X`: `φ (y, x) + X (x, x') ≥ φ (y, x')`. -/
  right : ∀ y x x', φ y x' ≤ φ y x + X.d x x'

namespace Bimod

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

/-- A morphism of bimodules `φ ⟶ ψ` (p. 160), i.e. `φ ≥ ψ` everywhere, a morphism `u ⟶ v` of `R`
being `u ≥ v`. -/
def Arr (φ ψ : Bimod X Y) : Prop := ∀ y x, ψ.φ y x ≤ φ.φ y x

/-- The identity bimodule `1_X (x, x') = X (x, x')` (p. 160). -/
def id (X : Space.{u}) : Bimod X X := ⟨X.d, fun _ _ _ => X.triangle _ _ _,
  fun _ _ _ => X.triangle _ _ _⟩

/-- Composition `(ψ ∘ φ) (z, x) = inf_y [ψ (z, y) + φ (y, x)]` (p. 159). -/
noncomputable def comp (ψ : Bimod Y Z) (φ : Bimod X Y) : Bimod X Z where
  φ z x := ⨅ y, ψ.φ z y + φ.φ y x
  left z' z x := by
    rw [ENNReal.add_iInf]
    exact iInf_mono fun y => (add_le_add_left (ψ.left z' z y) _).trans_eq (add_assoc _ _ _)
  right z x x' := by
    rw [ENNReal.iInf_add]
    exact iInf_mono fun y => (add_le_add_right (φ.right y x x') _).trans_eq
      (add_assoc _ _ _).symm

/-- `f_* (y, x) = Y (y, f x)` (p. 158). -/
def star (f : Hom X Y) : Bimod X Y where
  φ y x := Y.d y (f.1 x)
  left y' y x := Y.triangle _ _ _
  right y x x' := (Y.triangle _ _ _).trans (add_le_add_right (f.2 x x') _)

/-- `f^* (x, y) = Y (f x, y)` (p. 158). -/
def upper (f : Hom X Y) : Bimod Y X where
  φ x y := Y.d (f.1 x) y
  left x' x y := (Y.triangle _ _ _).trans (add_le_add_left (f.2 x' x) _)
  right x y y' := Y.triangle _ _ _

/-- `Hom^X (α, φ) (z, y) = sup_x [φ (z, x) - α (y, x)]`, right adjoint to `- ∘ α` (p. 160). -/
noncomputable def homRight (α : Bimod X Y) (φ : Bimod X Z) : Bimod Y Z where
  φ z y := ⨆ x, (φ.φ z x - α.φ y x)
  left z' z y := iSup_le fun x => (tsub_le_tsub_right (φ.left z' z x) _).trans add_tsub_le_assoc
    |>.trans (add_le_add le_rfl (le_iSup (fun x => φ.φ z x - α.φ y x) x))
  right z y y' := iSup_le fun x => by
    refine tsub_le_iff_right.2 ?_
    calc φ.φ z x ≤ (φ.φ z x - α.φ y x) + α.φ y x := le_tsub_add
      _ ≤ (φ.φ z x - α.φ y x) + (Y.d y y' + α.φ y' x) := add_le_add le_rfl (α.left y y' x)
      _ ≤ ((⨆ x, (φ.φ z x - α.φ y x)) + Y.d y y') + α.φ y' x := by
          rw [← add_assoc]
          exact add_le_add (add_le_add (le_iSup (fun x => φ.φ z x - α.φ y x) x) le_rfl) le_rfl

/-- `Hom_Z (β, φ) (y, x) = sup_z [φ (z, x) - β (z, y)]`, right adjoint to `β ∘ -` (p. 160). -/
noncomputable def homLeft (β : Bimod Y Z) (φ : Bimod X Z) : Bimod X Y where
  φ y x := ⨆ z, (φ.φ z x - β.φ z y)
  left y' y x := iSup_le fun z => by
    refine tsub_le_iff_right.2 ?_
    calc φ.φ z x ≤ (φ.φ z x - β.φ z y) + β.φ z y := le_tsub_add
      _ ≤ (φ.φ z x - β.φ z y) + (β.φ z y' + Y.d y' y) := add_le_add le_rfl (β.right z y' y)
      _ ≤ (Y.d y' y + ⨆ z, (φ.φ z x - β.φ z y)) + β.φ z y' := by
          rw [add_comm (β.φ z y'), ← add_assoc, add_comm _ (Y.d y' y)]
          exact add_le_add (add_le_add le_rfl (le_iSup (fun z => φ.φ z x - β.φ z y) z)) le_rfl
  right y x x' := iSup_le fun z => (tsub_le_tsub_right (φ.right z x x') _).trans
      (by rw [add_comm (φ.φ z x), add_comm (φ.φ z x - _)]; exact add_tsub_le_assoc)
    |>.trans (add_le_add (le_iSup (fun z => φ.φ z x - β.φ z y) z) le_rfl)

/-- The distance on `Y ⊕ X` that a bimodule `φ : X ⇸ Y` puts on the sum: `Y` and `X` inside,
`φ (y, x)` from `Y` to `X` and `∞` from `X` to `Y` (p. 159). -/
def collage (X : Space.{u}) (Y : Space.{u}) (φ : Y → X → ℝ≥0∞) : Y ⊕ X → Y ⊕ X → ℝ≥0∞
  | .inl y, .inl y' => Y.d y y'
  | .inr x, .inr x' => X.d x x'
  | .inl y, .inr x => φ y x
  | .inr _, .inl _ => ⊤

/-- An adjoint pair `φ ⊣ ψ`: `1_X ⟶ ψ ∘ φ` and `φ ∘ ψ ⟶ 1_Y` (p. 163). -/
def IsAdjoint (φ : Bimod X Y) (ψ : Bimod Y X) : Prop :=
  (id X).Arr (ψ.comp φ) ∧ (φ.comp ψ).Arr (id Y)

/-- The trace `Tr (α)` of an endobimodule, defined as `inf_a α (a, a)`: the coequaliser of p. 165
read in the poset `R`, where parallel arrows are equal and the coequaliser is the coproduct. -/
noncomputable def trace {A : Space.{u}} (α : Bimod A A) : ℝ≥0∞ := ⨅ a, α.φ a a

end Bimod

/-- A Cauchy sequence of a space that need not be symmetric: its terms grow close in both orders.
The sequences are those of the proof (p. 164) of the Proposition of p. 163. -/
def CauchySeqR (Y : Space.{u}) (u : ℕ → Y) : Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ N, ∀ m ≥ N, ∀ n ≥ N, Y.d (u m) (u n) < ε

/-- A sequence converges to `a` when it grows close to `a` from both sides. -/
def ConvergesR (Y : Space.{u}) (u : ℕ → Y) (a : Y) : Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ N, ∀ n ≥ N, Y.d (u n) a < ε ∧ Y.d a (u n) < ε

/-- Cauchy completeness of a space that need not be symmetric: every Cauchy sequence converges.
The paper defines "Cauchy-complete" (p. 163) for symmetric spaces only; this reads it for every
space. -/
def CauchyComplete (Y : Space.{u}) : Prop :=
  ∀ u : ℕ → Y, CauchySeqR Y u → ∃ a, ConvergesR Y u a

/-! ## Kan quantification (pp. 161–163) -/

/-- The left Kan quantification `(φ ∘ f^*) (y) = inf_x [φ x + Y (f x, y)]` of `φ : X → R`
(p. 161). -/
noncomputable def lan {X : Space.{u}} {Y : Space.{v}} (f : X → Y) (φ : X → ℝ≥0∞) (y : Y) :
    ℝ≥0∞ :=
  ⨅ x, φ x + Y.d (f x) y

/-- The right Kan quantification `Hom^X (f_*, φ) (y) = sup_x [φ x - Y (y, f x)]` (p. 161). -/
noncomputable def ran {X : Space.{u}} {Y : Space.{v}} (f : X → Y) (φ : X → ℝ≥0∞) (y : Y) :
    ℝ≥0∞ :=
  ⨆ x, (φ x - Y.d y (f x))

/-- A function `φ : X → R` with Lipschitz constant `c`: `c · X (x, x') ≥ R (φ x, φ x')`
(pp. 151, 162). -/
def LipschitzR (X : Space.{u}) (c : ℝ≥0∞) (φ : X → ℝ≥0∞) : Prop :=
  ∀ x x', φ x' ≤ φ x + c * X.d x x'

/-! ## Free spaces (pp. 164–165) -/

/-- The cost `γ (x, x₁) + γ (x₁, x₂) + ... + γ (xₙ, x')` of the sequence `x₁ ... xₙ`, as printed
on p. 165. -/
def printedCost {X : Type u} (γ : X → X → ℝ≥0∞) : X → List X → X → ℝ≥0∞
  | x, [], x' => γ x x'
  | x, y :: l, x' => γ x y + printedCost γ y l x'

/-- The least-cost distance as printed on p. 165, `inf_{x₁ ... xₙ} [γ (x, x₁) + ... + γ (xₙ, x')]`.
-/
noncomputable def printedFree {X : Type u} (γ : X → X → ℝ≥0∞) (x x' : X) : ℝ≥0∞ :=
  ⨅ l, printedCost γ x l x'

open Classical in
/-- The cost of the path through `l` from `x`, ending at `x'`: the empty path costs `0` from `x`
to itself and is missing otherwise. -/
noncomputable def pathCost {X : Type u} (γ : X → X → ℝ≥0∞) : X → List X → X → ℝ≥0∞
  | x, [], x' => if x = x' then 0 else ⊤
  | x, y :: l, x' => γ x y + pathCost γ y l x'

/-- The least-cost distance of a `R`-graph `γ` over all paths, the empty one included. -/
noncomputable def freeDist {X : Type u} (γ : X → X → ℝ≥0∞) (x x' : X) : ℝ≥0∞ :=
  ⨅ l, pathCost γ x l x'

theorem pathCost_append {X : Type u} (γ : X → X → ℝ≥0∞) (x x' x'' : X) (l₁ l₂ : List X) :
    pathCost γ x (l₁ ++ l₂) x'' ≤ pathCost γ x l₁ x' + pathCost γ x' l₂ x'' := by
  induction l₁ generalizing x with
  | nil =>
    by_cases h : x = x'
    · subst h; simp [pathCost]
    · simp [pathCost, h]
  | cons y l ih =>
    simp only [List.cons_append, pathCost]
    exact (add_le_add le_rfl (ih y)).trans_eq (add_assoc _ _ _).symm

/-- The free space on an `R`-graph, with the least-cost distance over all paths (p. 165). -/
def free {X : Type u} (γ : X → X → ℝ≥0∞) : Space.{u} where
  pt := X
  d := freeDist γ
  d_self x := le_antisymm ((iInf_le _ []).trans_eq (by simp [pathCost])) bot_le
  triangle x x' x'' := by
    simp only [freeDist, ENNReal.iInf_add, ENNReal.add_iInf]
    exact le_iInf fun l₂ => le_iInf fun l₁ =>
      (iInf_le _ (l₁ ++ l₂)).trans (pathCost_append γ x x' x'' l₁ l₂)

end

end DisCoLean.LawvereMetric
