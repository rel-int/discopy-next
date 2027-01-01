/-
Continuous families of diagrams, and isotopies that keep the two sides fixed.
-/
import Canon.Lemmas.Autonomous.Hcomp
import Canon.Lemmas.Autonomous.Vcomp
import Canon.Lemmas.Autonomous.Pieces
import Canon.Lemmas.Autonomous.Sweep.Numbers
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuous families of diagrams

A family of diagrams over a parameter space is continuous when the frame and the positions of
the end points of the edges, of the boxes, of the inputs and of the outputs depend continuously
on the parameter, while the lengths of the lists and the labels stay the same.  A path in the
parameter space then gives a motion of diagrams.  Continuous families are closed under drawing
one diagram to the right of another and under drawing one above another.

The second half of the file treats isotopies that keep the two sides, the inputs and the outputs
fixed: they can be performed inside a larger diagram.
-/

open Set

namespace Autonomous

universe u

section ContFam

variable {P Q X Y β γ : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- A family of lists over a parameter space whose length is constant and whose `k`-th entry has
a position depending continuously on the parameter and a label that does not change. -/
def ContFam (l : P → List (X × β)) : Prop :=
  ∃ (n : ℕ) (x : P → Fin n → X) (b : Fin n → β),
    (∀ k, Continuous fun p => x p k) ∧ ∀ p, l p = List.ofFn fun k => (x p k, b k)

/-- The constant family of empty lists is continuous. -/
theorem ContFam.nil : ContFam (fun _ : P => ([] : List (X × β))) :=
  ⟨0, fun _ => Fin.elim0, Fin.elim0, fun k => k.elim0, fun _ => by simp⟩

/-- A single entry with a continuously moving position and a fixed label is a continuous family. -/
theorem ContFam.singleton {x : P → X} (hx : Continuous x) (b : β) :
    ContFam fun p => [(x p, b)] :=
  ⟨1, fun p _ => x p, fun _ => b, fun _ => hx, fun _ => by simp⟩

/-- A constant family of lists is continuous. -/
theorem ContFam.const (l : List (X × β)) : ContFam (fun _ : P => l) :=
  ⟨l.length, fun _ k => (l.get k).1, fun k => (l.get k).2, fun _ => continuous_const,
    fun _ => by simp⟩

/-- Continuous families of lists are closed under concatenation. -/
theorem ContFam.append {l l' : P → List (X × β)} (h : ContFam l) (h' : ContFam l') :
    ContFam fun p => l p ++ l' p := by
  obtain ⟨n, x, b, hx, hl⟩ := h
  obtain ⟨m, x', b', hx', hl'⟩ := h'
  refine ⟨n + m, fun p => Fin.append (x p) (x' p), Fin.append b b', fun k => ?_, fun p => ?_⟩
  · induction k using Fin.addCases with
    | left i => simpa using hx i
    | right j => simpa using hx' j
  · dsimp only
    rw [hl, hl', ← List.ofFn_fin_append]
    congr 1
    funext k
    induction k using Fin.addCases <;> simp

/-- A continuous family stays one when an entry with a continuously moving position and a fixed
label is put in front. -/
theorem ContFam.cons {x : P → X} (hx : Continuous x) (b : β) {l : P → List (X × β)}
    (h : ContFam l) : ContFam fun p => (x p, b) :: l p :=
  (ContFam.singleton hx b).append h

/-- A continuous family of lists pulls back along a continuous map of parameter spaces. -/
theorem ContFam.comp {l : P → List (X × β)} (h : ContFam l) {c : Q → P} (hc : Continuous c) :
    ContFam fun q => l (c q) := by
  obtain ⟨n, x, b, hx, hl⟩ := h
  exact ⟨n, fun q => x (c q), b, fun k => (hx k).comp hc, fun q => hl (c q)⟩

/-- A continuous family of lists over the real line is a continuous family over the times in the
unit interval. -/
theorem ContFam.continuousFamily {l : ℝ → List (X × β)} (h : ContFam l) :
    ContinuousFamily l := by
  obtain ⟨n, x, b, hx, hl⟩ := h
  exact ⟨n, x, b, fun k => (hx k).continuousOn, fun t _ => hl t⟩

/-- A continuous family of lists over the times in the unit interval is a continuous family over the
unit interval as a parameter space. -/
theorem ContinuousFamily.contFam {l : ℝ → List (X × β)} (h : ContinuousFamily l) :
    ContFam fun t : Icc (0 : ℝ) 1 => l t := by
  obtain ⟨n, x, b, hx, hl⟩ := h
  exact ⟨n, fun t => x t, b, fun k => continuousOn_iff_continuous_domRestrict.1 (hx k),
    fun t => hl t t.2⟩

end ContFam

namespace Diagram

variable {S : Signature.{u}}

section Family

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-- A continuous family of diagrams over a parameter space: the frame, the end points of the
edges, the boxes, the inputs and the outputs depend continuously on the parameter; the lengths
of the lists, the object variables of the edges and the other labels do not change. -/
def IsContFamily (F : P → Diagram S) : Prop :=
  Continuous (fun p => (F p).left) ∧ Continuous (fun p => (F p).right) ∧
  Continuous (fun p => (F p).bottom) ∧ Continuous (fun p => (F p).top) ∧
  ContFam (fun p => (F p).edges.map fun e => ((e.src, e.tgt), e.obj)) ∧
  ContFam (fun p => (F p).boxes) ∧ ContFam (fun p => (F p).ins) ∧ ContFam (fun p => (F p).outs)

/-- A continuous family of diagrams pulls back along a continuous map of parameter spaces. -/
theorem IsContFamily.comp {F : P → Diagram S} (h : IsContFamily F) {c : Q → P}
    (hc : Continuous c) : IsContFamily fun q => F (c q) :=
  ⟨h.1.comp hc, h.2.1.comp hc, h.2.2.1.comp hc, h.2.2.2.1.comp hc, h.2.2.2.2.1.comp hc,
    h.2.2.2.2.2.1.comp hc, h.2.2.2.2.2.2.1.comp hc, h.2.2.2.2.2.2.2.comp hc⟩

/-- A constant family of diagrams is continuous. -/
theorem IsContFamily.const (D : Diagram S) : IsContFamily (fun _ : P => D) :=
  ⟨continuous_const, continuous_const, continuous_const, continuous_const, ContFam.const _,
    ContFam.const _, ContFam.const _, ContFam.const _⟩

/-- A continuous family over the real line restricts to a motion. -/
theorem IsContFamily.isMotion {γ : ℝ → Diagram S} (h : IsContFamily γ) : IsMotion γ :=
  PointsMove.isMotion ⟨h.1.continuousOn, h.2.1.continuousOn, h.2.2.1.continuousOn, h.2.2.2.1.continuousOn,
    h.2.2.2.2.1.continuousFamily, h.2.2.2.2.2.1.continuousFamily,
    h.2.2.2.2.2.2.1.continuousFamily, h.2.2.2.2.2.2.2.continuousFamily⟩

/-- A motion is a continuous family over the unit interval. -/
theorem IsMotion.isContFamily {γ : ℝ → Diagram S} (h : IsMotion γ) :
    IsContFamily fun t : Icc (0 : ℝ) 1 => γ t :=
  ⟨continuousOn_iff_continuous_domRestrict.1 h.1, continuousOn_iff_continuous_domRestrict.1 h.2.1,
    continuousOn_iff_continuous_domRestrict.1 h.2.2.1,
    continuousOn_iff_continuous_domRestrict.1 h.2.2.2.1, h.2.2.2.2.1.contFam,
    h.2.2.2.2.2.1.contFam, h.2.2.2.2.2.2.1.contFam, h.2.2.2.2.2.2.2.1.contFam⟩

/-- The two ends of a path in a continuous family of diagrams move to one another. -/
theorem IsContFamily.moves {F : P → Diagram S} (h : IsContFamily F) (c : ℝ → P)
    (hc : Continuous c) : (F (c 0)).Moves (F (c 1)) :=
  ⟨fun t => F (c t), (h.comp hc).isMotion, rfl, rfl⟩

/-- Drawing the diagrams of one continuous family to the right of those of another gives a
continuous family. -/
theorem IsContFamily.hcomp {F G : P → Diagram S} (hF : IsContFamily F) (hG : IsContFamily G)
    (h₁ : ∀ p, (F p).right = (G p).left) (h₂ : ∀ p, (F p).outs = (G p).ins) :
    IsContFamily fun p => (F p).hcomp (G p) (h₁ p) (h₂ p) := by
  refine ⟨hF.1, hG.2.1, hF.2.2.1.min hG.2.2.1, hF.2.2.2.1.max hG.2.2.2.1, ?_, ?_,
    hF.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2⟩
  · simpa [Diagram.hcomp] using hF.2.2.2.2.1.append hG.2.2.2.2.1
  · exact hF.2.2.2.2.2.1.append hG.2.2.2.2.2.1

/-- Drawing the diagrams of one continuous family above those of another gives a continuous
family. -/
theorem IsContFamily.vcomp {F G : P → Diagram S} (hF : IsContFamily F) (hG : IsContFamily G)
    (h₁ : ∀ p, (F p).left = (G p).left) (h₂ : ∀ p, (F p).right = (G p).right)
    (h₃ : ∀ p, ∃ α β : ℝ, Separated (F p) (G p) α β) :
    IsContFamily fun p => (F p).vcomp (G p) (h₁ p) (h₂ p) (h₃ p) := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1.min hG.2.2.1, hF.2.2.2.1.max hG.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa [Diagram.vcomp] using hF.2.2.2.2.1.append hG.2.2.2.2.1
  · exact hF.2.2.2.2.2.1.append hG.2.2.2.2.2.1
  · exact hF.2.2.2.2.2.2.1.append hG.2.2.2.2.2.2.1
  · exact hF.2.2.2.2.2.2.2.append hG.2.2.2.2.2.2.2

end Family

/-! ### Total forms of the two compositions -/

open Classical in
/-- The diagram `D` followed by the diagram `E`, when they can be composed; otherwise `D`. -/
noncomputable def comp (D E : Diagram S) : Diagram S :=
  if h : D.right = E.left ∧ D.outs = E.ins then D.hcomp E h.1 h.2 else D

open Classical in
/-- The diagram `D` drawn above the diagram `E`, when they have the same sides and are separated
by a line; otherwise `D`. -/
noncomputable def stack (D E : Diagram S) : Diagram S :=
  if h : D.left = E.left ∧ D.right = E.right ∧ ∃ α β : ℝ, Separated D E α β then
    D.vcomp E h.1 h.2.1 h.2.2 else D

/-- The composite of two composable diagrams is the first drawn to the left of the second. -/
theorem comp_eq (D E : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    D.comp E = D.hcomp E h₁ h₂ :=
  dif_pos ⟨h₁, h₂⟩

/-- The stack of two diagrams with the same sides that are separated by a line is the first drawn
above the second. -/
theorem stack_eq (D E : Diagram S) (h₁ : D.left = E.left) (h₂ : D.right = E.right)
    (h₃ : ∃ α β : ℝ, Separated D E α β) : D.stack E = D.vcomp E h₁ h₂ h₃ :=
  dif_pos ⟨h₁, h₂, h₃⟩

section Family

variable {P : Type*} [TopologicalSpace P]

/-- The composites of two continuous families of diagrams that can be composed at every parameter
form a continuous family. -/
theorem IsContFamily.comp' {F G : P → Diagram S} (hF : IsContFamily F) (hG : IsContFamily G)
    (h₁ : ∀ p, (F p).right = (G p).left) (h₂ : ∀ p, (F p).outs = (G p).ins) :
    IsContFamily fun p => (F p).comp (G p) := by
  simpa only [comp_eq _ _ (h₁ _) (h₂ _)] using hF.hcomp hG h₁ h₂

/-- The stacks of two continuous families of diagrams that can be stacked at every parameter form a
continuous family. -/
theorem IsContFamily.stack {F G : P → Diagram S} (hF : IsContFamily F) (hG : IsContFamily G)
    (h₁ : ∀ p, (F p).left = (G p).left) (h₂ : ∀ p, (F p).right = (G p).right)
    (h₃ : ∀ p, ∃ α β : ℝ, Separated (F p) (G p) α β) :
    IsContFamily fun p => (F p).stack (G p) := by
  simpa only [stack_eq _ _ (h₁ _) (h₂ _) (h₃ _)] using hF.vcomp hG h₁ h₂ h₃

end Family

/-- The composition of diagrams is associative. -/
theorem comp_assoc (D E F : Diagram S) (h₁ : D.right = E.left) (h₂ : D.outs = E.ins)
    (h₃ : E.right = F.left) (h₄ : E.outs = F.ins) :
    (D.comp E).comp F = D.comp (E.comp F) := by
  rw [comp_eq D E h₁ h₂, comp_eq E F h₃ h₄, comp_eq (D.hcomp E h₁ h₂) F h₃ h₄,
    comp_eq D (E.hcomp F h₃ h₄) h₁ h₂]
  exact ext_data rfl rfl (min_assoc _ _ _) (max_assoc _ _ _) (List.append_assoc _ _ _)
    (List.append_assoc _ _ _) rfl rfl

/-! ### Diagrams that show the same picture -/

/-- Every diagram shows the same picture as itself. -/
theorem SamePicture.refl (D : Diagram S) : D.SamePicture D :=
  ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Showing the same picture is a symmetric relation. -/
theorem SamePicture.symm {D D' : Diagram S} (h : D.SamePicture D') : D'.SamePicture D :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun b => (h.2.2.2.2.1 b).symm,
    fun p w => (h.2.2.2.2.2 p w).symm⟩

/-- Showing the same picture is a transitive relation. -/
theorem SamePicture.trans {D D' D'' : Diagram S} (h : D.SamePicture D')
    (h' : D'.SamePicture D'') : D.SamePicture D'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    fun b => (h.2.2.2.2.1 b).trans (h'.2.2.2.2.1 b),
    fun p w => (h.2.2.2.2.2 p w).trans (h'.2.2.2.2.2 p w)⟩

/-- Diagrams with the same sides, inputs and outputs and the same edges and boxes, listed in any
order, show the same picture. -/
theorem SamePicture.of_mem_iff {D D' : Diagram S} (h₁ : D.left = D'.left)
    (h₂ : D.right = D'.right) (h₃ : D.ins = D'.ins) (h₄ : D.outs = D'.outs)
    (h₅ : ∀ b, b ∈ D.boxes ↔ b ∈ D'.boxes) (h₆ : ∀ e, e ∈ D.edges ↔ e ∈ D'.edges) :
    D.SamePicture D' :=
  ⟨h₁, h₂, h₃, h₄, h₅, fun _ _ =>
    ⟨fun ⟨e, he, h⟩ => ⟨e, (h₆ e).1 he, h⟩, fun ⟨e, he, h⟩ => ⟨e, (h₆ e).2 he, h⟩⟩⟩

/-- Composition respects showing the same picture. -/
theorem SamePicture.comp {D D' E E' : Diagram S} (h : D.SamePicture D') (k : E.SamePicture E')
    (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) :
    (D.comp E).SamePicture (D'.comp E') := by
  have h₁' : D'.right = E'.left := by rw [← h.2.1, h₁, k.1]
  have h₂' : D'.outs = E'.ins := by rw [← h.2.2.2.1, h₂, k.2.2.1]
  rw [comp_eq D E h₁ h₂, comp_eq D' E' h₁' h₂']
  refine ⟨h.1, k.2.1, h.2.2.1, k.2.2.2.1, fun b => ?_, fun p w => ?_⟩
  · change b ∈ D.boxes ++ E.boxes ↔ b ∈ D'.boxes ++ E'.boxes
    rw [List.mem_append, List.mem_append, h.2.2.2.2.1 b, k.2.2.2.2.1 b]
  · change (∃ e ∈ D.edges ++ E.edges, _) ↔ (∃ e ∈ D'.edges ++ E'.edges, _)
    have hD := h.2.2.2.2.2 p w
    have hE := k.2.2.2.2.2 p w
    constructor
    · rintro ⟨e, he, hw⟩
      rcases List.mem_append.1 he with he | he
      · obtain ⟨e', he', hw'⟩ := hD.1 ⟨e, he, hw⟩
        exact ⟨e', List.mem_append_left _ he', hw'⟩
      · obtain ⟨e', he', hw'⟩ := hE.1 ⟨e, he, hw⟩
        exact ⟨e', List.mem_append_right _ he', hw'⟩
    · rintro ⟨e, he, hw⟩
      rcases List.mem_append.1 he with he | he
      · obtain ⟨e', he', hw'⟩ := hD.2 ⟨e, he, hw⟩
        exact ⟨e', List.mem_append_left _ he', hw'⟩
      · obtain ⟨e', he', hw'⟩ := hE.2 ⟨e, he, hw⟩
        exact ⟨e', List.mem_append_right _ he', hw'⟩

/-! ### Isotopies that keep the sides fixed -/

/-- The diagram `D` moves to the diagram `D'` by a motion during which the two sides, the inputs
and the outputs stay the same. -/
def MovesRel (D D' : Diagram S) : Prop :=
  ∃ γ : ℝ → Diagram S, IsMotion γ ∧ γ 0 = D ∧ γ 1 = D' ∧
    ∀ t, (γ t).left = D.left ∧ (γ t).right = D.right ∧ (γ t).ins = D.ins ∧ (γ t).outs = D.outs

/-- Planar isotopy with the two sides, the inputs and the outputs kept fixed: the equivalence
relation generated by showing the same picture and by motions that keep them fixed. -/
def IsoRel (D D' : Diagram S) : Prop :=
  Relation.EqvGen (fun D D' => D.SamePicture D' ∨ D.MovesRel D') D D'

/-- A motion that keeps the sides fixed is a motion. -/
theorem MovesRel.moves {D D' : Diagram S} (h : D.MovesRel D') : D.Moves D' := by
  obtain ⟨γ, hγ, h0, h1, -⟩ := h
  exact ⟨γ, hγ, h0, h1⟩

/-- Diagrams that are isotopic with the sides kept fixed are planar isotopic. -/
theorem IsoRel.planarIsotopic {D D' : Diagram S} (h : D.IsoRel D') : D.PlanarIsotopic D' := by
  refine Relation.EqvGen.mono (fun a b hab => ?_) _ _ h
  exact hab.imp id MovesRel.moves

/-- Isotopy with the sides kept fixed is reflexive. -/
theorem IsoRel.refl (D : Diagram S) : D.IsoRel D := Relation.EqvGen.refl D

/-- Isotopy with the sides kept fixed is symmetric. -/
theorem IsoRel.symm {D D' : Diagram S} (h : D.IsoRel D') : D'.IsoRel D :=
  Relation.EqvGen.symm _ _ h

/-- Isotopy with the sides kept fixed is transitive. -/
theorem IsoRel.trans {D D' D'' : Diagram S} (h : D.IsoRel D') (h' : D'.IsoRel D'') :
    D.IsoRel D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Diagrams that show the same picture are isotopic with the sides kept fixed. -/
theorem SamePicture.isoRel {D D' : Diagram S} (h : D.SamePicture D') : D.IsoRel D' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- The two ends of a motion that keeps the sides fixed are isotopic with the sides kept fixed. -/
theorem MovesRel.isoRel {D D' : Diagram S} (h : D.MovesRel D') : D.IsoRel D' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- An isotopy that keeps the sides fixed keeps the sides, the inputs and the outputs. -/
theorem IsoRel.frame {D D' : Diagram S} (h : D.IsoRel D') :
    D.left = D'.left ∧ D.right = D'.right ∧ D.ins = D'.ins ∧ D.outs = D'.outs := by
  induction h with
  | rel D D' h =>
    rcases h with h | ⟨γ, -, h0, h1, hγ⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · have := hγ 1
      rw [h1] at this
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
  | refl D => exact ⟨rfl, rfl, rfl, rfl⟩
  | symm D D' _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, ih.2.2.2.symm⟩
  | trans D D' D'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, ih.2.2.1.trans ih'.2.2.1,
      ih.2.2.2.trans ih'.2.2.2⟩

/-- A continuous family over the unit interval whose sides, inputs and outputs do not change
gives a motion that keeps them fixed. -/
theorem IsContFamily.movesRel {F : Icc (0 : ℝ) 1 → Diagram S} (h : IsContFamily F)
    (hfix : ∀ t, (F t).left = (F ⟨0, by simp⟩).left ∧ (F t).right = (F ⟨0, by simp⟩).right ∧
      (F t).ins = (F ⟨0, by simp⟩).ins ∧ (F t).outs = (F ⟨0, by simp⟩).outs) :
    (F ⟨0, by simp⟩).MovesRel (F ⟨1, by simp⟩) := by
  refine ⟨fun t => F (projIcc 0 1 zero_le_one t), (h.comp continuous_projIcc).isMotion, ?_, ?_,
    fun t => hfix _⟩
  · exact congrArg F (projIcc_of_mem zero_le_one (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
  · exact congrArg F (projIcc_of_mem zero_le_one (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1))

/-- A motion of the first factor that keeps its sides fixed gives such a motion of the composite. -/
theorem MovesRel.comp_left {D D' : Diagram S} (h : D.MovesRel D') (E : Diagram S)
    (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) : (D.comp E).MovesRel (D'.comp E) := by
  obtain ⟨γ, hγ, h0, h1, hfix⟩ := h
  have hF : IsContFamily fun t : Icc (0 : ℝ) 1 => (γ t).comp E :=
    hγ.isContFamily.comp' (IsContFamily.const E) (fun t => (hfix t).2.1.trans h₁)
      (fun t => (hfix t).2.2.2.trans h₂)
  have := hF.movesRel (fun t => by
    rw [comp_eq _ _ ((hfix t).2.1.trans h₁) ((hfix t).2.2.2.trans h₂),
      comp_eq _ _ ((hfix _).2.1.trans h₁) ((hfix _).2.2.2.trans h₂)]
    exact ⟨(hfix t).1.trans (hfix _).1.symm, rfl, (hfix t).2.2.1.trans (hfix _).2.2.1.symm, rfl⟩)
  simpa only [h0, h1] using this

/-- A motion of the second factor that keeps its sides fixed gives such a motion of the composite.
-/
theorem MovesRel.comp_right {E E' : Diagram S} (h : E.MovesRel E') (D : Diagram S)
    (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) : (D.comp E).MovesRel (D.comp E') := by
  obtain ⟨γ, hγ, h0, h1, hfix⟩ := h
  have hF : IsContFamily fun t : Icc (0 : ℝ) 1 => D.comp (γ t) :=
    (IsContFamily.const D).comp' hγ.isContFamily (fun t => h₁.trans (hfix t).1.symm)
      (fun t => h₂.trans (hfix t).2.2.1.symm)
  have := hF.movesRel (fun t => by
    rw [comp_eq _ _ (h₁.trans (hfix t).1.symm) (h₂.trans (hfix t).2.2.1.symm),
      comp_eq _ _ (h₁.trans (hfix _).1.symm) (h₂.trans (hfix _).2.2.1.symm)]
    exact ⟨rfl, (hfix t).2.1.trans (hfix _).2.1.symm, rfl,
      (hfix t).2.2.2.trans (hfix _).2.2.2.symm⟩)
  simpa only [h0, h1] using this

/-- An isotopy of the first factor that keeps its sides fixed gives one of the composite. -/
theorem IsoRel.comp_left {D D' : Diagram S} (h : D.IsoRel D') (E : Diagram S)
    (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) : (D.comp E).IsoRel (D'.comp E) := by
  induction h with
  | rel D D' h =>
    rcases h with h | h
    · exact (h.comp (SamePicture.refl E) h₁ h₂).isoRel
    · exact (h.comp_left E h₁ h₂).isoRel
  | refl D => exact IsoRel.refl _
  | symm D D' h ih =>
    have hf := IsoRel.frame h
    exact (ih (hf.2.1.trans h₁) (hf.2.2.2.trans h₂)).symm
  | trans D D' D'' h _ ih ih' =>
    have hf := IsoRel.frame h
    exact (ih h₁ h₂).trans (ih' (hf.2.1.symm.trans h₁) (hf.2.2.2.symm.trans h₂))

/-- An isotopy of the second factor that keeps its sides fixed gives one of the composite. -/
theorem IsoRel.comp_right {E E' : Diagram S} (h : E.IsoRel E') (D : Diagram S)
    (h₁ : D.right = E.left) (h₂ : D.outs = E.ins) : (D.comp E).IsoRel (D.comp E') := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · exact ((SamePicture.refl D).comp h h₁ h₂).isoRel
    · exact (h.comp_right D h₁ h₂).isoRel
  | refl E => exact IsoRel.refl _
  | symm E E' h ih =>
    have hf := IsoRel.frame h
    exact (ih (h₁.trans hf.1.symm) (h₂.trans hf.2.2.1.symm)).symm
  | trans E E' E'' h _ ih ih' =>
    have hf := IsoRel.frame h
    exact (ih h₁ h₂).trans (ih' (h₁.trans hf.1) (h₂.trans hf.2.2.1))

end Diagram

end Autonomous
