import DisCoLean.Graphical.Term
import DisCoLean.Graphical.Wiring
import Mathlib.Basic.Finite.Sum

/-!
# The diagrams of symmetric traced categories

A diagram is a finite set of boxes with a bijection that wires them, up to
isomorphism: what is left of the drawings of P. Selinger, *A survey of graphical
languages for monoidal categories* (arXiv:0908.3347), Section 5.7, when only
what is connected to what matters.

Each wire starts at an input of the diagram or at an output of a box, and ends
at an output of the diagram or at an input of a box. Closed loops meet no box,
so they are kept apart, one variable for each.
-/

namespace DisCoLean.Graphical

open Wiring

universe u v

/-- The inputs of a family of boxes. -/
def In (S : Signature.{u, v}) {N : Type} (box : N → S.Box) : Type := Σ n, (S.dom (box n)).Wire

/-- The outputs of a family of boxes. -/
def Out (S : Signature.{u, v}) {N : Type} (box : N → S.Box) : Type := Σ n, (S.cod (box n)).Wire

/-- The variable that labels an input of a box. -/
def In.label (S : Signature.{u, v}) {N : Type} (box : N → S.Box) (p : In S box) : S.Ob :=
  (S.dom (box p.1)).label p.2

/-- The variable that labels an output of a box. -/
def Out.label (S : Signature.{u, v}) {N : Type} (box : N → S.Box) (p : Out S box) : S.Ob :=
  (S.cod (box p.1)).label p.2

/-- A diagram: finitely many boxes, a bijection that wires them, and closed loops. -/
structure Diagram (S : Signature.{u, v}) (X Y : Obj S.Ob) where
  /-- The boxes, by name. -/
  N : Type
  finite : Finite N
  /-- The morphism variable of each box. -/
  box : N → S.Box
  /-- Where each wire goes. -/
  wire : X.Wire ⊕ Out S box ≃ Y.Wire ⊕ In S box
  /-- The two ends of a wire have the same object variable. -/
  labelled : Labelled (Sum.elim X.label (Out.label S box)) (Sum.elim Y.label (In.label S box)) wire
  /-- The object variables of the closed loops. -/
  loops : Multiset S.Ob

namespace Diagram

  variable {S : Signature.{u, v}} {X Y Z X' Y' A B : Obj S.Ob}

  /-- Rename the boxes that the start of a wire is on. -/
  def mapOut {N N' : Type} {b : N → S.Box} {b' : N' → S.Box} (σ : N → N') (h : ∀ n, b n = b' (σ n)) :
      X.Wire ⊕ Out S b → X.Wire ⊕ Out S b'
    | .inl x => .inl x
    | .inr ⟨n, w⟩ => .inr ⟨σ n, h n ▸ w⟩

  /-- Rename the boxes that the end of a wire is on. -/
  def mapIn {N N' : Type} {b : N → S.Box} {b' : N' → S.Box} (σ : N → N') (h : ∀ n, b n = b' (σ n)) :
      X.Wire ⊕ In S b → X.Wire ⊕ In S b'
    | .inl x => .inl x
    | .inr ⟨n, w⟩ => .inr ⟨σ n, h n ▸ w⟩

  /-- Isomorphism of diagrams: a bijection between the boxes that keeps their
  variables and their wires, and the same closed loops. -/
  def Iso (d e : Diagram S X Y) : Prop :=
    ∃ (σ : d.N ≃ e.N) (h : ∀ n, d.box n = e.box (σ n)),
      d.loops = e.loops ∧ ∀ p, e.wire (mapOut σ h p) = mapIn σ h (d.wire p)

  /-! ### The operations -/

  /-- A diagram with no box. -/
  def ofPerm (e : X.Wire ≃ Y.Wire) (h : ∀ p, Y.label (e p) = X.label p) : Diagram S X Y where
    N := Empty
    finite := inferInstance
    box := Empty.elim
    wire :=
      have : IsEmpty (Out S Empty.elim) := ⟨fun p => p.1.elim⟩
      have : IsEmpty (In S Empty.elim) := ⟨fun p => p.1.elim⟩
      Equiv.sumCongr e (Equiv.equivOfIsEmpty _ _)
    labelled := by rintro (p | p); exacts [h p, p.1.elim]
    loops := 0

  /-- The diagram with one box. -/
  def ofBox (S : Signature.{u, v}) (b : S.Box) : Diagram S (S.dom b) (S.cod b) where
    N := Unit
    finite := inferInstance
    box _ := b
    wire := ⟨fun | .inl x => .inr ⟨(), x⟩ | .inr ⟨_, y⟩ => .inl y,
      fun | .inl y => .inr ⟨(), y⟩ | .inr ⟨_, x⟩ => .inl x,
      by rintro (_ | ⟨_, _⟩) <;> rfl, by rintro (_ | ⟨_, _⟩) <;> rfl⟩
    labelled := by rintro (_ | ⟨_, _⟩) <;> rfl
    loops := 0

  /-- The outputs of two families of boxes. -/
  def outSum {N N' : Type} (b : N → S.Box) (b' : N' → S.Box) :
      Out S (Sum.elim b b') ≃ Out S b ⊕ Out S b' := Equiv.sumSigmaDistrib _

  /-- The inputs of two families of boxes. -/
  def inSum {N N' : Type} (b : N → S.Box) (b' : N' → S.Box) :
      In S (Sum.elim b b') ≃ In S b ⊕ In S b' := Equiv.sumSigmaDistrib _

  section Comp

    variable (f : Diagram S X Y) (g : Diagram S Y Z)

    /-- The wires of the composition: those of `f`, then those of `g`. -/
    def compWire : X.Wire ⊕ Out S (Sum.elim f.box g.box) ≃ Z.Wire ⊕ In S (Sum.elim f.box g.box) :=
      (Equiv.sumCongr (.refl _) (outSum f.box g.box)).trans <|
        (Equiv.sumAssoc _ _ _).symm.trans <| (Equiv.sumCongr f.wire (.refl _)).trans <|
        (right _ _ _).trans <| (Equiv.sumCongr g.wire (.refl _)).trans <|
        (right _ _ _).trans <| (Equiv.sumAssoc _ _ _).trans <|
        (Equiv.sumCongr (.refl _) (inSum f.box g.box).symm)

    /-- The composition of diagrams. -/
    def comp : Diagram S X Z where
      N := f.N ⊕ g.N
      finite := have := f.finite; have := g.finite; inferInstance
      box := Sum.elim f.box g.box
      wire := compWire f g
      labelled := by
        have h2 : ∀ q : Z.Wire ⊕ In S g.box, Sum.elim Z.label (In.label S (Sum.elim f.box g.box))
            (Sum.map id (inSum f.box g.box).symm (Equiv.sumAssoc _ _ _ (right _ _ _ (.inl q)))) =
            Sum.elim Z.label (In.label S g.box) q := by rintro (_ | _) <;> rfl
        have h1 : ∀ q : Y.Wire ⊕ In S f.box, Sum.elim Z.label (In.label S (Sum.elim f.box g.box))
            (Sum.map id (inSum f.box g.box).symm (Equiv.sumAssoc _ _ _ (right _ _ _
              (Sum.map g.wire id (right _ _ _ (.inl q)))))) = Sum.elim Y.label (In.label S f.box) q := by
          rintro (y | _)
          · exact (h2 _).trans (g.labelled (.inl y))
          · rfl
        rintro (x | ⟨n | n, w⟩)
        · exact (h1 _).trans (f.labelled (.inl x))
        · exact (h1 _).trans (f.labelled (.inr ⟨n, w⟩))
        · exact (h2 _).trans (g.labelled (.inr ⟨n, w⟩))
      loops := f.loops + g.loops

    /-- Where a wire of the second diagram ends in the composite. -/
    def last : Z.Wire ⊕ In S g.box → Z.Wire ⊕ In S (f.comp g).box
      | .inl z => .inl z
      | .inr ⟨n, w⟩ => .inr ⟨.inr n, w⟩

    /-- Where a wire of the first diagram ends in the composite. -/
    def next : Y.Wire ⊕ In S f.box → Z.Wire ⊕ In S (f.comp g).box
      | .inl y => last f g (g.wire (.inl y))
      | .inr ⟨n, w⟩ => .inr ⟨.inl n, w⟩

    theorem comp_last (q : Z.Wire ⊕ In S g.box) : (Sum.map id (inSum f.box g.box).symm
        (Equiv.sumAssoc _ _ _ (right _ _ _ (.inl q)))) = last f g q := by
      rcases q with _ | ⟨_, _⟩ <;> rfl

    theorem comp_next (q : Y.Wire ⊕ In S f.box) : (Sum.map id (inSum f.box g.box).symm
        (Equiv.sumAssoc _ _ _ (right _ _ _ (Sum.map g.wire id (right _ _ _ (.inl q)))))) =
        next f g q := by
      rcases q with _ | ⟨_, _⟩
      · exact comp_last f g _
      · rfl

    theorem comp_inl (x : X.Wire) : (f.comp g).wire (.inl x) = next f g (f.wire (.inl x)) :=
      comp_next f g _

    theorem comp_left (n : f.N) (w : (S.cod (f.box n)).Wire) :
        (f.comp g).wire (.inr ⟨.inl n, w⟩) = next f g (f.wire (.inr ⟨n, w⟩)) := comp_next f g _

    theorem comp_right (n : g.N) (w : (S.cod (g.box n)).Wire) :
        (f.comp g).wire (.inr ⟨.inr n, w⟩) = last f g (g.wire (.inr ⟨n, w⟩)) := comp_last f g _

  end Comp

  attribute [irreducible] compWire

  section Tensor

    variable (f : Diagram S X Y) (g : Diagram S X' Y')

    /-- The wires of the tensor: those of `f` and those of `g`. -/
    def tensorWire : (Obj.tensor X X').Wire ⊕ Out S (Sum.elim f.box g.box) ≃
        (Obj.tensor Y Y').Wire ⊕ In S (Sum.elim f.box g.box) :=
      (Equiv.sumCongr (.refl _) (outSum f.box g.box)).trans <|
        (Equiv.sumSumSumComm _ _ _ _).trans <| (Equiv.sumCongr f.wire g.wire).trans <|
        (Equiv.sumSumSumComm _ _ _ _).trans <| (Equiv.sumCongr (.refl _) (inSum f.box g.box).symm)

    /-- The tensor of diagrams, side by side. -/
    def tensor : Diagram S (.tensor X X') (.tensor Y Y') where
      N := f.N ⊕ g.N
      finite := have := f.finite; have := g.finite; inferInstance
      box := Sum.elim f.box g.box
      wire := tensorWire f g
      labelled := by
        have h : ∀ q : (Y.Wire ⊕ In S f.box) ⊕ (Y'.Wire ⊕ In S g.box),
            Sum.elim (Obj.tensor Y Y').label (In.label S (Sum.elim f.box g.box))
              (Sum.map id (inSum f.box g.box).symm (Equiv.sumSumSumComm _ _ _ _ q)) =
            Sum.elim (Sum.elim Y.label (In.label S f.box)) (Sum.elim Y'.label (In.label S g.box)) q := by
          rintro ((_ | _) | (_ | _)) <;> rfl
        rintro ((x | x) | ⟨n | n, w⟩)
        · exact (h (.inl _)).trans (f.labelled (.inl x))
        · exact (h (.inr _)).trans (g.labelled (.inl x))
        · exact (h (.inl _)).trans (f.labelled (.inr ⟨n, w⟩))
        · exact (h (.inr _)).trans (g.labelled (.inr ⟨n, w⟩))
      loops := f.loops + g.loops

    /-- Where a wire of the first diagram ends in the tensor. -/
    def onLeft : Y.Wire ⊕ In S f.box → (Obj.tensor Y Y').Wire ⊕ In S (f.tensor g).box
      | .inl y => .inl (.inl y)
      | .inr ⟨n, w⟩ => .inr ⟨.inl n, w⟩

    /-- Where a wire of the second diagram ends in the tensor. -/
    def onRight : Y'.Wire ⊕ In S g.box → (Obj.tensor Y Y').Wire ⊕ In S (f.tensor g).box
      | .inl y => .inl (.inr y)
      | .inr ⟨n, w⟩ => .inr ⟨.inr n, w⟩

    theorem tensor_onLeft (q : Y.Wire ⊕ In S f.box) : (Sum.map id (inSum f.box g.box).symm
        (Equiv.sumSumSumComm Y.Wire _ Y'.Wire _ (.inl q))) = onLeft f g q := by
      rcases q with _ | ⟨_, _⟩ <;> rfl

    theorem tensor_onRight (q : Y'.Wire ⊕ In S g.box) : (Sum.map id (inSum f.box g.box).symm
        (Equiv.sumSumSumComm Y.Wire _ Y'.Wire _ (.inr q))) = onRight f g q := by
      rcases q with _ | ⟨_, _⟩ <;> rfl

    theorem tensor_inl (x : X.Wire) :
        (f.tensor g).wire (.inl (.inl x)) = onLeft f g (f.wire (.inl x)) := tensor_onLeft f g _

    theorem tensor_inr (x : X'.Wire) :
        (f.tensor g).wire (.inl (.inr x)) = onRight f g (g.wire (.inl x)) := tensor_onRight f g _

    theorem tensor_left (n : f.N) (w : (S.cod (f.box n)).Wire) :
        (f.tensor g).wire (.inr ⟨.inl n, w⟩) = onLeft f g (f.wire (.inr ⟨n, w⟩)) :=
      tensor_onLeft f g _

    theorem tensor_right (n : g.N) (w : (S.cod (g.box n)).Wire) :
        (f.tensor g).wire (.inr ⟨.inr n, w⟩) = onRight f g (g.wire (.inr ⟨n, w⟩)) :=
      tensor_onRight f g _

  end Tensor

  attribute [irreducible] tensorWire

  /-- The wiring of a diagram, with the wires of `X` last. -/
  def toTrace (f : Diagram S (.tensor A X) (.tensor B X)) :
      (A.Wire ⊕ Out S f.box) ⊕ X.Wire ≃ (B.Wire ⊕ In S f.box) ⊕ X.Wire :=
    (right A.Wire X.Wire (Out S f.box)).trans (f.wire.trans (right B.Wire (In S f.box) X.Wire))

  theorem toTrace_labelled (f : Diagram S (.tensor A X) (.tensor B X)) :
      Labelled (Sum.elim (Sum.elim A.label (Out.label S f.box)) X.label)
        (Sum.elim (Sum.elim B.label (In.label S f.box)) X.label) f.toTrace := by
    refine Labelled.trans (m := Sum.elim (Sum.elim A.label X.label) (Out.label S f.box)) ?_
      (Labelled.trans (m := Sum.elim (Sum.elim B.label X.label) (In.label S f.box)) f.labelled ?_)
    · rintro ((_ | _) | _) <;> rfl
    · rintro ((_ | _) | _) <;> rfl

  /-- The trace of a diagram: its last outputs are joined to its last inputs. -/
  def trace (X : Obj S.Ob) (f : Diagram S (.tensor A X) (.tensor B X)) : Diagram S A B where
    N := f.N
    finite := f.finite
    box := f.box
    wire := Wiring.trace X f.toTrace
    labelled := Labelled.trace X f.toTrace_labelled
    loops := f.loops + Wiring.loops X f.toTrace

end Diagram

/-- The diagram of a term. -/
def Term.diagram {S : Signature.{u, v}} : {X Y : Obj S.Ob} → Term S X Y → Diagram S X Y
  | _, _, .id X => .ofPerm (Sym.id X).perm (Sym.id X).label_perm
  | _, _, .comp f g => f.diagram.comp g.diagram
  | _, _, .tensor f g => f.diagram.tensor g.diagram
  | _, _, .assoc X Y Z => .ofPerm (Sym.assoc X Y Z).perm (Sym.assoc X Y Z).label_perm
  | _, _, .assocInv X Y Z => .ofPerm (Sym.assocInv X Y Z).perm (Sym.assocInv X Y Z).label_perm
  | _, _, .leftUnitor X => .ofPerm (Sym.leftUnitor X).perm (Sym.leftUnitor X).label_perm
  | _, _, .leftUnitorInv X => .ofPerm (Sym.leftUnitorInv X).perm (Sym.leftUnitorInv X).label_perm
  | _, _, .rightUnitor X => .ofPerm (Sym.rightUnitor X).perm (Sym.rightUnitor X).label_perm
  | _, _, .rightUnitorInv X => .ofPerm (Sym.rightUnitorInv X).perm (Sym.rightUnitorInv X).label_perm
  | _, _, .braid X Y => .ofPerm (Sym.braid X Y).perm (Sym.braid X Y).label_perm
  | _, _, .box b => .ofBox S b
  | _, _, .trace X f => .trace X f.diagram

end DisCoLean.Graphical
