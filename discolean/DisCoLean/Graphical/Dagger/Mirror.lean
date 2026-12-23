import DisCoLean.Graphical.Symmetric.Coherence

/-!
# The mirror image of a diagram

The dagger of a diagram is its mirror image: every wire is read backwards, and every
box `b` becomes `b†`, after P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), Section 7. Diagrams with daggers are therefore diagrams
over twice as many boxes (`Signature.both`).

* `Diagram.mirror`, the mirror image of a diagram, and `Iso.mirror`;
* `Term.dagger`, the dagger of a term with no dagger but on its boxes;
* `Term.dagger_iso`, the diagram of the dagger of a term is the mirror image of its
  diagram;
* `Follows.dagger`, when `f = g` follows from the axioms, so does `f† = g†`. By the
  coherence theorem there is no axiom to check.
-/

namespace DisCoLean.Graphical

open CategoryTheory Wiring

universe u v

/-! ### The trace of the inverse -/

namespace Wiring

  variable {α : Type u} {A B : Type}

  theorem cut_symm (e : A ⊕ Unit ≃ B ⊕ Unit) : cut e.symm = (cut e).symm := by
    refine Equiv.ext fun b => (Equiv.eq_symm_apply _).2 ?_
    rcases cut_cases e.symm b with h | ⟨h, h'⟩
    · exact cut_inl ((Equiv.symm_apply_eq _).1 h).symm
    · exact cut_inr ((Equiv.symm_apply_eq _).1 h').symm ((Equiv.symm_apply_eq _).1 h).symm

  theorem loop_symm (a : α) (e : A ⊕ Unit ≃ B ⊕ Unit) : loop a e.symm = loop a e := by
    rcases h : e (.inr ()) with b | ⟨⟩
    · rcases h' : e.symm (.inr ()) with c | ⟨⟩
      · exact (loop_inl h').trans (loop_inl h).symm
      · exact absurd (h.symm.trans ((Equiv.symm_apply_eq _).1 h').symm) Sum.inl_ne_inr
    · exact (loop_inr ((Equiv.symm_apply_eq _).2 h.symm)).trans (loop_inr h).symm

  theorem trace_symm : ∀ (X : Obj α) {A B : Type} (e : A ⊕ X.Wire ≃ B ⊕ X.Wire),
      trace X e.symm = (trace X e).symm ∧ loops X e.symm = loops X e
    | .of a, _, _, e => ⟨cut_symm e, loop_symm a e⟩
    | .unit, _, _, _ => ⟨rfl, rfl⟩
    | .tensor X Y, _, _, e => by
      have hY := trace_symm Y (split e)
      have hX := trace_symm X (trace Y (split e))
      have h : split e.symm = (split e).symm := rfl
      simp only [trace, loops]
      rw [h, hY.1, hY.2]
      exact ⟨hX.1, congrArg (_ + ·) hX.2⟩

end Wiring

/-! ### Boxes and their daggers -/

/-- The boxes of a signature and their daggers, `.inl b` for `b` and `.inr b` for `b†`. -/
def Signature.both (S : Signature.{u, v}) : Signature.{u, v} where
  Ob := S.Ob
  Box := S.Box ⊕ S.Box
  dom := Sum.elim S.dom S.cod
  cod := Sum.elim S.cod S.dom

variable {S : Signature.{u, v}} {X Y Z X' Y' A B : Obj S.both.Ob}

namespace Diagram

  /-- The outputs of the dagger of a box are the inputs of the box. -/
  def outSwap : ∀ b : S.both.Box, (S.both.cod b.swap).Wire ≃ (S.both.dom b).Wire
    | .inl _ => .refl _
    | .inr _ => .refl _

  /-- The inputs of the dagger of a box are the outputs of the box. -/
  def inSwap : ∀ b : S.both.Box, (S.both.dom b.swap).Wire ≃ (S.both.cod b).Wire
    | .inl _ => .refl _
    | .inr _ => .refl _

  /-- Where the wires of the mirror image start is where those of the diagram end. -/
  def outMirror {N : Type} (b : N → S.both.Box) :
      Y.Wire ⊕ Out S.both (fun n => (b n).swap) ≃ Y.Wire ⊕ In S.both b :=
    .sumCongr (.refl _) (.sigmaCongrRight fun n => outSwap (b n))

  /-- Where the wires of the mirror image end is where those of the diagram start. -/
  def inMirror {N : Type} (b : N → S.both.Box) :
      X.Wire ⊕ In S.both (fun n => (b n).swap) ≃ X.Wire ⊕ Out S.both b :=
    .sumCongr (.refl _) (.sigmaCongrRight fun n => inSwap (b n))

  theorem outMirror_label {N : Type} (b : N → S.both.Box) (p) :
      Sum.elim Y.label (In.label S.both b) (outMirror b p) =
        Sum.elim Y.label (Out.label S.both fun n => (b n).swap) p := by
    rcases p with y | ⟨n, w⟩
    · rfl
    · have : ∀ (b : S.both.Box) (w : (S.both.cod b.swap).Wire),
          (S.both.dom b).label (outSwap b w) = (S.both.cod b.swap).label w := by
        rintro (_ | _) _ <;> rfl
      exact this (b n) w

  theorem inMirror_label {N : Type} (b : N → S.both.Box) (p) :
      Sum.elim X.label (Out.label S.both b) (inMirror b p) =
        Sum.elim X.label (In.label S.both fun n => (b n).swap) p := by
    rcases p with y | ⟨n, w⟩
    · rfl
    · have : ∀ (b : S.both.Box) (w : (S.both.dom b.swap).Wire),
          (S.both.cod b).label (inSwap b w) = (S.both.dom b.swap).label w := by
        rintro (_ | _) _ <;> rfl
      exact this (b n) w

  /-- The mirror image of a diagram: each wire is read backwards, and each box becomes
  its dagger. -/
  def mirror (d : Diagram S.both X Y) : Diagram S.both Y X where
    N := d.N
    finite := d.finite
    box n := (d.box n).swap
    wire := (outMirror d.box).trans (d.wire.symm.trans (inMirror d.box).symm)
    labelled p := by
      refine (inMirror_label d.box _).symm.trans ?_
      refine Eq.trans ?_ (outMirror_label d.box p)
      refine (congrArg _ ((inMirror d.box).apply_symm_apply _)).trans ?_
      exact (d.labelled _).symm.trans (congrArg _ (d.wire.apply_symm_apply _))
    loops := d.loops

  /-- A wire of the mirror image is one of the diagram, read backwards. -/
  theorem mirror_wire (d : Diagram S.both X Y) (p q) :
      d.mirror.wire p = q ↔ d.wire (inMirror d.box q) = outMirror d.box p := by
    refine (Equiv.symm_apply_eq (inMirror d.box)).trans ?_
    exact (Equiv.symm_apply_eq d.wire).trans eq_comm

  theorem outSwap_cast {b b' : S.both.Box} (h : b = b') (h' : b.swap = b'.swap)
      (w : (S.both.cod b.swap).Wire) : outSwap b' (h' ▸ w) = h ▸ outSwap b w := by
    subst h; rfl

  theorem inSwap_cast {b b' : S.both.Box} (h : b = b') (h' : b.swap = b'.swap)
      (w : (S.both.dom b.swap).Wire) : inSwap b' (h' ▸ w) = h ▸ inSwap b w := by
    subst h; rfl

  theorem outMirror_mapOut {N N' : Type} {b : N → S.both.Box} {b' : N' → S.both.Box} (σ : N → N')
      (h : ∀ n, b n = b' (σ n)) (p : Y.Wire ⊕ Out S.both fun n => (b n).swap) :
      outMirror b' (mapOut σ (fun n => congrArg Sum.swap (h n)) p) = mapIn σ h (outMirror b p) := by
    rcases p with y | ⟨n, w⟩
    · rfl
    · exact congrArg (fun w => Sum.inr (Sigma.mk (σ n) w)) (outSwap_cast (h n) _ w)

  theorem inMirror_mapIn {N N' : Type} {b : N → S.both.Box} {b' : N' → S.both.Box} (σ : N → N')
      (h : ∀ n, b n = b' (σ n)) (p : X.Wire ⊕ In S.both fun n => (b n).swap) :
      inMirror b' (mapIn σ (fun n => congrArg Sum.swap (h n)) p) = mapOut σ h (inMirror b p) := by
    rcases p with y | ⟨n, w⟩
    · rfl
    · exact congrArg (fun w => Sum.inr (Sigma.mk (σ n) w)) (inSwap_cast (h n) _ w)

  /-- Isomorphic diagrams have isomorphic mirror images. -/
  theorem Iso.mirror {d e : Diagram S.both X Y} : Iso d e → Iso d.mirror e.mirror := by
    rintro ⟨σ, h, l, w⟩
    refine ⟨σ, fun n => congrArg Sum.swap (h n), l, fun p => (mirror_wire e _ _).2 ?_⟩
    refine (congrArg e.wire (inMirror_mapIn σ h _)).trans ((w _).trans ?_)
    refine Eq.trans (congrArg _ ?_) (outMirror_mapOut σ h p).symm
    exact (mirror_wire d _ _).1 rfl

  /-- The mirror image of a structural diagram is its inverse. -/
  theorem mirror_ofPerm (e : X.Wire ≃ Y.Wire) (h : ∀ p, Y.label (e p) = X.label p)
      (h' : ∀ p, X.label (e.symm p) = Y.label p) :
      Iso (ofPerm (S := S.both) e.symm h') (ofPerm (S := S.both) e h).mirror :=
    iso_of_isEmpty (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty)) rfl
      fun _ _ hx => (mirror_wire _ _ _).2 (congrArg Sum.inl
        ((Equiv.symm_apply_eq e).1 (Sum.inl_injective hx)).symm)

  theorem mirror_comp (f : Diagram S.both X Y) (g : Diagram S.both Y Z) :
      Iso (g.mirror.comp f.mirror) (f.comp g).mirror := by
    have hs : ∀ n, (g.mirror.comp f.mirror).box n = (f.comp g).mirror.box (Equiv.sumComm _ _ n) := by
      rintro (_ | _) <;> rfl
    have h₁ : ∀ q, inMirror (f.comp g).box (mapIn (Equiv.sumComm _ _) hs (last g.mirror f.mirror q)) =
        fromFirst f g (inMirror f.box q) := by rintro (_ | ⟨_, _⟩) <;> rfl
    have h₂ : ∀ q, (f.comp g).wire (inMirror (f.comp g).box
        (mapIn (Equiv.sumComm _ _) hs (next g.mirror f.mirror q))) =
        last f g (g.wire (inMirror g.box q)) := by
      rintro (y | ⟨n, w⟩)
      · refine (congrArg _ (h₁ _)).trans ((comp_fromFirst f g _).trans ?_)
        exact congrArg (next f g) ((mirror_wire f _ _).1 rfl)
      · exact comp_fromSecond f g (inMirror g.box (.inr ⟨n, w⟩))
    refine ⟨Equiv.sumComm _ _, hs, add_comm _ _, fun p => (mirror_wire _ _ _).2 ?_⟩
    rcases p with z | ⟨n | n, w⟩
    · refine (congrArg _ (congrArg _ (congrArg _ (comp_inl _ _ z)))).trans ((h₂ _).trans ?_)
      exact congrArg (last f g) ((mirror_wire g _ _).1 rfl)
    · refine (congrArg _ (congrArg _ (congrArg _ (comp_left _ _ n w)))).trans ((h₂ _).trans ?_)
      exact congrArg (last f g) ((mirror_wire g _ _).1 rfl)
    · refine (congrArg _ (congrArg _ (congrArg _ (comp_right _ _ n w)))).trans ?_
      refine (congrArg _ (h₁ _)).trans ((comp_fromFirst f g _).trans ?_)
      exact congrArg (next f g) ((mirror_wire f _ _).1 rfl)

  theorem mirror_tensor (f : Diagram S.both X Y) (g : Diagram S.both X' Y') :
      Iso (f.mirror.tensor g.mirror) (f.tensor g).mirror := by
    have hs : ∀ n, (f.mirror.tensor g.mirror).box n = (f.tensor g).mirror.box (Equiv.refl _ n) := by
      rintro (_ | _) <;> rfl
    have h₁ : ∀ q, inMirror (f.tensor g).box (mapIn (Equiv.refl _) hs (onLeft f.mirror g.mirror q)) =
        fromLeft f g (inMirror f.box q) := by rintro (_ | ⟨_, _⟩) <;> rfl
    have h₂ : ∀ q, inMirror (f.tensor g).box (mapIn (Equiv.refl _) hs (onRight f.mirror g.mirror q)) =
        fromRight f g (inMirror g.box q) := by rintro (_ | ⟨_, _⟩) <;> rfl
    refine ⟨Equiv.refl _, hs, rfl, fun p => (mirror_wire _ _ _).2 ?_⟩
    rcases p with (y | y) | ⟨n | n, w⟩
    · refine (congrArg _ (congrArg _ (congrArg _ (tensor_inl _ _ y)))).trans ?_
      refine (congrArg _ (h₁ _)).trans ((tensor_fromLeft f g _).trans ?_)
      exact congrArg (onLeft f g) ((mirror_wire f _ _).1 rfl)
    · refine (congrArg _ (congrArg _ (congrArg _ (tensor_inr _ _ y)))).trans ?_
      refine (congrArg _ (h₂ _)).trans ((tensor_fromRight f g _).trans ?_)
      exact congrArg (onRight f g) ((mirror_wire g _ _).1 rfl)
    · refine (congrArg _ (congrArg _ (congrArg _ (tensor_left _ _ n w)))).trans ?_
      refine (congrArg _ (h₁ _)).trans ((tensor_fromLeft f g _).trans ?_)
      exact congrArg (onLeft f g) ((mirror_wire f _ _).1 rfl)
    · refine (congrArg _ (congrArg _ (congrArg _ (tensor_right _ _ n w)))).trans ?_
      refine (congrArg _ (h₂ _)).trans ((tensor_fromRight f g _).trans ?_)
      exact congrArg (onRight f g) ((mirror_wire g _ _).1 rfl)

  theorem mirror_trace (f : Diagram S.both (.tensor A X) (.tensor B X)) :
      Iso (f.mirror.trace X) (f.trace X).mirror := by
    have e : f.mirror.toTrace = conj (outMirror f.box) (inMirror f.box).symm f.toTrace.symm := by
      refine through (u := (right B.Wire X.Wire _).trans (outMirror (Y := .tensor B X) f.box))
        (u' := (Equiv.sumCongr (outMirror f.box) (.refl X.Wire)).trans (right B.Wire X.Wire _))
        (v := (inMirror (X := .tensor A X) f.box).symm.trans (right A.Wire _ X.Wire))
        (v' := (right A.Wire _ X.Wire).trans (Equiv.sumCongr (inMirror f.box).symm (.refl X.Wire)))
        f.wire.symm ?_ ?_
      · rintro ((_ | ⟨_, _⟩) | _) <;> rfl
      · rintro ((_ | _) | ⟨_, _⟩) <;> rfl
    have h := trace_conj X (outMirror f.box) (inMirror f.box).symm f.toTrace.symm
    have h' := trace_symm X f.toTrace
    refine ⟨.refl _, fun _ => rfl, congrArg (f.loops + ·) ?_, fun p => ?_⟩
    · exact (congrArg _ e).trans (h.2.trans h'.2)
    · refine (congrArg _ (mapOut_id rfl _ p)).trans (Eq.trans ?_ (mapIn_id rfl _ _).symm)
      have k := (congrArg (Wiring.trace X) e).trans h.1
      refine (congrArg (inMirror f.box).symm (DFunLike.congr_fun h'.1 (outMirror f.box p))).symm.trans ?_
      exact (DFunLike.congr_fun k p).symm

end Diagram

/-! ### The dagger of a term -/

/-- The dagger of a box, or of the dagger of a box. -/
def Term.boxDagger : ∀ b : S.both.Box, Term S.both (S.both.cod b) (S.both.dom b)
  | .inl b => .box (S := S.both) (.inr b)
  | .inr b => .box (S := S.both) (.inl b)

/-- The dagger of a term, moved down to its boxes. -/
def Term.dagger : {X Y : Obj S.both.Ob} → Term S.both X Y → Term S.both Y X
  | _, _, .id X => .id X
  | _, _, .comp f g => .comp g.dagger f.dagger
  | _, _, .tensor f g => .tensor f.dagger g.dagger
  | _, _, .assoc X Y Z => .assocInv X Y Z
  | _, _, .assocInv X Y Z => .assoc X Y Z
  | _, _, .leftUnitor X => .leftUnitorInv X
  | _, _, .leftUnitorInv X => .leftUnitor X
  | _, _, .rightUnitor X => .rightUnitorInv X
  | _, _, .rightUnitorInv X => .rightUnitor X
  | _, _, .braid X Y => .braid Y X
  | _, _, .box b => .boxDagger b
  | _, _, .trace X f => .trace X f.dagger

theorem Term.dagger_dagger {X Y : Obj S.both.Ob} (f : Term S.both X Y) : f.dagger.dagger = f := by
  induction f with
  | comp f g ihf ihg => exact congrArg₂ Term.comp ihf ihg
  | tensor f g ihf ihg => exact congrArg₂ Term.tensor ihf ihg
  | trace X f ih => exact congrArg (Term.trace X) ih
  | box b => rcases b with _ | _ <;> rfl
  | _ => rfl

/-- **The diagram of the dagger of a term is the mirror image of its diagram.** -/
theorem Term.dagger_iso {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
    f.dagger.diagram.Iso f.diagram.mirror := by
  induction f with
  | comp f g ihf ihg => exact (Diagram.comp_congr ihg ihf).trans (Diagram.mirror_comp _ _)
  | tensor f g ihf ihg => exact (Diagram.tensor_congr ihf ihg).trans (Diagram.mirror_tensor _ _)
  | trace X f ih => exact (Diagram.trace_congr ih).trans (Diagram.mirror_trace _)
  | box b =>
    rcases b with b | b <;>
    · refine ⟨.refl _, fun _ => rfl, rfl, fun p => ?_⟩
      rcases p with _ | ⟨_, _⟩ <;> rfl
  | id X => exact Diagram.mirror_ofPerm (Sym.id X).perm _ _
  | assoc X Y Z => exact Diagram.mirror_ofPerm (Sym.assoc X Y Z).perm _ _
  | assocInv X Y Z => exact Diagram.mirror_ofPerm (Sym.assocInv X Y Z).perm _ _
  | leftUnitor X => exact Diagram.mirror_ofPerm (Sym.leftUnitor X).perm _ _
  | leftUnitorInv X => exact Diagram.mirror_ofPerm (Sym.leftUnitorInv X).perm _ _
  | rightUnitor X => exact Diagram.mirror_ofPerm (Sym.rightUnitor X).perm _ _
  | rightUnitorInv X => exact Diagram.mirror_ofPerm (Sym.rightUnitorInv X).perm _ _
  | braid X Y => exact Diagram.mirror_ofPerm (Sym.braid X Y).perm _ _

/-- When an equation follows from the axioms, so does its dagger. -/
theorem Follows.dagger {f g : Term S.both X Y} (h : Follows f g) : Follows f.dagger g.dagger :=
  (follows_iff_iso _ _).2 (f.dagger_iso.trans (h.iso.mirror.trans g.dagger_iso.symm))

end DisCoLean.Graphical
