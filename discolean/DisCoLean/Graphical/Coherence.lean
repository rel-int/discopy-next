import DisCoLean.Graphical.Completeness

/-!
# Coherence for symmetric traced categories

Theorem 5.22 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347): a well-formed equation in the language of symmetric
traced categories follows from the axioms if and only if it holds, up to isomorphism
of diagrams, in the graphical language.

`Follows.iso` is one direction. For the other, two terms with isomorphic diagrams
have normal forms with isomorphic diagrams, and `around_eq` slides the bijection
between their boxes around the trace.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory Diagram Wiring

universe u v

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-! ### The diagram of a normal form -/

/-- The diagram of a structural term joins its wires along its permutation. -/
theorem Sym.term_iso (f : Sym X Y) : Iso f.term.diagram (ofSym (S := S) f) := by
  induction f with
  | comp f g ihf ihg => exact (comp_congr ihf ihg).trans (ofSym_comp f g)
  | whiskerLeft X f ih =>
    exact (tensor_congr (.refl _) ih).trans ((ofSym_tensor (.id X) f).trans
      (ofSym_congr (Equiv.ext (by rintro (_ | _) <;> rfl))))
  | whiskerRight f Z ih =>
    exact (tensor_congr ih (.refl _)).trans ((ofSym_tensor f (.id Z)).trans
      (ofSym_congr (Equiv.ext (by rintro (_ | _) <;> rfl))))
  | _ => exact .refl _

/-- The diagram of a row of boxes, named by the wires of the row. -/
def Diagram.row (B : Obj S.Box) : Diagram S (B.bind S.dom) (B.bind S.cod) where
  N := B.Wire
  finite := inferInstance
  box := B.label
  wire := (Equiv.sumCongr (B.port S.dom) (B.port S.cod).symm).trans (Equiv.sumComm _ _)
  labelled := by
    rintro (w | ⟨n, w⟩)
    · have h := Obj.label_port S.dom B (B.port S.dom w).1 (B.port S.dom w).2
      exact h.symm.trans (congrArg _ ((B.port S.dom).symm_apply_apply w))
    · exact Obj.label_port S.cod B n w
  loops := 0

theorem boxes_iso (B : Obj S.Box) : Iso (boxes B).diagram (Diagram.row B) := by
  induction B with
  | of b =>
    refine ⟨.refl _, fun _ => rfl, rfl, ?_⟩
    rintro (_ | ⟨_, _⟩) <;> rfl
  | unit =>
    exact iso_of_isEmpty (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty)) rfl
      fun x => x.elim
  | tensor B C ihB ihC =>
    have hs : ∀ n, ((Diagram.row B).tensor (Diagram.row C)).box n =
        (Diagram.row (.tensor B C)).box (Equiv.refl _ n) := by rintro (_ | _) <;> rfl
    refine (tensor_congr ihB ihC).trans ⟨.refl _, hs, add_zero _, ?_⟩
    rintro ((w | w) | ⟨n | n, w⟩)
    · exact (congrArg (mapIn (Equiv.refl _) hs) (tensor_inl (Diagram.row B) (Diagram.row C) w)).symm
    · exact (congrArg (mapIn (Equiv.refl _) hs) (tensor_inr (Diagram.row B) (Diagram.row C) w)).symm
    · exact (congrArg (mapIn (Equiv.refl _) hs) (tensor_left (Diagram.row B) (Diagram.row C) n w)).symm
    · exact (congrArg (mapIn (Equiv.refl _) hs) (tensor_right (Diagram.row B) (Diagram.row C) n w)).symm

/-- The term that `around` names. -/
def aroundTerm (B : Obj S.Box) (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) :
    Term S X Y := .trace (B.bind S.dom) (.comp (.tensor (.id X) (boxes B)) f.term)

theorem of_aroundTerm (B : Obj S.Box)
    (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) :
    Free.of (aroundTerm B f) = around B f :=
  congrArg (fun g => Traced.trace (A := Free.ob X) (B := Free.ob Y) (Free.ob (B.bind S.dom))
    (Free.ob X ◁ row B ≫ g)) (Free.of_term f)

/-- The diagram of `around`: the boxes of the row, wired by the structural term. -/
def Diagram.around (B : Obj S.Box)
    (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) (l : Multiset S.Ob) :
    Diagram S X Y where
  N := B.Wire
  finite := inferInstance
  box := B.label
  wire := (Equiv.sumCongr (.refl _) (B.port S.cod).symm).trans
    (Equiv.trans f.perm (Equiv.sumCongr (.refl _) (B.port S.dom)))
  labelled := by
    refine Labelled.trans (m := Sum.elim X.label (B.bind S.cod).label) ?_
      (Labelled.trans (m := Sum.elim Y.label (B.bind S.dom).label) f.label_perm ?_)
    · rintro (_ | ⟨n, w⟩)
      · rfl
      · exact Obj.label_port S.cod B n w
    · rintro (_ | w)
      · rfl
      · have h := Obj.label_port S.dom B (B.port S.dom w).1 (B.port S.dom w).2
        exact h.symm.trans (congrArg _ ((B.port S.dom).symm_apply_apply w))
  loops := l

theorem aroundTerm_iso (B : Obj S.Box)
    (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) :
    Iso (aroundTerm B f).diagram (Diagram.around B f 0) := by
  refine (trace_congr (comp_congr (tensor_congr (.refl _) (boxes_iso B)) f.term_iso)).trans ?_
  let I : Diagram S X X := ofSym (.id X)
  let T := I.tensor (Diagram.row B)
  let F : Diagram S _ _ := ofSym f
  let K := T.comp F
  let R := right Y.Wire (In S K.box) (B.bind S.dom).Wire
  let g : Y.Wire ⊕ (B.bind S.dom).Wire → Y.Wire ⊕ In S K.box
    | .inl y => .inl y
    | .inr w => .inr ⟨.inl (.inr (B.port S.dom w).1), (B.port S.dom w).2⟩
  have hK : ∀ w, K.toTrace (.inr w) = .inl (g (.inr w)) := fun w =>
    congrArg R ((comp_inl T F (Sum.inr w)).trans
      (congrArg (next T F) (tensor_inr I (Diagram.row B) w)))
  have H := trace_direct (B.bind S.dom) K.toTrace fun w => ⟨_, hK w⟩
  have H' : ∀ s q, K.toTrace (.inl s) = R (.inl q) → (K.trace (B.bind S.dom)).wire s = g q := by
    rintro s (y | w) h
    · exact H.2 _ _ (.inl h)
    · exact H.2 _ _ (.inr ⟨w, h, hK w⟩)
  let σ : (Empty ⊕ B.Wire) ⊕ Empty ≃ B.Wire := (Equiv.sumEmpty _ _).trans (Equiv.emptySum _ _)
  have hs : ∀ n, (K.trace (B.bind S.dom)).box n = (Diagram.around B f 0).box (σ n) := by
    rintro ((e | _) | e) <;> first | rfl | exact Empty.elim e
  have m : ∀ q, Sum.map id (B.port S.dom) q = mapIn σ hs (g q) := by rintro (_ | _) <;> rfl
  refine ⟨σ, hs, ?_, ?_⟩
  · change ((0 + 0) + 0) + Wiring.loops (B.bind S.dom) K.toTrace = 0
    rw [H.1]; rfl
  · rintro (x | ⟨(e | n) | e, w⟩)
    · exact (m (f.perm (.inl x))).trans (congrArg _ (H' (.inl x) (f.perm (.inl x))
        (congrArg R ((comp_inl T F (Sum.inl x)).trans
          (congrArg (next T F) (tensor_inl I (Diagram.row B) x))))).symm)
    · exact Empty.elim e
    · refine (m (f.perm (.inr ((B.port S.cod).symm ⟨n, w⟩)))).trans
        (congrArg _ (H' (.inr ⟨.inl (.inr n), w⟩) (f.perm (.inr ((B.port S.cod).symm ⟨n, w⟩)))
          (congrArg R ((comp_left T F (.inr n) w).trans
            (congrArg (next T F) (tensor_right I (Diagram.row B) n w))))).symm)
    · exact Empty.elim e

/-- The term of a closed loop. -/
def loopTerm (a : S.Ob) : Term S .unit .unit := .trace (.of a) (.id (.tensor .unit (.of a)))

/-- A closed loop beside a term. -/
def besideTerm (a : S.Ob) (t : Term S X Y) : Term S X Y :=
  .comp (.leftUnitorInv X) (.comp (.tensor (loopTerm a) t) (.leftUnitor Y))

/-- A diagram with more closed loops. -/
def Diagram.withLoops (d : Diagram S X Y) (l : Multiset S.Ob) : Diagram S X Y :=
  { d with loops := l + d.loops }

theorem withLoops_congr {d e : Diagram S X Y} (h : Iso d e) (l : Multiset S.Ob) :
    Iso (d.withLoops l) (e.withLoops l) := by
  obtain ⟨σ, h, hl, hw⟩ := h
  exact ⟨σ, h, congrArg (l + ·) hl, hw⟩

theorem besideTerm_iso (a : S.Ob) (t : Term S X Y) :
    Iso (besideTerm a t).diagram (t.diagram.withLoops {a}) := by
  let d := t.diagram
  let E := (loopTerm a : Term S .unit .unit).diagram
  let T := E.tensor d
  let J : Diagram S _ _ := ofSym (.leftUnitorInv X)
  let K : Diagram S _ _ := ofSym (.leftUnitor Y)
  let σ : Empty ⊕ ((Empty ⊕ d.N) ⊕ Empty) ≃ d.N :=
    (Equiv.emptySum _ _).trans ((Equiv.sumEmpty _ _).trans (Equiv.emptySum _ _))
  have hs : ∀ n, (J.comp (T.comp K)).box n = (d.withLoops {a}).box (σ n) := by
    rintro (e | ((e | _) | e)) <;> first | rfl | exact Empty.elim e
  have k : ∀ q, q = mapIn σ hs (last J (T.comp K) (next T K (onRight E d q))) := by
    rintro (_ | ⟨_, _⟩) <;> rfl
  have hE : Wiring.loops (.of a) (toTrace (S := S) (ofSym (.id (.tensor .unit (.of a))))) = {a} :=
    loop_inr rfl
  refine ⟨σ, hs, ?_, ?_⟩
  · change 0 + (((0 + Wiring.loops (.of a) (toTrace (S := S)
      (ofSym (.id (.tensor .unit (.of a)))))) + d.loops) + 0) = {a} + d.loops
    rw [hE]; simp
  · rintro (x | ⟨e | ((e | n) | e), w⟩)
    · exact (k _).trans (congrArg _ ((comp_sym_inl (.leftUnitorInv X) (T.comp K) x).trans
        (congrArg _ ((comp_inl T K (Sum.inr x)).trans
          (congrArg _ (tensor_inr E d x))))).symm)
    · exact Empty.elim e
    · exact Empty.elim e
    · exact (k _).trans (congrArg _ ((comp_right J (T.comp K) (.inl (.inr n)) w).trans
        (congrArg _ ((comp_left T K (.inr n) w).trans
          (congrArg _ (tensor_right E d n w))))).symm)
    · exact Empty.elim e

/-- The term of a normal form. -/
def normalTerm (B : Obj S.Box) (l : List S.Ob)
    (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) : Term S X Y :=
  l.foldr besideTerm (aroundTerm B f)

theorem of_normalTerm (B : Obj S.Box) (l : List S.Ob)
    (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) :
    Free.of (normalTerm B l f) = loopsBeside l (around B f) := by
  induction l with
  | nil => exact of_aroundTerm B f
  | cons a l ih => exact congrArg (Traced.act (Traced.loop (Free.ob (.of a)))) ih

theorem normalTerm_iso (B : Obj S.Box) (l : List S.Ob)
    (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) :
    Iso (normalTerm B l f).diagram (Diagram.around B f l) := by
  induction l with
  | nil => exact aroundTerm_iso B f
  | cons a l ih => exact (besideTerm_iso a _).trans (withLoops_congr ih {a})

/-! ### Isomorphic normal forms are equal -/

theorem sym_inv {A B : Obj S.Ob} (g : Sym A B) :
    Free.sym g ≫ Free.sym g.inv = 𝟙 (Free.ob A) ∧ Free.sym g.inv ≫ Free.sym g = 𝟙 (Free.ob B) :=
  ⟨Free.sym_eq (.comp g g.inv) (.id A) (by
      change g.perm.trans g.inv.perm = _; rw [Sym.perm_inv]; exact Equiv.self_trans_symm _),
    Free.sym_eq (.comp g.inv g) (.id B) (by
      change g.inv.perm.trans g.perm = _; rw [Sym.perm_inv]; exact Equiv.symm_trans_self _)⟩

/-- Reordering the boxes slides around the trace. -/
theorem around_eq {B C : Obj S.Box}
    {f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))}
    {f' : Sym (.tensor X (C.bind S.cod)) (.tensor Y (C.bind S.dom))} {l m : Multiset S.Ob}
    (h : Iso (Diagram.around B f l) (Diagram.around C f' m)) : around B f = around C f' := by
  obtain ⟨σ, h, -, hw⟩ := h
  obtain ⟨g, rfl⟩ := Sym.exists_perm σ fun n => (h n).symm
  have hcod : ∀ r : X.Wire ⊕ Out S B.label, Sum.map id (C.port S.cod).symm (mapOut g.perm h r) =
      Sum.map id (g.bind S.cod).perm (Sum.map id (B.port S.cod).symm r) := by
    rintro (_ | ⟨n, w⟩)
    · rfl
    · exact congrArg Sum.inr (Sym.perm_bind S.cod g n (h n) w).symm
  have hdom : ∀ r : Y.Wire ⊕ In S B.label, Sum.map id (C.port S.dom).symm (mapIn g.perm h r) =
      Sum.map id (g.bind S.dom).perm (Sum.map id (B.port S.dom).symm r) := by
    rintro (_ | ⟨n, w⟩)
    · rfl
    · exact congrArg Sum.inr (Sym.perm_bind S.dom g n (h n) w).symm
  have back : ∀ {A : Obj S.Ob} (k : S.Box → Obj S.Ob) (D : Obj S.Box) (q : A.Wire ⊕ (D.bind k).Wire),
      Sum.map id (D.port k).symm (Sum.map id (D.port k) q) = q := by
    rintro A k D (_ | w)
    · rfl
    · exact congrArg Sum.inr ((D.port k).symm_apply_apply w)
  have hp : (Sym.comp f (.whiskerLeft Y (g.bind S.dom))).perm =
      (Sym.comp (.whiskerLeft X (g.bind S.cod)) f').perm := by
    refine Equiv.ext fun p => ?_
    let p' : X.Wire ⊕ Out S B.label := Sum.map id (B.port S.cod) p
    have hp' : Sum.map id (B.port S.cod).symm p' = p := back S.cod B p
    have h1 : Sum.map id (g.bind S.dom).perm (f.perm p) = Sum.map id (C.port S.dom).symm
        (mapIn g.perm h ((Diagram.around B f l).wire p')) :=
      (congrArg _ ((congrArg f.perm hp'.symm).trans (back S.dom B _).symm)).trans (hdom _).symm
    have h2 : Sum.map id (C.port S.dom).symm ((Diagram.around C f' m).wire (mapOut g.perm h p')) =
        f'.perm (Sum.map id (g.bind S.cod).perm p) :=
      (back S.dom C _).trans (congrArg f'.perm ((hcod p').trans (congrArg _ hp')))
    exact h1.trans ((congrArg _ (hw p').symm).trans h2)
  have he : Free.sym f ≫ Free.ob Y ◁ Free.sym (g.bind S.dom) =
      Free.ob X ◁ Free.sym (g.bind S.cod) ≫ Free.sym f' := Free.sym_eq _ _ hp
  have hi := sym_inv (g.bind S.dom)
  have hs := Traced.slide (A := Free.ob X) (B := Free.ob Y)
    (Free.ob X ◁ row B ≫ Free.sym f ≫ Free.ob Y ◁ Free.sym (g.bind S.dom))
    (Free.sym (g.bind S.dom).inv)
  have e1 : (Free.ob X ◁ row B ≫ Free.sym f ≫ Free.ob Y ◁ Free.sym (g.bind S.dom)) ≫
      Free.ob Y ◁ Free.sym (g.bind S.dom).inv = Free.ob X ◁ row B ≫ Free.sym f := by
    refine (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (Free.sym f ≫ ·) ((whiskerLeft_comp _ _ _).symm.trans
      ((congrArg _ hi.1).trans (whiskerLeft_id _ _)))).trans (Category.comp_id _)
  have e2 : Free.ob X ◁ Free.sym (g.bind S.dom).inv ≫
      Free.ob X ◁ row B ≫ Free.sym f ≫ Free.ob Y ◁ Free.sym (g.bind S.dom) =
      Free.ob X ◁ row C ≫ Free.sym f' := by
    rw [he]
    have : Free.sym (g.bind S.dom).inv ≫ row B ≫ Free.sym (g.bind S.cod) = row C := by
      rw [row_natural, ← Category.assoc, hi.2, Category.id_comp]
    rw [← this]
    simp only [whiskerLeft_comp, Category.assoc]
  exact (congrArg _ e1).symm.trans (hs.symm.trans (congrArg _ e2))

/-- **Coherence for symmetric traced categories** (Theorem 5.22). An equation follows
from the axioms if and only if the two diagrams are isomorphic. -/
theorem follows_iff_iso (f g : Term S X Y) : Follows f g ↔ Iso f.diagram g.diagram := by
  refine ⟨Follows.iso, fun h => ?_⟩
  obtain ⟨B, l, p, hf⟩ := exists_normal f
  obtain ⟨C, m, q, hg⟩ := exists_normal g
  have ef : Follows f (normalTerm B l p) := Free.of_eq.1 (hf.trans (of_normalTerm B l p).symm)
  have eg : Follows g (normalTerm C m q) := Free.of_eq.1 (hg.trans (of_normalTerm C m q).symm)
  have k : Iso (Diagram.around B p l) (Diagram.around C q m) :=
    (normalTerm_iso B l p).symm.trans (ef.iso.symm.trans (h.trans (eg.iso.trans
      (normalTerm_iso C m q))))
  have hl : l.Perm m := by
    obtain ⟨_, _, hl, _⟩ := k
    exact Multiset.coe_eq_coe.1 hl
  refine Free.of_eq.1 (hf.trans (Eq.trans ?_ hg.symm))
  rw [around_eq k]
  exact loopsBeside_perm hl _

/-- Two terms with isomorphic diagrams are equal in every symmetric traced category. -/
theorem eval_eq_of_iso {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [Traced D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F) {f g : Term S X Y}
    (h : Iso f.diagram g.diagram) : f.eval F G = g.eval F G :=
  ((follows_iff_iso f g).2 h).eval F G

/-! ### Every diagram is that of a term -/

/-- An object term with given variables. -/
theorem Obj.exists_label {β : Type v} : ∀ (n : ℕ) (b : Fin n → β),
    ∃ (B : Obj β) (e : B.Wire ≃ Fin n), ∀ w, B.label w = b (e w)
  | 0, _ => ⟨.unit, (Equiv.equivOfIsEmpty Empty (Fin 0)), fun w => w.elim⟩
  | n + 1, b => by
    obtain ⟨B, e, h⟩ := exists_label n (b ∘ Fin.succ)
    refine ⟨.tensor (.of (b 0)) B, ⟨Sum.elim (fun _ => 0) (fun w => (e w).succ),
      Fin.cases (.inl ()) (fun i => .inr (e.symm i)), ?_, ?_⟩, ?_⟩
    · rintro (_ | w)
      · rfl
      · exact congrArg Sum.inr (e.symm_apply_apply w)
    · intro i
      refine Fin.cases rfl (fun i => ?_) i
      exact congrArg Fin.succ (e.apply_symm_apply i)
    · rintro (_ | w)
      · rfl
      · exact h w

/-- **Every diagram is that of a term**, up to isomorphism. -/
theorem exists_term (d : Diagram S X Y) : ∃ t : Term S X Y, Iso t.diagram d := by
  have := d.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin d.N
  obtain ⟨B, e', he⟩ := Obj.exists_label n (d.box ∘ e.symm)
  let σ : B.Wire ≃ d.N := e'.trans e.symm
  have h : ∀ n, B.label n = d.box (σ n) := he
  have k : ∀ n, d.box n = B.label (σ.symm n) := fun n => by rw [h, σ.apply_symm_apply]
  let p : (Obj.tensor X (B.bind S.cod)).Wire ≃ (Obj.tensor Y (B.bind S.dom)).Wire :=
    (Equiv.sumCongr (.refl _) (B.port S.cod)).trans <|
      (Equiv.mk (mapOut σ h) (mapOut σ.symm k)
        (fun q => (mapOut_mapOut σ h σ.symm k q).trans (mapOut_id (funext σ.symm_apply_apply) _ q))
        (fun q => (mapOut_mapOut σ.symm k σ h q).trans
          (mapOut_id (funext σ.apply_symm_apply) _ q))).trans <|
      d.wire.trans <|
      (Equiv.mk (mapIn σ.symm k) (mapIn σ h)
        (fun q => (mapIn_mapIn σ.symm k σ h q).trans (mapIn_id (funext σ.apply_symm_apply) _ q))
        (fun q => (mapIn_mapIn σ h σ.symm k q).trans
          (mapIn_id (funext σ.symm_apply_apply) _ q))).trans
      (Equiv.sumCongr (.refl _) (B.port S.dom).symm)
  have hp : ∀ w, (Obj.tensor Y (B.bind S.dom)).label (p w) =
      (Obj.tensor X (B.bind S.cod)).label w := by
    have cast_cod : ∀ {a b : S.Box} (h : a = b) (w : (S.cod a).Wire),
        (S.cod b).label (h ▸ w) = (S.cod a).label w := by rintro _ _ rfl _; rfl
    have cast_dom : ∀ {a b : S.Box} (h : a = b) (w : (S.dom a).Wire),
        (S.dom b).label (h ▸ w) = (S.dom a).label w := by rintro _ _ rfl _; rfl
    have h1 : ∀ q : Y.Wire ⊕ In S d.box, (Obj.tensor Y (B.bind S.dom)).label
        (Sum.map id (B.port S.dom).symm (mapIn σ.symm k q)) =
        Sum.elim Y.label (In.label S d.box) q := by
      rintro (_ | ⟨n, w⟩)
      · rfl
      · exact (Obj.label_port S.dom B _ _).trans (cast_dom (k n) w)
    have h2 : ∀ q : X.Wire ⊕ Out S B.label, Sum.elim X.label (Out.label S d.box) (mapOut σ h q) =
        Sum.elim X.label (Out.label S B.label) q := by
      rintro (_ | ⟨n, w⟩)
      · rfl
      · exact cast_cod (h n) w
    intro w
    refine (h1 _).trans ((d.labelled _).trans ((h2 (Sum.map id (B.port S.cod) w)).trans ?_))
    rcases w with x | w
    · rfl
    · exact (Obj.label_port S.cod B (B.port S.cod w).1 (B.port S.cod w).2).symm.trans
        (congrArg _ ((B.port S.cod).symm_apply_apply w))
  obtain ⟨f, hf⟩ := Sym.exists_perm p hp
  refine ⟨normalTerm B d.loops.toList f, (normalTerm_iso B _ f).trans
    ⟨σ, h, d.loops.coe_toList, fun q => ?_⟩⟩
  have h1 : (Diagram.around B f d.loops.toList).wire q = Sum.map id (B.port S.dom)
      (Sum.map id (B.port S.dom).symm (mapIn σ.symm k (d.wire (mapOut σ h
        (Sum.map id (B.port S.cod) (Sum.map id (B.port S.cod).symm q)))))) :=
    congrArg (Sum.map id (B.port S.dom)) (Equiv.congr_fun hf (Sum.map id (B.port S.cod).symm q))
  have b1 : ∀ r : Y.Wire ⊕ In S B.label,
      Sum.map id (B.port S.dom) (Sum.map id (B.port S.dom).symm r) = r := by
    rintro (_ | r)
    · rfl
    · exact congrArg Sum.inr ((B.port S.dom).apply_symm_apply r)
  have b2 : ∀ r : X.Wire ⊕ Out S B.label,
      Sum.map id (B.port S.cod) (Sum.map id (B.port S.cod).symm r) = r := by
    rintro (_ | r)
    · rfl
    · exact congrArg Sum.inr ((B.port S.cod).apply_symm_apply r)
  have h2 : (Diagram.around B f d.loops.toList).wire q = mapIn σ.symm k (d.wire (mapOut σ h q)) :=
    h1.trans ((b1 _).trans (congrArg (fun r => mapIn σ.symm k (d.wire (mapOut σ h r))) (b2 q)))
  exact ((congrArg (mapIn σ h) h2).trans ((mapIn_mapIn σ.symm k σ h _).trans
    (mapIn_id (funext σ.apply_symm_apply) _ _))).symm

end DisCoLean.Graphical
