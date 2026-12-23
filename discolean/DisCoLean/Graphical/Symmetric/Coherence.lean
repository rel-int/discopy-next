import DisCoLean.Graphical.Symmetric.Order

/-!
# Coherence for symmetric monoidal categories

Theorem 3.12 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347), due to A. Joyal and R. Street, *The geometry of tensor
calculus I* (1991), Theorem 2.3: an equation between terms of symmetric monoidal
categories follows from the axioms if and only if the diagrams of its two sides are
isomorphic.

A term runs the boxes of its diagram in the order in which it is written
(`run_term`). An isomorphism of diagrams turns the run of one term into a run of the
boxes of the other in another order, and the order does not matter (`Run.unique`).
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v u' v'

variable {S : Signature.{u, v}} {X Y Z X' Y' : Obj S.Ob} {E : Type}

namespace Diagram

  open _root_.DisCoLean.Graphical.Symmetric

  /-- A box of a diagram, given a name for where each wire starts. -/
  def event (d : Diagram S X Y) (θ : X.Wire ⊕ Out S d.box → E) (n : d.N) : Event S E where
    box := d.box n
    src w := θ (d.wire.symm (.inr ⟨n, w⟩))
    out w := θ (.inr ⟨n, w⟩)

  /-- The names of the wires at the outputs of a diagram. -/
  def ends (d : Diagram S X Y) (θ : X.Wire ⊕ Out S d.box → E) (y : Y.Wire) : E :=
    θ (d.wire.symm (.inl y))

  section Comp

    variable (f : Diagram S X Y) (g : Diagram S Y Z)

    /-- Where a wire of the first diagram starts in the composite. -/
    def fromFirst : X.Wire ⊕ Out S f.box → X.Wire ⊕ Out S (f.comp g).box
      | .inl x => .inl x
      | .inr ⟨n, w⟩ => .inr ⟨.inl n, w⟩

    /-- Where a wire of the second diagram starts in the composite. -/
    def fromSecond : Y.Wire ⊕ Out S g.box → X.Wire ⊕ Out S (f.comp g).box
      | .inl y => fromFirst f g (f.wire.symm (.inl y))
      | .inr ⟨n, w⟩ => .inr ⟨.inr n, w⟩

    theorem comp_fromFirst (p) : (f.comp g).wire (fromFirst f g p) = next f g (f.wire p) := by
      rcases p with x | ⟨n, w⟩
      · exact comp_inl f g x
      · exact comp_left f g n w

    theorem comp_fromSecond (p) : (f.comp g).wire (fromSecond f g p) = last f g (g.wire p) := by
      rcases p with y | ⟨n, w⟩
      · exact (comp_fromFirst f g _).trans (congrArg (next f g) (f.wire.apply_symm_apply _))
      · exact comp_right f g n w

    theorem comp_symm_left (n : f.N) (w : (S.dom (f.box n)).Wire) :
        (f.comp g).wire.symm (.inr ⟨.inl n, w⟩) = fromFirst f g (f.wire.symm (.inr ⟨n, w⟩)) :=
      (Equiv.symm_apply_eq _).2 ((comp_fromFirst f g _).trans
        (congrArg (next f g) (f.wire.apply_symm_apply (.inr ⟨n, w⟩)))).symm

    theorem comp_symm_right (n : g.N) (w : (S.dom (g.box n)).Wire) :
        (f.comp g).wire.symm (.inr ⟨.inr n, w⟩) = fromSecond f g (g.wire.symm (.inr ⟨n, w⟩)) :=
      (Equiv.symm_apply_eq _).2 ((comp_fromSecond f g _).trans
        (congrArg (last f g) (g.wire.apply_symm_apply (.inr ⟨n, w⟩)))).symm

    theorem comp_symm_inl (z : Z.Wire) :
        (f.comp g).wire.symm (.inl z) = fromSecond f g (g.wire.symm (.inl z)) :=
      (Equiv.symm_apply_eq _).2 ((comp_fromSecond f g _).trans
        (congrArg (last f g) (g.wire.apply_symm_apply (.inl z)))).symm

  end Comp

  section Tensor

    variable (f : Diagram S X Y) (g : Diagram S X' Y')

    /-- Where a wire of the first diagram starts in the tensor. -/
    def fromLeft : X.Wire ⊕ Out S f.box → (Obj.tensor X X').Wire ⊕ Out S (f.tensor g).box
      | .inl x => .inl (.inl x)
      | .inr ⟨n, w⟩ => .inr ⟨.inl n, w⟩

    /-- Where a wire of the second diagram starts in the tensor. -/
    def fromRight : X'.Wire ⊕ Out S g.box → (Obj.tensor X X').Wire ⊕ Out S (f.tensor g).box
      | .inl x => .inl (.inr x)
      | .inr ⟨n, w⟩ => .inr ⟨.inr n, w⟩

    theorem tensor_fromLeft (p) : (f.tensor g).wire (fromLeft f g p) = onLeft f g (f.wire p) := by
      rcases p with x | ⟨n, w⟩
      · exact tensor_inl f g x
      · exact tensor_left f g n w

    theorem tensor_fromRight (p) : (f.tensor g).wire (fromRight f g p) = onRight f g (g.wire p) := by
      rcases p with x | ⟨n, w⟩
      · exact tensor_inr f g x
      · exact tensor_right f g n w

    theorem tensor_symm_left (q) :
        (f.tensor g).wire.symm (onLeft f g q) = fromLeft f g (f.wire.symm q) :=
      (Equiv.symm_apply_eq _).2 ((tensor_fromLeft f g _).trans
        (congrArg (onLeft f g) (f.wire.apply_symm_apply _))).symm

    theorem tensor_symm_right (q) :
        (f.tensor g).wire.symm (onRight f g q) = fromRight f g (g.wire.symm q) :=
      (Equiv.symm_apply_eq _).2 ((tensor_fromRight f g _).trans
        (congrArg (onRight f g) (g.wire.apply_symm_apply _))).symm

  end Tensor

end Diagram

theorem Term.boxes_nodup {X Y : Obj S.Ob} (t : Term S X Y) : t.boxes.Nodup := by
  have key : ∀ {N N' : Type} {a : List N} {b : List N'}, a.Nodup → b.Nodup →
      (a.map Sum.inl ++ b.map Sum.inr : List (N ⊕ N')).Nodup := by
    intro N N' a b ha hb
    refine List.nodup_append.2 ⟨ha.map Sum.inl_injective, hb.map Sum.inr_injective, ?_⟩
    rintro _ h _ h' rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, _, e⟩ := List.mem_map.1 h'
    exact Sum.inr_ne_inl e
  induction t with
  | comp f g ihf ihg | tensor f g ihf ihg => exact key ihf ihg
  | box b => exact List.nodup_singleton _
  | trace X f ih => exact ih
  | _ => exact List.nodup_nil

namespace Symmetric

  section Run

    variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
      (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

    /-- The boxes of a term in the order in which it is written, given a name for where
    each wire starts. -/
    def Term.events (f : Term S X Y) (θ : X.Wire ⊕ Out S f.diagram.box → E) : List (Event S E) :=
      f.traced.boxes.map (f.diagram.event θ)

    theorem run_sym (s : Sym X Y) {N : Type} {b : N → S.Box} (θ : X.Wire ⊕ Out S b → E) :
        Run F G X (fun x => θ (.inl x)) [] Y (fun y => θ (.inl (s.perm.symm y))) (s.eval F) :=
      .nil s fun w => congrArg (fun w => θ (.inl w)) (s.perm.symm_apply_apply w)

    /-- **A term runs the boxes of its diagram in the order in which it is written.** -/
    theorem run_term {X Y : Obj S.Ob} (f : Term S X Y) (θ : X.Wire ⊕ Out S f.diagram.box → E) :
        Run F G X (fun x => θ (.inl x)) (f.events θ) Y (f.diagram.ends θ) (f.eval F G) := by
      induction f with
      | id X => exact run_sym F G (.id X) θ
      | assoc X Y Z => exact run_sym F G (.assoc X Y Z) θ
      | assocInv X Y Z => exact run_sym F G (.assocInv X Y Z) θ
      | leftUnitor X => exact run_sym F G (.leftUnitor X) θ
      | leftUnitorInv X => exact run_sym F G (.leftUnitorInv X) θ
      | rightUnitor X => exact run_sym F G (.rightUnitor X) θ
      | rightUnitorInv X => exact run_sym F G (.rightUnitorInv X) θ
      | braid X Y => exact run_sym F G (.braid X Y) θ
      | box b =>
        refine (Run.cons ((Diagram.ofBox S b).event θ ()) (R := .unit) (fun w => w.elim)
          (.rightUnitorInv (S.dom b)) (fun _ => rfl) (.nil (.rightUnitor (S.cod b)) ?_)).cast ?_
        · rintro (w | w)
          · rfl
          · exact w.elim
        · change (ρ_ _).inv ≫ G b ▷ 𝟙_ D ≫ (ρ_ _).hom = G b
          rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
      | comp f g ihf ihg =>
        have hf := ihf (θ ∘ Diagram.fromFirst f.diagram g.diagram)
        have hg := ihg (θ ∘ Diagram.fromSecond f.diagram g.diagram)
        have e : (Term.comp f g).events θ = f.events (θ ∘ Diagram.fromFirst f.diagram g.diagram) ++
            g.events (θ ∘ Diagram.fromSecond f.diagram g.diagram) := by
          refine List.map_append.trans (congrArg₂ (· ++ ·) ?_ ?_)
          · refine List.map_map.trans (List.map_congr_left fun n _ => ?_)
            exact congrArg (fun s => Event.mk (f.diagram.box n) s _)
              (funext fun w => congrArg θ (Diagram.comp_symm_left f.diagram g.diagram n w))
          · refine List.map_map.trans (List.map_congr_left fun n _ => ?_)
            exact congrArg (fun s => Event.mk (g.diagram.box n) s _)
              (funext fun w => congrArg θ (Diagram.comp_symm_right f.diagram g.diagram n w))
        have e' : (Term.comp f g).diagram.ends θ =
            g.diagram.ends (θ ∘ Diagram.fromSecond f.diagram g.diagram) :=
          funext fun z => congrArg θ (Diagram.comp_symm_inl f.diagram g.diagram z)
        rw [e, e']
        exact hf.append hg
      | @tensor X Y X' Y' f g ihf ihg =>
        have hf := (ihf (θ ∘ Diagram.fromLeft f.diagram g.diagram)).whiskerRight
          (C := X') fun x => θ (.inl (.inr x))
        have hg := (ihg (θ ∘ Diagram.fromRight f.diagram g.diagram)).whiskerLeft
          (C := Y) (f.diagram.ends (θ ∘ Diagram.fromLeft f.diagram g.diagram))
        have e : (Term.tensor f g).events θ = f.events (θ ∘ Diagram.fromLeft f.diagram g.diagram) ++
            g.events (θ ∘ Diagram.fromRight f.diagram g.diagram) := by
          refine List.map_append.trans (congrArg₂ (· ++ ·) ?_ ?_)
          · refine List.map_map.trans (List.map_congr_left fun n _ => ?_)
            exact congrArg (fun s => Event.mk (f.diagram.box n) s _) (funext fun w =>
              congrArg θ (Diagram.tensor_symm_left f.diagram g.diagram (.inr ⟨n, w⟩)))
          · refine List.map_map.trans (List.map_congr_left fun n _ => ?_)
            exact congrArg (fun s => Event.mk (g.diagram.box n) s _) (funext fun w =>
              congrArg θ (Diagram.tensor_symm_right f.diagram g.diagram (.inr ⟨n, w⟩)))
        have e₀ : (fun x => θ (.inl x)) = Sum.elim (fun x => θ (.inl (.inl x)))
            (fun x => θ (.inl (.inr x))) := by funext x; rcases x with _ | _ <;> rfl
        have e₁ : (Term.tensor f g).diagram.ends θ =
            Sum.elim (f.diagram.ends (θ ∘ Diagram.fromLeft f.diagram g.diagram))
              (g.diagram.ends (θ ∘ Diagram.fromRight f.diagram g.diagram)) := by
          funext y
          rcases y with y | y
          · exact congrArg θ (Diagram.tensor_symm_left f.diagram g.diagram (.inl y))
          · exact congrArg θ (Diagram.tensor_symm_right f.diagram g.diagram (.inl y))
        rw [e, e₁]
        refine Eq.subst (motive := fun ν => Run F G (.tensor X X') ν _ (.tensor Y Y') _ _) e₀.symm
          ((hf.append hg).cast ?_)
        exact (tensorHom_def _ _).symm

    /-- The names of where the wires of a diagram start are those of its wires. -/
    theorem good_events (f : Term S X Y) : Good (fun x => (.inl x : X.Wire ⊕ Out S f.diagram.box))
        (f.events id) := by
      refine ⟨Sum.inl_injective, fun e he => ?_, ?_⟩
      · obtain ⟨n, _, rfl⟩ := List.mem_map.1 he
        refine ⟨fun a b h => ?_, fun a b h => ?_, fun _ _ h => Sum.inl_ne_inr h⟩
        · exact eq_of_heq (Sigma.mk.inj (Sum.inr_injective (f.diagram.wire.symm.injective h))).2
        · exact eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2
      · refine List.pairwise_map.2 (f.traced.boxes_nodup.imp fun {n n'} hn => ⟨fun _ _ h => ?_,
          fun _ _ h => ?_⟩)
        · exact hn (Sigma.mk.inj (Sum.inr_injective h)).1
        · exact hn (Sigma.mk.inj (Sum.inr_injective (f.diagram.wire.symm.injective h))).1

    /-- **Two terms with isomorphic diagrams are equal in every symmetric monoidal category.** -/
    theorem eval_eq_of_iso {f g : Term S X Y} (h : f.diagram.Iso g.diagram) :
        f.eval F G = g.eval F G := by
      obtain ⟨σ, h, _, hw⟩ := h
      have hs : ∀ q, Diagram.mapOut σ h (f.diagram.wire.symm q) =
          g.diagram.wire.symm (Diagram.mapIn σ h q) := fun q =>
        (Equiv.eq_symm_apply _).2 ((hw _).trans
          (congrArg (Diagram.mapIn σ h) (f.diagram.wire.apply_symm_apply q)))
      have ev : ∀ {b b' : S.Box} (h : b = b') {s : (S.dom b).Wire → X.Wire ⊕ Out S g.diagram.box}
          {s' : (S.dom b').Wire → X.Wire ⊕ Out S g.diagram.box}
          {o : (S.cod b).Wire → X.Wire ⊕ Out S g.diagram.box}
          {o' : (S.cod b').Wire → X.Wire ⊕ Out S g.diagram.box}, (∀ w, s w = s' (h ▸ w)) →
          (∀ w, o w = o' (h ▸ w)) → Event.mk b s o = Event.mk b' s' o' := by
        rintro b _ rfl s s' o o' hs ho
        rw [funext hs, funext ho]
      have e : f.events (Diagram.mapOut σ h) = (f.traced.boxes.map σ).map (g.diagram.event id) := by
        refine Eq.trans (List.map_congr_left fun n _ => ?_) List.map_map.symm
        exact ev (h n) (fun w => hs (.inr ⟨n, w⟩)) fun w => rfl
      have p : (g.events id).Perm (f.events (Diagram.mapOut σ h)) := by
        rw [e]
        refine List.Perm.map _ ((List.perm_ext_iff_of_nodup g.traced.boxes_nodup
          (f.traced.boxes_nodup.map σ.injective)).2 fun n => ⟨fun _ => ?_, fun _ => g.traced.mem_boxes n⟩)
        exact List.mem_map.2 ⟨σ.symm n, f.traced.mem_boxes _, σ.apply_symm_apply n⟩
      have rf := run_term F G f (Diagram.mapOut σ h)
      have e' : f.diagram.ends (Diagram.mapOut σ h) = g.diagram.ends id :=
        funext fun y => hs (.inl y)
      rw [e'] at rf
      exact (Run.unique _ p (good_events g) (run_term F G g id) rf).symm

  end Run

  namespace Free

    /-- An object term names itself in the free symmetric monoidal category. -/
    theorem eval_ob : ∀ X : Obj S.Ob, X.eval (D := Free S) Obj.of = ob X
      | .of _ => rfl
      | .unit => rfl
      | .tensor X Y => congrArg₂ Obj.tensor (eval_ob X) (eval_ob Y)

    /-- The boxes, as morphisms of the free symmetric monoidal category. -/
    def box (b : S.Box) : (S.dom b).eval (D := Free S) Obj.of ⟶ (S.cod b).eval (D := Free S) Obj.of :=
      eqToHom (eval_ob _) ≫ of (.box b) ≫ eqToHom (eval_ob _).symm

    /-- A term names itself in the free symmetric monoidal category. -/
    theorem eval_of {X Y : Obj S.Ob} (f : Term S X Y) :
        HEq (f.eval (D := Free S) Obj.of box) (of f) := by
      have key {X' X Y' Y : Free S} (hX : X' = X) (hY : Y' = Y) (f : X ⟶ Y) :
          HEq (eqToHom hX ≫ f ≫ eqToHom hY.symm) f := by subst hX hY; simp
      have key₁ (k : ∀ X : Free S, Σ A B : Free S, (A ⟶ B)) {X' X : Free S} (h : X' = X) :
          HEq (k X').2.2 (k X).2.2 := by subst h; rfl
      have key₃ (k : ∀ X Y Z : Free S, Σ A B : Free S, (A ⟶ B)) {X' X Y' Y Z' Z : Free S}
          (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) : HEq (k X' Y' Z').2.2 (k X Y Z).2.2 := by
        subst hX hY hZ; rfl
      induction f with
      | id X => exact key₁ (fun X => ⟨X, X, 𝟙 X⟩) (eval_ob X)
      | @comp X Y Z f g ihf ihg =>
        have {X' X Y' Y Z' Z : Free S} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) {f' : X' ⟶ Y'}
            {f : X ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} (hf : HEq f' f) (hg : HEq g' g) :
            HEq (f' ≫ g') (f ≫ g) := by subst hX hY hZ hf hg; rfl
        exact this (eval_ob X) (eval_ob Y) (eval_ob Z) ihf ihg
      | @tensor X Y X₁ Y₁ f g ihf ihg =>
        have {X' X Y' Y Z' Z W' W : Free S} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) (hW : W' = W)
            {f' : X' ⟶ Y'} {f : X ⟶ Y} {g' : Z' ⟶ W'} {g : Z ⟶ W} (hf : HEq f' f) (hg : HEq g' g) :
            HEq (f' ⊗ₘ g') (f ⊗ₘ g) := by subst hX hY hZ hW hf hg; rfl
        exact this (eval_ob X) (eval_ob Y) (eval_ob X₁) (eval_ob Y₁) ihf ihg
      | assoc X Y Z => exact key₃ (fun X Y Z => ⟨_, _, (α_ X Y Z).hom⟩) (eval_ob X) (eval_ob Y) (eval_ob Z)
      | assocInv X Y Z =>
        exact key₃ (fun X Y Z => ⟨_, _, (α_ X Y Z).inv⟩) (eval_ob X) (eval_ob Y) (eval_ob Z)
      | leftUnitor X => exact key₁ (fun X => ⟨_, _, (λ_ X).hom⟩) (eval_ob X)
      | leftUnitorInv X => exact key₁ (fun X => ⟨_, _, (λ_ X).inv⟩) (eval_ob X)
      | rightUnitor X => exact key₁ (fun X => ⟨_, _, (ρ_ X).hom⟩) (eval_ob X)
      | rightUnitorInv X => exact key₁ (fun X => ⟨_, _, (ρ_ X).inv⟩) (eval_ob X)
      | braid X Y => exact key₃ (fun X Y _ => ⟨_, _, (β_ X Y).hom⟩) (eval_ob X) (eval_ob Y) (eval_ob Y)
      | box b => exact key (eval_ob _) (eval_ob _) _

  end Free

  /-- **Coherence for symmetric monoidal categories** (Theorem 3.12). An equation follows
  from the axioms if and only if the two diagrams are isomorphic. -/
  theorem follows_iff_iso (f g : Term S X Y) : Follows f g ↔ f.diagram.Iso g.diagram := by
    refine ⟨Follows.iso, fun h => Free.of_eq.1 (eq_of_heq ?_)⟩
    exact (Free.eval_of f).symm.trans
      ((heq_of_eq (eval_eq_of_iso (D := Free S) Obj.of Free.box h)).trans (Free.eval_of g))

end Symmetric

end DisCoLean.Graphical
