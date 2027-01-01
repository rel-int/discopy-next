import DisCoLean.Graphical.Soundness
import DisCoLean.Graphical.Trace
import Mathlib.Data.List.Perm.Basic

/-!
# Completeness: an equation that holds of the diagrams follows from the axioms

Every term equals a normal form, `Term.exists_normal`: closed loops beside one
trace around a row of boxes and a structural term. The row of boxes is itself an
object term, on the alphabet of boxes, so that a bijection between two rows is a
structural term by `Sym.exists_perm`, and sliding it around the trace reorders the
boxes. Two normal forms with isomorphic diagrams are then equal.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory Traced

universe u v

/-! ### Structural terms, in the free symmetric traced category -/

section Structural

  variable {S : Signature.{u, v}}

  /-- A structural term as a morphism of the free symmetric traced category. -/
  def Free.sym : {X Y : Obj S.Ob} → Sym X Y → ((Free.ob X) ⟶ (Free.ob Y))
    | _, _, .id X => 𝟙 (Free.ob X)
    | _, _, .comp f g => sym f ≫ sym g
    | _, _, .whiskerLeft X f => (Free.ob X) ◁ sym f
    | _, _, .whiskerRight f Z => sym f ▷ (Free.ob Z)
    | _, _, .assoc X Y Z => (α_ (Free.ob X) (Free.ob Y) (Free.ob Z)).hom
    | _, _, .assocInv X Y Z => (α_ (Free.ob X) (Free.ob Y) (Free.ob Z)).inv
    | _, _, .leftUnitor X => (λ_ (Free.ob X)).hom
    | _, _, .leftUnitorInv X => (λ_ (Free.ob X)).inv
    | _, _, .rightUnitor X => (ρ_ (Free.ob X)).hom
    | _, _, .rightUnitorInv X => (ρ_ (Free.ob X)).inv
    | _, _, .braid X Y => (β_ (Free.ob X) (Free.ob Y)).hom

  /-- A structural term as a term. -/
  def Sym.term : {X Y : Obj S.Ob} → Sym X Y → Term S X Y
    | _, _, .id X => .id X
    | _, _, .comp f g => .comp f.term g.term
    | _, _, .whiskerLeft X f => .tensor (.id X) f.term
    | _, _, .whiskerRight f Z => .tensor f.term (.id Z)
    | _, _, .assoc X Y Z => .assoc X Y Z
    | _, _, .assocInv X Y Z => .assocInv X Y Z
    | _, _, .leftUnitor X => .leftUnitor X
    | _, _, .leftUnitorInv X => .leftUnitorInv X
    | _, _, .rightUnitor X => .rightUnitor X
    | _, _, .rightUnitorInv X => .rightUnitorInv X
    | _, _, .braid X Y => .braid X Y

  theorem Free.of_term : ∀ {X Y : Obj S.Ob} (f : Sym X Y), Free.of f.term = Free.sym f
    | _, _, .id _ => rfl
    | _, _, .comp f g => congrArg₂ (· ≫ ·) (of_term f) (of_term g)
    | _, _, .whiskerLeft X f => congrArg ((Free.ob X) ◁ ·) (of_term f)
    | _, _, .whiskerRight f Z => congrArg (· ▷ (Free.ob Z)) (of_term f)
    | _, _, .assoc _ _ _ => rfl
    | _, _, .assocInv _ _ _ => rfl
    | _, _, .leftUnitor _ => rfl
    | _, _, .leftUnitorInv _ => rfl
    | _, _, .rightUnitor _ => rfl
    | _, _, .rightUnitorInv _ => rfl
    | _, _, .braid _ _ => rfl

  /-- An object term names itself. -/
  def Free.self : (X : Obj S.Ob) → (X.eval (D := Free S) (fun a => Free.ob (.of a)) ≅ (Free.ob X))
    | .of _ => Iso.refl _
    | .unit => Iso.refl _
    | .tensor X Y => self X ⊗ᵢ self Y

  theorem Free.eval_self {X Y : Obj S.Ob} (f : Sym X Y) :
      f.eval (D := Free S) (fun a => Free.ob (.of a)) ≫ (self Y).hom = (self X).hom ≫ sym f := by
    induction f with
    | id X => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | comp f g ihf ihg =>
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ihg).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ihf).trans (Category.assoc _ _ _))
    | whiskerLeft X f ih =>
      exact (whiskerLeft_comp_tensorHom _ _ _).trans
        ((congrArg (_ ⊗ₘ ·) ih).trans (tensorHom_comp_whiskerLeft _ _ _).symm)
    | whiskerRight f Z ih =>
      exact (whiskerRight_comp_tensorHom _ _ _).trans
        ((congrArg (· ⊗ₘ _) ih).trans (tensorHom_comp_whiskerRight _ _ _).symm)
    | assoc X Y Z => exact (associator_naturality _ _ _).symm
    | assocInv X Y Z => exact (associator_inv_naturality _ _ _).symm
    | leftUnitor X => exact ((congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)).symm
    | leftUnitorInv X =>
      exact ((leftUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm)).symm
    | rightUnitor X => exact ((congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)).symm
    | rightUnitorInv X =>
      exact ((rightUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (tensorHom_id _ _).symm)).symm
    | braid X Y => exact (BraidedCategory.braiding_naturality _ _).symm

  /-- Structural terms with the same permutation are equal in the free symmetric traced category. -/
  theorem Free.sym_eq {X Y : Obj S.Ob} (f g : Sym X Y) (h : f.perm = g.perm) :
      (sym f : (Free.ob X) ⟶ Free.ob Y) = sym g := by
    rw [← cancel_epi (self X).hom, ← eval_self, ← eval_self, Sym.eval_eq _ f g h]

end Structural

/-! ### Rows of boxes -/

namespace Obj

  universe w

  variable {α : Type u} {β : Type w}

  /-- Replace each variable by an object term. -/
  def bind (k : α → Obj β) : Obj α → Obj β
    | .of a => k a
    | .unit => .unit
    | .tensor X Y => .tensor (X.bind k) (Y.bind k)

  /-- The wires of a substitution: one of `X`, then one of what replaces it. -/
  def port (k : α → Obj β) : (X : Obj α) → ((X.bind k).Wire ≃ Σ n : X.Wire, (k (X.label n)).Wire)
    | .of _ => ⟨fun w => ⟨(), w⟩, fun p => p.2, fun _ => rfl, fun _ => rfl⟩
    | .unit => ⟨fun w => w.elim, fun p => p.1.elim, fun w => w.elim, fun p => p.1.elim⟩
    | .tensor X Y => (Equiv.sumCongr (port k X) (port k Y)).trans
        (Equiv.sumSigmaDistrib fun n : X.Wire ⊕ Y.Wire => (k ((Obj.tensor X Y).label n)).Wire).symm

  theorem label_port (k : α → Obj β) : ∀ (X : Obj α) (n : X.Wire) (w : (k (X.label n)).Wire),
      (X.bind k).label ((X.port k).symm ⟨n, w⟩) = (k (X.label n)).label w
    | .of _, _, _ => rfl
    | .unit, n, _ => n.elim
    | .tensor X _, .inl n, w => label_port k X n w
    | .tensor _ Y, .inr n, w => label_port k Y n w

  instance finite_wire : ∀ X : Obj α, Finite X.Wire
    | .of _ => inferInstanceAs (Finite Unit)
    | .unit => inferInstanceAs (Finite Empty)
    | .tensor X Y => have := finite_wire X; have := finite_wire Y; inferInstanceAs (Finite (_ ⊕ _))

end Obj

namespace Sym

  universe w

  variable {α : Type u} {β : Type w}

  /-- A structural term between substitutions. -/
  def bind (k : α → Obj β) : {X Y : Obj α} → Sym X Y → Sym (X.bind k) (Y.bind k)
    | _, _, .id X => .id (X.bind k)
    | _, _, .comp f g => .comp (f.bind k) (g.bind k)
    | _, _, .whiskerLeft X f => .whiskerLeft (X.bind k) (f.bind k)
    | _, _, .whiskerRight f Z => .whiskerRight (f.bind k) (Z.bind k)
    | _, _, .assoc X Y Z => .assoc (X.bind k) (Y.bind k) (Z.bind k)
    | _, _, .assocInv X Y Z => .assocInv (X.bind k) (Y.bind k) (Z.bind k)
    | _, _, .leftUnitor X => .leftUnitor (X.bind k)
    | _, _, .leftUnitorInv X => .leftUnitorInv (X.bind k)
    | _, _, .rightUnitor X => .rightUnitor (X.bind k)
    | _, _, .rightUnitorInv X => .rightUnitorInv (X.bind k)
    | _, _, .braid X Y => .braid (X.bind k) (Y.bind k)

  theorem perm_bind (k : α → Obj β) {X Y : Obj α} (f : Sym X Y) :
      ∀ (n : X.Wire) (h : X.label n = Y.label (f.perm n)) (w : (k (X.label n)).Wire),
        (f.bind k).perm ((X.port k).symm ⟨n, w⟩) = (Y.port k).symm ⟨f.perm n, h ▸ w⟩ := by
    induction f with
    | id X => intro n h w; rfl
    | comp f g ihf ihg =>
      intro n h w
      have h1 := (f.label_perm n).symm
      have h2 := (g.label_perm (f.perm n)).symm
      refine (congrArg (g.bind k).perm (ihf n h1 w)).trans ((ihg _ h2 _).trans ?_)
      refine congrArg (fun w => (Obj.port k _).symm ⟨g.perm (f.perm n), w⟩) ?_
      have : ∀ {a b c : α} (h1 : a = b) (h2 : b = c) (w : (k a).Wire),
          h2 ▸ (h1 ▸ w : (k b).Wire) = (h1.trans h2 ▸ w : (k c).Wire) := by
        rintro _ _ _ rfl rfl _; rfl
      exact this h1 h2 w
    | whiskerLeft X f ih =>
      rintro (n | n) h w
      · rfl
      · exact congrArg Sum.inr (ih n h w)
    | whiskerRight f Z ih =>
      rintro (n | n) h w
      · exact congrArg Sum.inl (ih n h w)
      · rfl
    | assoc X Y Z => rintro ((n | n) | n) h w <;> rfl
    | assocInv X Y Z => rintro (n | (n | n)) h w <;> rfl
    | leftUnitor X =>
      rintro (n | n) h w
      · exact n.elim
      · rfl
    | leftUnitorInv X => intro n h w; rfl
    | rightUnitor X =>
      rintro (n | n) h w
      · rfl
      · exact n.elim
    | rightUnitorInv X => intro n h w; rfl
    | braid X Y => rintro (n | n) h w <;> rfl

end Sym

section Boxes

  variable {S : Signature.{u, v}}

  /-- A row of boxes, side by side. -/
  def boxes : (B : Obj S.Box) → Term S (B.bind S.dom) (B.bind S.cod)
    | .of b => .box b
    | .unit => .id .unit
    | .tensor B C => .tensor (boxes B) (boxes C)

  /-- A row of boxes, as a morphism. -/
  abbrev row (B : Obj S.Box) : Free.ob (B.bind S.dom) ⟶ Free.ob (B.bind S.cod) := Free.of (boxes B)

  /-- The boxes of a row can be reordered. -/
  theorem row_natural {B C : Obj S.Box} (g : Sym B C) :
      row B ≫ Free.sym (g.bind S.cod) = Free.sym (g.bind S.dom) ≫ row C := by
    induction g with
    | id X => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | comp f g ihf ihg =>
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ihf).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ihg).trans (Category.assoc _ _ _).symm)
    | @whiskerLeft X Y Z f ih =>
      exact (tensorHom_comp_whiskerLeft (row X) (row Y) (Free.sym (f.bind S.cod))).trans
        ((congrArg (row X ⊗ₘ ·) ih).trans
          (whiskerLeft_comp_tensorHom (row X) (Free.sym (f.bind S.dom)) (row Z)).symm)
    | @whiskerRight X Y f Z ih =>
      exact (tensorHom_comp_whiskerRight (row X) (Free.sym (f.bind S.cod)) (row Z)).trans
        ((congrArg (· ⊗ₘ row Z) ih).trans
          (whiskerRight_comp_tensorHom (Free.sym (f.bind S.dom)) (row Y) (row Z)).symm)
    | assoc X Y Z => exact associator_naturality (row X) (row Y) (row Z)
    | assocInv X Y Z => exact associator_inv_naturality (row X) (row Y) (row Z)
    | leftUnitor X =>
      exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom (𝟙_ (Free S)) (row X))).trans
        (leftUnitor_naturality (row X))
    | leftUnitorInv X =>
      exact (leftUnitor_inv_naturality (row X)).trans
        (congrArg ((λ_ _).inv ≫ ·) (id_tensorHom (𝟙_ (Free S)) (row X)).symm)
    | rightUnitor X =>
      exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id (row X) (𝟙_ (Free S)))).trans
        (rightUnitor_naturality (row X))
    | rightUnitorInv X =>
      exact (rightUnitor_inv_naturality (row X)).trans
        (congrArg ((ρ_ _).inv ≫ ·) (tensorHom_id (row X) (𝟙_ (Free S))).symm)
    | braid X Y => exact BraidedCategory.braiding_naturality (row X) (row Y)

end Boxes

/-! ### Every term has a normal form -/

section Normal

  variable {S : Signature.{u, v}} {A X Y Z X' Y' : Obj S.Ob}

  /-- Closed loops beside a morphism, one for each variable. -/
  def loopsBeside {X Y : Free S} (l : List S.Ob) (g : X ⟶ Y) : X ⟶ Y :=
    l.foldr (fun a => act (Traced.loop (Free.ob (.of a)))) g

  /-- What closed loops float out of. -/
  theorem map_loopsBeside {X Y X' Y' : Free S} (φ : (X ⟶ Y) → (X' ⟶ Y'))
      (h : ∀ s g, φ (act s g) = act s (φ g)) (l : List S.Ob) (g : X ⟶ Y) :
      φ (loopsBeside l g) = loopsBeside l (φ g) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact (h _ _).trans (congrArg (act _) ih)

  theorem loopsBeside_append {X Y : Free S} (l m : List S.Ob) (g : X ⟶ Y) :
      loopsBeside l (loopsBeside m g) = loopsBeside (l ++ m) g :=
    (List.foldr_append).symm

  theorem loopsBeside_perm {X Y : Free S} {l m : List S.Ob} (h : l.Perm m) (g : X ⟶ Y) :
      loopsBeside l g = loopsBeside m g := by
    induction h with
    | nil => rfl
    | cons a _ ih => exact congrArg (act _) ih
    | swap a b l => exact act_act _ _ _
    | trans _ _ ih ih' => exact ih.trans ih'

  /-- One trace around a row of boxes and a structural term. -/
  def around (B : Obj S.Box) (f : Sym (.tensor X (B.bind S.cod)) (.tensor Y (B.bind S.dom))) :
      Free.ob X ⟶ Free.ob Y :=
    Traced.trace (Free.ob (B.bind S.dom)) (Free.ob X ◁ row B ≫ Free.sym f)

  /-- The morphisms with a normal form. -/
  def IsNormal (t : Free.ob X ⟶ Free.ob Y) : Prop := ∃ B l f, t = loopsBeside l (around B f)

  theorem IsNormal.loops {t : Free.ob X ⟶ Free.ob Y} (h : IsNormal t) (l : List S.Ob) :
      IsNormal (loopsBeside l t) := by
    obtain ⟨B, m, f, rfl⟩ := h
    exact ⟨B, l ++ m, f, loopsBeside_append _ _ _⟩

  theorem isNormal_sym (f : Sym X Y) : IsNormal (Free.sym f) := by
    refine ⟨.unit, [], .whiskerRight f .unit, ?_⟩
    have h : around .unit (.whiskerRight f .unit) = (ρ_ (Free.ob X)).inv ≫
        (Free.ob X ◁ 𝟙 (𝟙_ (Free S)) ≫ Free.sym f ▷ 𝟙_ (Free S)) ≫ (ρ_ (Free.ob Y)).hom :=
      Traced.trace_unit _
    refine Eq.trans ?_ h.symm
    simp

  theorem isNormal_box (b : S.Box) : IsNormal (Free.of (.box b)) :=
    ⟨.of b, [], .braid (S.dom b) (S.cod b), (trace_self _).symm⟩

  theorem IsNormal.comp_sym {t : Free.ob X ⟶ Free.ob Y} (h : IsNormal t) (g : Sym Y Z) :
      IsNormal (t ≫ Free.sym g) := by
    obtain ⟨B, l, f, rfl⟩ := h
    refine ⟨B, l, .comp f (.whiskerRight g _), ?_⟩
    rw [map_loopsBeside (· ≫ Free.sym g) fun s k => act_comp s k _]
    refine congrArg _ ((trace_comp _ _).trans (congrArg _ (Category.assoc _ _ _)))

  theorem IsNormal.tensor {t : Free.ob X ⟶ Free.ob Y} {t' : Free.ob X' ⟶ Free.ob Y'}
      (h : IsNormal t) (h' : IsNormal t') :
      IsNormal (X := .tensor X X') (Y := .tensor Y Y') (t ⊗ₘ t') := by
    obtain ⟨B, l, f, rfl⟩ := h
    obtain ⟨B', l', f', rfl⟩ := h'
    have e := (map_loopsBeside (· ⊗ₘ Graphical.loopsBeside l' (around B' f'))
      (fun s k => act_tensor s k _) l (around B f)).trans (congrArg _
        (map_loopsBeside (around B f ⊗ₘ ·) (fun s k => tensor_act s k _) l' (around B' f')))
    refine (congrArg (IsNormal (X := .tensor X X') (Y := .tensor Y Y')) e).mpr ?_
    refine IsNormal.loops (IsNormal.loops ?_ _) _
    let pre (V U : Obj S.Ob) : Sym (.tensor (.tensor X X') (.tensor V U))
        (.tensor (.tensor X' V) (.tensor X U)) :=
      .comp (.assocInv (.tensor X X') V U) (.comp (.whiskerRight (.assoc X X' V) U)
        (.comp (.whiskerRight (.braid X (.tensor X' V)) U) (.assoc (.tensor X' V) X U)))
    let post (V U : Obj S.Ob) : Sym (.tensor (.tensor Y' V) (.tensor Y U))
        (.tensor (.tensor Y Y') (.tensor V U)) :=
      .comp (.assocInv (.tensor Y' V) Y U) (.comp (.whiskerRight (.braid (.tensor Y' V) Y) U)
        (.comp (.whiskerRight (.assocInv Y Y' V) U) (.assoc (.tensor Y Y') V U)))
    refine ⟨.tensor B' B, [], .comp (pre _ _) (.comp
      (.comp (.whiskerRight f' _) (.whiskerLeft _ f)) (post _ _)), ?_⟩
    exact (tensor_trace _ _).trans (congrArg _
      (tensor_trace_row (row B') (row B) (Free.sym f') (Free.sym f) (Free.sym (post _ _))))

  /-- A trace around a structural term is a structural term, with closed loops. -/
  theorem trace_sym (U : Obj S.Ob) : ∀ {X Y : Obj S.Ob} (f : Sym (.tensor X U) (.tensor Y U)),
      ∃ (l : List S.Ob) (g : Sym X Y),
        Traced.trace (A := Free.ob X) (B := Free.ob Y) (Free.ob U) (Free.sym f) =
          loopsBeside l (Free.sym g) := by
    induction U with
    | unit =>
      intro X Y f
      exact ⟨[], .comp (.rightUnitorInv X) (.comp f (.rightUnitor Y)), Traced.trace_unit _⟩
    | tensor U V ihU ihV =>
      intro X Y f
      obtain ⟨l, g, h⟩ := ihV (.comp (.assoc X U V) (.comp f (.assocInv Y U V)))
      obtain ⟨m, k, h'⟩ := ihU g
      refine ⟨l ++ m, k, (Traced.trace_tensor _).trans ((congrArg _ h).trans ?_)⟩
      rw [map_loopsBeside (Traced.trace (A := Free.ob X) (B := Free.ob Y) (Free.ob U))
        fun s k => act_trace s k, h', loopsBeside_append]
    | of a =>
      intro X Y f
      let c : X.Wire ≃ Y.Wire := Wiring.cut (A := X.Wire) (B := Y.Wire) f.perm
      have hc : ∀ x, f.perm (.inl x) = .inl (c x) ∨
          (f.perm (.inl x) = .inr () ∧ f.perm (.inr ()) = .inl (c x)) :=
        Wiring.cut_cases (A := X.Wire) (B := Y.Wire) f.perm
      have hl : ∀ x, Y.label (c x) = X.label x := by
        intro x
        have h1 := f.label_perm (.inl x)
        have h2 := f.label_perm (.inr ())
        rcases hc x with h | ⟨h, h'⟩
        · rw [h] at h1; exact h1
        · rw [h] at h1; rw [h'] at h2; exact h2.trans h1
      obtain ⟨g, hg⟩ := Sym.exists_perm c hl
      have hg' : ∀ x, g.perm x = c x := fun x => congrFun (congrArg _ hg) x
      rcases h : f.perm (.inr ()) with y | ⟨⟩
      · -- the wire does not come back to itself: yank it
        have hy : Y.label y = a := by
          have := f.label_perm (.inr ())
          rw [h] at this; exact this
        let v : Sym (.tensor (Y.remove y) (.of a)) Y := .comp (.braid _ _) (.pull Y y hy)
        have hv : v.perm (.inr ()) = y := Sym.perm_pull_inl Y y hy
        obtain ⟨u, hu⟩ := Sym.exists_perm (X := X) (Y := .tensor (Y.remove y) (.of a))
          (c.trans v.perm.symm) fun x => (v.label_perm _).symm.trans
            ((congrArg Y.label (v.perm.apply_symm_apply _)).trans (hl x))
        have hu' : ∀ x, u.perm x = v.perm.symm (c x) := fun x => congrFun (congrArg _ hu) x
        let m : Sym (.tensor (.tensor (Y.remove y) (.of a)) (.of a))
            (.tensor (.tensor (Y.remove y) (.of a)) (.of a)) :=
          .comp (.assoc _ _ _) (.comp (.whiskerLeft _ (.braid _ _)) (.assocInv _ _ _))
        have hf : f.perm = (Sym.comp (.whiskerRight u (.of a))
            (.comp m (.whiskerRight v (.of a)))).perm := by
          refine Equiv.ext ?_
          rintro (x | ⟨⟩)
          · change f.perm (.inl x) = Sum.map v.perm id (m.perm (.inl (u.perm x)))
            rw [hu']
            rcases hq : v.perm.symm (c x) with w | ⟨⟩ <;>
              have hq' := (v.perm.symm_apply_eq.1 hq)
            · rcases hc x with h1 | ⟨_, h2⟩
              · exact h1.trans (congrArg Sum.inl hq')
              · have : y = c x := Sum.inl_injective (h.symm.trans h2)
                exact absurd (v.perm.injective (hv.trans (this.trans hq'))) Sum.inr_ne_inl
            · rcases hc x with h1 | ⟨h1, _⟩
              · have : c x = y := hq'.trans hv
                exact absurd (f.perm.injective (h1.trans ((congrArg _ this).trans h.symm)))
                  Sum.inl_ne_inr
              · exact h1
          · exact h.trans (congrArg Sum.inl hv.symm)
        refine ⟨[], .comp u v, (congrArg _ (Free.sym_eq _ _ hf)).trans ?_⟩
        refine (Traced.tighten (Free.sym u) (Free.sym m) (Free.sym v)).trans ?_
        refine congrArg (Free.sym u ≫ ·) ((congrArg (· ≫ Free.sym v) (trace_beside _ _)).trans ?_)
        exact Category.id_comp _
      · -- the wire is a closed loop
        have hf : f.perm = (Sym.whiskerRight g (.of a)).perm := by
          refine Equiv.ext ?_
          rintro (x | ⟨⟩)
          · rcases hc x with h1 | ⟨_, h2⟩
            · exact h1.trans (congrArg Sum.inl (hg' x).symm)
            · exact absurd (h.symm.trans h2) Sum.inr_ne_inl
          · exact h
        refine ⟨[a], g, (congrArg _ (Free.sym_eq _ _ hf)).trans ?_⟩
        have h1 := trace_comp (𝟙 (Free.ob X ⊗ Free.ob (.of a))) (Free.sym g)
        rw [trace_id, act_comp, Category.id_comp, Category.id_comp] at h1
        exact h1.symm

  theorem IsNormal.trace {t : Free.ob (.tensor X A) ⟶ Free.ob (.tensor Y A)} (h : IsNormal t) :
      IsNormal (Traced.trace (A := Free.ob X) (B := Free.ob Y) (Free.ob A) t) := by
    obtain ⟨B, l, f, rfl⟩ := h
    rw [map_loopsBeside (Traced.trace (A := Free.ob X) (B := Free.ob Y) (Free.ob A))
      fun s k => act_trace s k]
    refine IsNormal.loops ?_ _
    let τ (X V U : Obj S.Ob) : Sym (.tensor (.tensor X V) U) (.tensor (.tensor X U) V) :=
      .comp (.assoc X V U) (.comp (.whiskerLeft X (.braid V U)) (.assocInv X U V))
    obtain ⟨m, g, hg⟩ := trace_sym A (.comp (τ X _ A) (.comp f (τ Y A _)))
    refine ⟨B, m, g, (exchange _).trans ?_⟩
    have h1 : Traced.trace (A := Free.ob X ⊗ Free.ob (B.bind S.dom))
        (B := Free.ob Y ⊗ Free.ob (B.bind S.dom)) (Free.ob A)
        ((Free.ob X ◁ row B) ▷ Free.ob A ≫
          Free.sym (.comp (τ X _ A) (.comp f (τ Y A _)))) =
        loopsBeside m (Free.ob X ◁ row B ≫ Free.sym g) := by
      refine (comp_trace _ _).symm.trans ((congrArg (_ ≫ ·) hg).trans ?_)
      exact map_loopsBeside (Free.ob X ◁ row B ≫ ·) (fun s k => comp_act s _ k) _ _
    refine Eq.trans (congrArg _ ?_) ((congrArg _ h1).trans
      (map_loopsBeside (Traced.trace _) (fun s k => act_trace s k) _ _))
    exact congrArg _ (exchange_row (row B) (Free.sym f) (Free.sym (τ Y A _)))

  /-- **Every term has a normal form.** -/
  theorem exists_normal {X Y : Obj S.Ob} (t : Term S X Y) : IsNormal (Free.of t) := by
    induction t with
    | id X => exact isNormal_sym (.id X)
    | comp f g ihf ihg =>
      have h : Free.of (.comp f g) = Free.of f ≫ Free.of g := rfl
      rw [h, ← comp_eq_trace]
      exact ((ihf.tensor ihg).comp_sym (.braid _ _)).trace
    | tensor f g ihf ihg => exact ihf.tensor ihg
    | assoc X Y Z => exact isNormal_sym (.assoc X Y Z)
    | assocInv X Y Z => exact isNormal_sym (.assocInv X Y Z)
    | leftUnitor X => exact isNormal_sym (.leftUnitor X)
    | leftUnitorInv X => exact isNormal_sym (.leftUnitorInv X)
    | rightUnitor X => exact isNormal_sym (.rightUnitor X)
    | rightUnitorInv X => exact isNormal_sym (.rightUnitorInv X)
    | braid X Y => exact isNormal_sym (.braid X Y)
    | box b => exact isNormal_box b
    | trace X f ih => exact ih.trace

end Normal

end DisCoLean.Graphical
