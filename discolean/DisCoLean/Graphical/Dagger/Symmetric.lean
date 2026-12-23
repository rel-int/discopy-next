import DisCoLean.Graphical.Dagger.Traced

/-!
# Coherence for dagger symmetric monoidal categories

Coherence for dagger symmetric monoidal categories, which P. Selinger, *A survey of
graphical languages for monoidal categories* (arXiv:0908.3347), Section 7.2, states with
no number: an equation follows from the axioms if and only if the diagrams of its two
sides are isomorphic, where the dagger of a diagram is its mirror image.

The proof is that of `DisCoLean.Graphical.Dagger.Traced`, from Theorem 3.12.
-/

namespace DisCoLean.Graphical.Symmetric

open CategoryTheory MonoidalCategory

universe u v u' v'

variable {S : Signature.{u, v}} {X Y : Obj S.both.Ob}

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

theorem Term.traced_dagger {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
    f.dagger.traced = f.traced.dagger := by
  induction f with
  | comp f g ihf ihg => exact congrArg₂ Graphical.Term.comp ihg ihf
  | tensor f g ihf ihg => exact congrArg₂ Graphical.Term.tensor ihf ihg
  | box b => rcases b with _ | _ <;> rfl
  | _ => rfl

theorem Term.dagger_dagger {X Y : Obj S.both.Ob} (f : Term S.both X Y) : f.dagger.dagger = f := by
  induction f with
  | comp f g ihf ihg => exact congrArg₂ Term.comp ihf ihg
  | tensor f g ihf ihg => exact congrArg₂ Term.tensor ihf ihg
  | box b => rcases b with _ | _ <;> rfl
  | _ => rfl

/-- The diagram of the dagger of a term is the mirror image of its diagram. -/
theorem Term.dagger_iso (f : Term S.both X Y) : f.dagger.diagram.Iso f.diagram.mirror :=
  Eq.subst (motive := fun t => t.diagram.Iso f.diagram.mirror) f.traced_dagger.symm f.traced.dagger_iso

/-- When an equation follows from the axioms, so does its dagger. -/
theorem Follows.dagger {f g : Term S.both X Y} (h : Follows f g) : Follows f.dagger g.dagger :=
  (follows_iff_iso _ _).2 (f.dagger_iso.trans (h.iso.mirror.trans g.dagger_iso.symm))

/-- The dagger of a term with no dagger but on its boxes names the dagger. -/
theorem eval_dagger {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
    [DaggerSymmetricCategory D] (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)
    {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
    f.dagger.eval (S := S.both) F (evalBoth F G) =
      Graphical.dagger (f.eval (S := S.both) F (evalBoth F G)) := by
  induction f with
  | comp f g ihf ihg => exact (congrArg₂ (· ≫ ·) ihg ihf).trans (DaggerCategory.dagger_comp _ _).symm
  | tensor f g ihf ihg =>
    exact (congrArg₂ (· ⊗ₘ ·) ihf ihg).trans (DaggerSymmetricCategory.dagger_tensor _ _).symm
  | box b =>
    rcases b with b | b
    · rfl
    · exact (DaggerCategory.dagger_dagger _).symm
  | id X => exact (DaggerCategory.dagger_id _).symm
  | assoc X Y Z => exact (DaggerSymmetricCategory.dagger_associator _ _ _).symm
  | assocInv X Y Z =>
    exact (DaggerCategory.dagger_eq_symm (DaggerSymmetricCategory.dagger_associator _ _ _)).symm
  | leftUnitor X => exact (DaggerSymmetricCategory.dagger_leftUnitor _).symm
  | leftUnitorInv X =>
    exact (DaggerCategory.dagger_eq_symm (DaggerSymmetricCategory.dagger_leftUnitor _)).symm
  | rightUnitor X => exact (DaggerSymmetricCategory.dagger_rightUnitor _).symm
  | rightUnitorInv X =>
    exact (DaggerCategory.dagger_eq_symm (DaggerSymmetricCategory.dagger_rightUnitor _)).symm
  | braid X Y =>
    exact (SymmetricCategory.braiding_swap_eq_inv_braiding _ _).trans
      (DaggerSymmetricCategory.dagger_braiding _ _).symm

end DisCoLean.Graphical.Symmetric


namespace DisCoLean.Graphical.DaggerSymmetric

open CategoryTheory MonoidalCategory

universe u v u' v'

/-- The morphism terms in the language of dagger symmetric monoidal categories. -/
inductive Term (S : Signature.{u, v}) : Obj S.Ob → Obj S.Ob → Type (max u v)
  | id (X : Obj S.Ob) : Term S X X
  | comp {X Y Z : Obj S.Ob} (f : Term S X Y) (g : Term S Y Z) : Term S X Z
  | tensor {X Y X' Y' : Obj S.Ob} (f : Term S X Y) (g : Term S X' Y') :
      Term S (.tensor X X') (.tensor Y Y')
  | assoc (X Y Z : Obj S.Ob) : Term S (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | assocInv (X Y Z : Obj S.Ob) : Term S (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
  | leftUnitor (X : Obj S.Ob) : Term S (.tensor .unit X) X
  | leftUnitorInv (X : Obj S.Ob) : Term S X (.tensor .unit X)
  | rightUnitor (X : Obj S.Ob) : Term S (.tensor X .unit) X
  | rightUnitorInv (X : Obj S.Ob) : Term S X (.tensor X .unit)
  | braid (X Y : Obj S.Ob) : Term S (.tensor X Y) (.tensor Y X)
  | box (b : S.Box) : Term S (S.dom b) (S.cod b)
  | dagger {X Y : Obj S.Ob} (f : Term S X Y) : Term S Y X

/-- The equation `f = g` follows from the axioms of dagger symmetric monoidal categories. -/
inductive Follows {S : Signature.{u, v}} : {X Y : Obj S.Ob} → Term S X Y → Term S X Y → Prop
  -- equational reasoning
  | refl {X Y} (f : Term S X Y) : Follows f f
  | symm {X Y} {f g : Term S X Y} : Follows f g → Follows g f
  | trans {X Y} {f g h : Term S X Y} : Follows f g → Follows g h → Follows f h
  | comp {X Y Z} {f f' : Term S X Y} {g g' : Term S Y Z} :
      Follows f f' → Follows g g' → Follows (.comp f g) (.comp f' g')
  | tensor {X Y X' Y'} {f f' : Term S X Y} {g g' : Term S X' Y'} :
      Follows f f' → Follows g g' → Follows (.tensor f g) (.tensor f' g')
  | dagger {X Y} {f f' : Term S X Y} : Follows f f' → Follows (.dagger f) (.dagger f')
  -- categories
  | id_comp {X Y} (f : Term S X Y) : Follows (.comp (.id X) f) f
  | comp_id {X Y} (f : Term S X Y) : Follows (.comp f (.id Y)) f
  | comp_assoc {W X Y Z} (f : Term S W X) (g : Term S X Y) (h : Term S Y Z) :
      Follows (.comp (.comp f g) h) (.comp f (.comp g h))
  -- monoidal categories
  | tensor_id (X Y) : Follows (.tensor (.id X) (.id Y)) (.id (.tensor X Y))
  | tensor_comp {X Y Z X' Y' Z'} (f : Term S X Y) (g : Term S Y Z) (f' : Term S X' Y')
      (g' : Term S Y' Z') :
      Follows (.comp (.tensor f f') (.tensor g g')) (.tensor (.comp f g) (.comp f' g'))
  | assoc_inv (X Y Z) : Follows (.comp (.assoc X Y Z) (.assocInv X Y Z)) (.id _)
  | inv_assoc (X Y Z) : Follows (.comp (.assocInv X Y Z) (.assoc X Y Z)) (.id _)
  | leftUnitor_inv (X) : Follows (.comp (.leftUnitor X) (.leftUnitorInv X)) (.id _)
  | inv_leftUnitor (X) : Follows (.comp (.leftUnitorInv X) (.leftUnitor X)) (.id _)
  | rightUnitor_inv (X) : Follows (.comp (.rightUnitor X) (.rightUnitorInv X)) (.id _)
  | inv_rightUnitor (X) : Follows (.comp (.rightUnitorInv X) (.rightUnitor X)) (.id _)
  | assoc_natural {X Y X' Y' X'' Y''} (f : Term S X Y) (g : Term S X' Y') (h : Term S X'' Y'') :
      Follows (.comp (.tensor (.tensor f g) h) (.assoc Y Y' Y''))
        (.comp (.assoc X X' X'') (.tensor f (.tensor g h)))
  | leftUnitor_natural {X Y} (f : Term S X Y) :
      Follows (.comp (.tensor (.id .unit) f) (.leftUnitor Y)) (.comp (.leftUnitor X) f)
  | rightUnitor_natural {X Y} (f : Term S X Y) :
      Follows (.comp (.tensor f (.id .unit)) (.rightUnitor Y)) (.comp (.rightUnitor X) f)
  | pentagon (W X Y Z) :
      Follows (.comp (.tensor (.assoc W X Y) (.id Z))
          (.comp (.assoc W (.tensor X Y) Z) (.tensor (.id W) (.assoc X Y Z))))
        (.comp (.assoc (.tensor W X) Y Z) (.assoc W X (.tensor Y Z)))
  | triangle (X Y) :
      Follows (.comp (.assoc X .unit Y) (.tensor (.id X) (.leftUnitor Y)))
        (.tensor (.rightUnitor X) (.id Y))
  -- dagger symmetric monoidal categories
  | braid_natural {X Y X' Y'} (f : Term S X Y) (g : Term S X' Y') :
      Follows (.comp (.tensor f g) (.braid Y Y')) (.comp (.braid X X') (.tensor g f))
  | braid_braid (X Y) : Follows (.comp (.braid X Y) (.braid Y X)) (.id _)
  | hexagon (X Y Z) :
      Follows (.comp (.assoc X Y Z) (.comp (.braid X (.tensor Y Z)) (.assoc Y Z X)))
        (.comp (.tensor (.braid X Y) (.id Z))
          (.comp (.assoc Y X Z) (.tensor (.id Y) (.braid X Z))))
  | hexagon_inv (X Y Z) :
      Follows (.comp (.assocInv X Y Z) (.comp (.braid (.tensor X Y) Z) (.assocInv Z X Y)))
        (.comp (.tensor (.id X) (.braid Y Z))
          (.comp (.assocInv X Z Y) (.tensor (.braid X Z) (.id Y))))
  -- the dagger
  | dagger_id (X) : Follows (.dagger (.id X)) (.id X)
  | dagger_comp {X Y Z} (f : Term S X Y) (g : Term S Y Z) :
      Follows (.dagger (.comp f g)) (.comp (.dagger g) (.dagger f))
  | dagger_dagger {X Y} (f : Term S X Y) : Follows (.dagger (.dagger f)) f
  | dagger_tensor {X Y X' Y'} (f : Term S X Y) (g : Term S X' Y') :
      Follows (.dagger (.tensor f g)) (.tensor (.dagger f) (.dagger g))
  | dagger_assoc (X Y Z) : Follows (.dagger (.assoc X Y Z)) (.assocInv X Y Z)
  | dagger_leftUnitor (X) : Follows (.dagger (.leftUnitor X)) (.leftUnitorInv X)
  | dagger_rightUnitor (X) : Follows (.dagger (.rightUnitor X)) (.rightUnitorInv X)
  | dagger_braid (X Y) : Follows (.dagger (.braid X Y)) (.braid Y X)

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-! ### The diagram of a term -/

/-- The diagram of a term: its dagger is its mirror image. -/
def Term.diagram : {X Y : Obj S.Ob} → Term S X Y → Diagram S.both X Y
  | _, _, .comp f g => f.diagram.comp g.diagram
  | _, _, .tensor f g => f.diagram.tensor g.diagram
  | _, _, .dagger f => f.diagram.mirror
  | _, _, .box b => .ofBox S.both (.inl b)
  | _, _, .id X => .ofPerm (Sym.id X).perm (Sym.id X).label_perm
  | _, _, .assoc X Y Z => .ofPerm (Sym.assoc X Y Z).perm (Sym.assoc X Y Z).label_perm
  | _, _, .assocInv X Y Z => .ofPerm (Sym.assocInv X Y Z).perm (Sym.assocInv X Y Z).label_perm
  | _, _, .leftUnitor X => .ofPerm (Sym.leftUnitor X).perm (Sym.leftUnitor X).label_perm
  | _, _, .leftUnitorInv X => .ofPerm (Sym.leftUnitorInv X).perm (Sym.leftUnitorInv X).label_perm
  | _, _, .rightUnitor X => .ofPerm (Sym.rightUnitor X).perm (Sym.rightUnitor X).label_perm
  | _, _, .rightUnitorInv X => .ofPerm (Sym.rightUnitorInv X).perm (Sym.rightUnitorInv X).label_perm
  | _, _, .braid X Y => .ofPerm (Sym.braid X Y).perm (Sym.braid X Y).label_perm

/-- The term with its daggers moved down to the boxes. -/
def Term.push : {X Y : Obj S.Ob} → Term S X Y → Symmetric.Term S.both X Y
  | _, _, .comp f g => .comp f.push g.push
  | _, _, .tensor f g => .tensor f.push g.push
  | _, _, .dagger f => f.push.dagger
  | _, _, .box b => .box (S := S.both) (.inl b)
  | _, _, .id X => .id (S := S.both) X
  | _, _, .assoc X Y Z => .assoc (S := S.both) X Y Z
  | _, _, .assocInv X Y Z => .assocInv (S := S.both) X Y Z
  | _, _, .leftUnitor X => .leftUnitor (S := S.both) X
  | _, _, .leftUnitorInv X => .leftUnitorInv (S := S.both) X
  | _, _, .rightUnitor X => .rightUnitor (S := S.both) X
  | _, _, .rightUnitorInv X => .rightUnitorInv (S := S.both) X
  | _, _, .braid X Y => .braid (S := S.both) X Y

/-- Moving the daggers down keeps the diagram. -/
theorem Term.push_iso {X Y : Obj S.Ob} (f : Term S X Y) : f.push.diagram.Iso f.diagram := by
  induction f with
  | comp f g ihf ihg => exact Diagram.comp_congr ihf ihg
  | tensor f g ihf ihg => exact Diagram.tensor_congr ihf ihg
  | dagger f ih => exact f.push.dagger_iso.trans ih.mirror
  | _ => exact .refl _

/-- Moving the daggers down keeps the axioms. -/
theorem Follows.push {f g : Term S X Y} (h : Follows f g) : Symmetric.Follows f.push g.push := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | dagger _ ih => exact ih.dagger
  | id_comp => exact .id_comp ..
  | comp_id => exact .comp_id ..
  | comp_assoc => exact .comp_assoc ..
  | tensor_id => exact .tensor_id ..
  | tensor_comp => exact .tensor_comp ..
  | assoc_inv => exact .assoc_inv ..
  | inv_assoc => exact .inv_assoc ..
  | leftUnitor_inv => exact .leftUnitor_inv ..
  | inv_leftUnitor => exact .inv_leftUnitor ..
  | rightUnitor_inv => exact .rightUnitor_inv ..
  | inv_rightUnitor => exact .inv_rightUnitor ..
  | assoc_natural => exact .assoc_natural ..
  | leftUnitor_natural => exact .leftUnitor_natural ..
  | rightUnitor_natural => exact .rightUnitor_natural ..
  | pentagon => exact .pentagon ..
  | triangle => exact .triangle ..
  | braid_natural => exact .braid_natural ..
  | braid_braid => exact .braid_braid ..
  | hexagon => exact .hexagon ..
  | hexagon_inv => exact .hexagon_inv ..
  | dagger_dagger f => 
    exact Eq.subst (motive := fun t => Symmetric.Follows (S := S.both) t f.push)
      (Symmetric.Term.dagger_dagger (S := S) f.push).symm (.refl _)
  | _ => exact .refl _

/-- Soundness: when an equation follows from the axioms, its diagrams are isomorphic. -/
theorem Follows.iso {f g : Term S X Y} (h : Follows f g) : f.diagram.Iso g.diagram :=
  f.push_iso.symm.trans (h.push.iso.trans g.push_iso)

/-! ### Completeness -/

/-- A box or its dagger. -/
def Term.ofBox : ∀ b : S.both.Box, Term S (S.both.dom b) (S.both.cod b)
  | .inl b => .box b
  | .inr b => .dagger (.box b)

/-- A term over the boxes and their daggers, as a term with daggers. -/
def Term.ofBoth : {X Y : Obj S.Ob} → Symmetric.Term S.both X Y → Term S X Y
  | _, _, .comp f g => .comp (ofBoth f) (ofBoth g)
  | _, _, .tensor f g => .tensor (ofBoth f) (ofBoth g)
  | _, _, .box b => ofBox b
  | _, _, .id X => .id (S := S) X
  | _, _, .assoc X Y Z => .assoc (S := S) X Y Z
  | _, _, .assocInv X Y Z => .assocInv (S := S) X Y Z
  | _, _, .leftUnitor X => .leftUnitor (S := S) X
  | _, _, .leftUnitorInv X => .leftUnitorInv (S := S) X
  | _, _, .rightUnitor X => .rightUnitor (S := S) X
  | _, _, .rightUnitorInv X => .rightUnitorInv (S := S) X
  | _, _, .braid X Y => .braid (S := S) X Y

theorem follows_ofBoth {X Y : Obj S.both.Ob} {f g : Symmetric.Term S.both X Y}
    (h : Symmetric.Follows (S := S.both) f g) :
    Follows (S := S) (Term.ofBoth (S := S) f) (Term.ofBoth (S := S) g) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | id_comp => exact .id_comp ..
  | comp_id => exact .comp_id ..
  | comp_assoc => exact .comp_assoc ..
  | tensor_id => exact .tensor_id ..
  | tensor_comp => exact .tensor_comp ..
  | assoc_inv => exact .assoc_inv ..
  | inv_assoc => exact .inv_assoc ..
  | leftUnitor_inv => exact .leftUnitor_inv ..
  | inv_leftUnitor => exact .inv_leftUnitor ..
  | rightUnitor_inv => exact .rightUnitor_inv ..
  | inv_rightUnitor => exact .inv_rightUnitor ..
  | assoc_natural => exact .assoc_natural ..
  | leftUnitor_natural => exact .leftUnitor_natural ..
  | rightUnitor_natural => exact .rightUnitor_natural ..
  | pentagon => exact .pentagon ..
  | triangle => exact .triangle ..
  | braid_natural => exact .braid_natural ..
  | braid_braid => exact .braid_braid ..
  | hexagon => exact .hexagon ..
  | hexagon_inv => exact .hexagon_inv ..

/-- The dagger moves down to the boxes by the axioms. -/
theorem ofBoth_dagger {X Y : Obj S.both.Ob} (f : Symmetric.Term S.both X Y) :
    Follows (S := S) (.ofBoth (Symmetric.Term.dagger (S := S) f)) (.dagger (Term.ofBoth (S := S) f)) := by
  have flip {X Y} {f : Term S X Y} {g} (h : Follows (.dagger f) g) : Follows f (.dagger g) :=
    .trans (.symm (.dagger_dagger f)) (.dagger h)
  induction f with
  | comp f g ihf ihg => exact .trans (.comp ihg ihf) (.symm (.dagger_comp _ _))
  | tensor f g ihf ihg => exact .trans (.tensor ihf ihg) (.symm (.dagger_tensor _ _))
  | box b =>
    rcases b with b | b
    · exact .refl _
    · exact .symm (.dagger_dagger _)
  | id X => exact .symm (.dagger_id (S := S) X)
  | assoc X Y Z => exact .symm (.dagger_assoc (S := S) X Y Z)
  | assocInv X Y Z => exact flip (.dagger_assoc (S := S) X Y Z)
  | leftUnitor X => exact .symm (.dagger_leftUnitor (S := S) X)
  | leftUnitorInv X => exact flip (.dagger_leftUnitor (S := S) X)
  | rightUnitor X => exact .symm (.dagger_rightUnitor (S := S) X)
  | rightUnitorInv X => exact flip (.dagger_rightUnitor (S := S) X)
  | braid X Y => exact .symm (.dagger_braid (S := S) X Y)

/-- A term equals the one with its daggers moved down, by the axioms. -/
theorem ofBoth_push {X Y : Obj S.Ob} (f : Term S X Y) : Follows (.ofBoth f.push) f := by
  induction f with
  | comp f g ihf ihg => exact .comp ihf ihg
  | tensor f g ihf ihg => exact .tensor ihf ihg
  | dagger f ih => exact .trans (ofBoth_dagger _) (.dagger ih)
  | _ => exact .refl _

/-- **Coherence for dagger symmetric monoidal categories.** An equation follows from the axioms if
and only if the two diagrams are isomorphic. -/
theorem follows_iff_iso (f g : Term S X Y) : Follows f g ↔ f.diagram.Iso g.diagram := by
  refine ⟨Follows.iso, fun h => ?_⟩
  have e : Symmetric.Follows f.push g.push :=
    (Symmetric.follows_iff_iso _ _).2 (f.push_iso.trans (h.trans g.push_iso.symm))
  exact (ofBoth_push f).symm.trans ((follows_ofBoth e).trans (ofBoth_push g))

/-! ### The categories -/

section Eval

  variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
    [DaggerSymmetricCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

  /-- The morphism that a term names, given an object for each object variable and a
  morphism for each box. -/
  def Term.eval : {X Y : Obj S.Ob} → Term S X Y → (X.eval F ⟶ Y.eval F)
    | _, _, .id X => 𝟙 (X.eval F)
    | _, _, .comp f g => f.eval ≫ g.eval
    | _, _, .tensor f g => f.eval ⊗ₘ g.eval
    | _, _, .assoc X Y Z => (α_ (X.eval F) (Y.eval F) (Z.eval F)).hom
    | _, _, .assocInv X Y Z => (α_ (X.eval F) (Y.eval F) (Z.eval F)).inv
    | _, _, .leftUnitor X => (λ_ (X.eval F)).hom
    | _, _, .leftUnitorInv X => (λ_ (X.eval F)).inv
    | _, _, .rightUnitor X => (ρ_ (X.eval F)).hom
    | _, _, .rightUnitorInv X => (ρ_ (X.eval F)).inv
    | _, _, .braid X Y => (β_ (X.eval F) (Y.eval F)).hom
    | _, _, .box b => G b
    | _, _, .dagger f => Graphical.dagger f.eval

  theorem eval_push {X Y : Obj S.Ob} (f : Term S X Y) :
      Symmetric.Term.eval (S := S.both) F (evalBoth F G) f.push = f.eval F G := by
    induction f with
    | comp f g ihf ihg => exact congrArg₂ (· ≫ ·) ihf ihg
    | tensor f g ihf ihg => exact congrArg₂ (· ⊗ₘ ·) ihf ihg
    | dagger f ih => exact (Symmetric.eval_dagger F G f.push).trans (congrArg Graphical.dagger ih)
    | _ => rfl

  /-- An equation that follows from the axioms holds in every dagger symmetric monoidal category. -/
  theorem Follows.eval {f g : Term S X Y} (h : Follows f g) : f.eval F G = g.eval F G :=
    (eval_push F G f).symm.trans ((h.push.eval (S := S.both) F (evalBoth F G)).trans (eval_push F G g))

end Eval

end DisCoLean.Graphical.DaggerSymmetric
