import DisCoLean.Graphical.Compact.Coherence
import DisCoLean.Graphical.Dagger.Category

/-!
# Coherence for dagger compact closed categories

Coherence for dagger compact closed categories, which P. Selinger, *A survey of graphical
languages for monoidal categories* (arXiv:0908.3347), Section 7.4, states with no number:
an equation follows from the axioms if and only if the diagrams of its two sides are
isomorphic, where the dagger of a diagram is its mirror image (`dagger_iso`).

The proof is the method of `DisCoLean.Graphical.Dagger.Traced`, applied to Theorem 4.33. The dagger of
the counit is the unit up to a symmetry, so it moves down to a term with no dagger.
-/

namespace DisCoLean.Graphical.Compact

open CategoryTheory MonoidalCategory

universe u v u' v'

/-! ### The dagger of a term -/

/-- The boxes of a signature and their daggers, `.inl b` for `b` and `.inr b` for `b†`. -/
def Signature.both (S : Signature.{u, v}) : Signature.{u, v} where
  Ob := S.Ob
  Box := S.Box ⊕ S.Box
  dom := Sum.elim S.dom S.cod
  cod := Sum.elim S.cod S.dom

/-- The wires of a box of a compact closed category that go forwards and those that go
backwards are swapped in its dagger, as its input and output are. -/
instance (S : Signature.{u, v}) : S.both.flat.Flip where
  flip := Sum.swap (α := S.Box) (β := S.Box)
  dom_flip := by rintro (_ | _) <;> rfl
  cod_flip := by rintro (_ | _) <;> rfl

variable {S : Signature.{u, v}}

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
  | _, _, .unit X => .comp (.braid (.dual X) X) (.counit X)
  | _, _, .counit X => .comp (.unit X) (.braid (.dual X) X)
  | _, _, .box b => .boxDagger b

section Flat

  open TwoWay TwoWay.Hom

  /-- The dagger of a swap of the last two of three object terms. -/
  abbrev unswapLast {S : Graphical.Signature.{u, v}} (X Y Z : Graphical.Obj S.Ob) :
      Graphical.Term S (.tensor (.tensor X Z) Y) (.tensor (.tensor X Y) Z) :=
    .comp (.comp (.assoc X Z Y) (.tensor (.id X) (.braid Z Y))) (.assocInv X Y Z)

  /-- The dagger of a swap of the middle two of four object terms. -/
  abbrev unswapMiddle {S : Graphical.Signature.{u, v}} (W X Y Z : Graphical.Obj S.Ob) :
      Graphical.Term S (.tensor (.tensor W Y) (.tensor X Z)) (.tensor (.tensor W X) (.tensor Y Z)) :=
    .comp (.comp (.assocInv (.tensor W Y) X Z) (.tensor (unswapLast W X Y) (.id Z)))
      (.assoc (.tensor W X) Y Z)

  /-- The dagger of a composition of two-way terms, given the daggers of its two parts. -/
  abbrev uncomp {S : Graphical.Signature.{u, v}} {X Y Z : TwoWay S.Ob} (f : TwoWay.Hom S Y X)
      (g : TwoWay.Hom S Z Y) : TwoWay.Hom S Z X :=
    Graphical.Term.trace Y.2 (Graphical.Term.comp (Graphical.Term.comp (Graphical.Term.comp
      (Graphical.Term.comp (unswapLast Z.1 Y.2 X.2) (Graphical.Term.tensor g (.id X.2)))
      (unswapLast Y.1 X.2 Z.2)) (Graphical.Term.tensor f (.id Z.2))) (unswapLast X.1 Z.2 Y.2))

  /-- The dagger of a tensor of two-way terms, given the daggers of its two parts. -/
  abbrev untensor {S : Graphical.Signature.{u, v}} {X Y X' Y' : TwoWay S.Ob} (f : TwoWay.Hom S Y X)
      (g : TwoWay.Hom S Y' X') : TwoWay.Hom S (Y.tensor Y') (X.tensor X') :=
    Graphical.Term.comp (Graphical.Term.comp (unswapMiddle Y.1 X.2 Y'.1 X'.2)
      (Graphical.Term.tensor f g)) (unswapMiddle X.1 X'.1 Y.2 Y'.2)

  /-- The dagger of the unit of two-way terms. -/
  abbrev ununit (S : Graphical.Signature.{u, v}) (X : TwoWay S.Ob) :
      TwoWay.Hom S (X.dual.tensor X) TwoWay.unit :=
    Graphical.Term.comp (Graphical.Term.comp (Graphical.Term.rightUnitor (.tensor X.2 X.1))
      (Graphical.Term.braid X.2 X.1)) (Graphical.Term.leftUnitorInv (.tensor X.1 X.2))

  /-- The dagger of the counit of two-way terms. -/
  abbrev uncounit (S : Graphical.Signature.{u, v}) (X : TwoWay S.Ob) :
      TwoWay.Hom S TwoWay.unit (X.tensor X.dual) :=
    Graphical.Term.comp (Graphical.Term.comp (Graphical.Term.leftUnitor (.tensor X.2 X.1))
      (Graphical.Term.braid X.2 X.1)) (Graphical.Term.rightUnitorInv (.tensor X.1 X.2))

  /-- **The dagger of the translation is the translation of the dagger.** -/
  theorem flat_dagger {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
      Graphical.Follows (S := S.both.flat) f.dagger.flat (Graphical.Term.dagger f.flat) := by
    induction f with
    | @comp X Y Z f g ihf ihg =>
      let b := Hom.box [(1, 0), (2, 1)]
      have e := Graphical.TwoWay.eval_eq (S := S.both.flat) [X.flat, Y.flat, Z.flat] [(1, 0), (2, 1)]
        (fun | 0 => Graphical.Term.dagger f.flat | 1 => Graphical.Term.dagger g.flat)
        (comp (b 1) (b 0)) (uncomp (b 0) (b 1)) (by decide +kernel)
      exact .trans (comp_congr ihg ihf) (Graphical.Free.of_eq.1 e)
    | @tensor X Y X' Y' f g ihf ihg =>
      let b := Hom.box [(1, 0), (3, 2)]
      have e := Graphical.TwoWay.eval_eq (S := S.both.flat) [X.flat, Y.flat, X'.flat, Y'.flat]
        [(1, 0), (3, 2)]
        (fun | 0 => Graphical.Term.dagger f.flat | 1 => Graphical.Term.dagger g.flat)
        (tensor (b 0) (b 1)) (untensor (b 0) (b 1)) (by decide +kernel)
      exact .trans (tensor_congr ihf ihg) (Graphical.Free.of_eq.1 e)
    | unit X =>
      exact Graphical.Free.of_eq.1 (Graphical.TwoWay.eval_eq (S := S.both.flat) [X.flat] []
        (fun b => b.elim0) (comp (.braid (arrows []) (var 0).dual (var 0)) (.counit (arrows []) (var 0)))
        (ununit (arrows []) (var 0)) (by decide +kernel))
    | counit X =>
      exact Graphical.Free.of_eq.1 (Graphical.TwoWay.eval_eq (S := S.both.flat) [X.flat] []
        (fun b => b.elim0) (comp (.unit (arrows []) (var 0)) (.braid (arrows []) (var 0).dual (var 0)))
        (uncounit (arrows []) (var 0)) (by decide +kernel))
    | box b => rcases b with _ | _ <;> exact .refl _
    | _ => exact .refl _

end Flat

/-- The diagram of the dagger of a term is the mirror image of its diagram. -/
theorem Term.dagger_iso {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
    Graphical.Diagram.Iso f.dagger.diagram (Graphical.Diagram.mirror f.diagram) :=
  (flat_dagger f).iso.trans (Graphical.Term.dagger_iso f.flat)

/-- When an equation follows from the axioms, so does its dagger. -/
theorem Follows.dagger {X Y : Obj S.both.Ob} {f g : Term S.both X Y} (h : Follows f g) :
    Follows f.dagger g.dagger :=
  (follows_iff_iso _ _).2 (f.dagger_iso.trans (h.iso.mirror.trans g.dagger_iso.symm))

/-- The dagger of the dagger of a term is the term, by the axioms. -/
theorem follows_dagger_dagger {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
    Follows f.dagger.dagger f := by
  induction f with
  | comp f g ihf ihg => exact .comp ihf ihg
  | tensor f g ihf ihg => exact .tensor ihf ihg
  | unit X =>
    exact .trans (.comp_assoc _ _ _) (.trans (.comp (.refl _) (.braid_braid _ _)) (.comp_id _))
  | counit X =>
    exact .trans (.symm (.comp_assoc _ _ _)) (.trans (.comp (.braid_braid _ _) (.refl _)) (.id_comp _))
  | box b => rcases b with _ | _ <;> exact .refl _
  | _ => exact .refl _

/-- A dagger compact closed category: a dagger symmetric monoidal category with duals,
where the dagger of a counit is the unit up to the symmetry. -/
class DaggerCompactCategory (D : Type u') [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] [LeftRigidCategory D] extends DaggerSymmetricCategory D where
  dagger_evaluation (X : D) : Graphical.dagger (ε_ (ᘁX) X) ≫ (β_ X (ᘁX)).hom = η_ (ᘁX) X

section Eval

  variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
    [LeftRigidCategory D] [DaggerCompactCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

  /-- The boxes and their daggers, given a morphism for each box. -/
  def evalBoth : ∀ b : S.both.Box, (S.both.dom b).eval (D := D) F ⟶ (S.both.cod b).eval (D := D) F
    | .inl b => G b
    | .inr b => Graphical.dagger (G b)

  /-- The dagger of a term with no dagger but on its boxes names the dagger. -/
  theorem eval_dagger {X Y : Obj S.both.Ob} (f : Term S.both X Y) :
      f.dagger.eval (S := S.both) F (evalBoth F G) =
        Graphical.dagger (f.eval (S := S.both) F (evalBoth F G)) := by
    have hβ (X Y : D) : Graphical.dagger (β_ X Y).hom = (β_ Y X).hom :=
      (DaggerSymmetricCategory.dagger_braiding _ _).trans
        (SymmetricCategory.braiding_swap_eq_inv_braiding _ _).symm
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
    | braid X Y => exact (hβ _ _).symm
    | unit X =>
      let A : D := X.eval F
      have h : Graphical.dagger (η_ (ᘁA) A) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A := by
        rw [← DaggerCompactCategory.dagger_evaluation, DaggerCategory.dagger_comp, hβ,
          DaggerCategory.dagger_dagger]
      exact h.symm
    | counit X =>
      let A : D := X.eval F
      have h : η_ (ᘁA) A ≫ (β_ (ᘁA) A).hom = Graphical.dagger (ε_ (ᘁA) A) := by
        rw [← DaggerCompactCategory.dagger_evaluation, Category.assoc, SymmetricCategory.symmetry,
          Category.comp_id]
      exact h

end Eval

end DisCoLean.Graphical.Compact

namespace DisCoLean.Graphical.DaggerCompact

open CategoryTheory MonoidalCategory

universe u v u' v'

/-- The morphism terms in the language of dagger compact closed categories. -/
inductive Term (S : Compact.Signature.{u, v}) : Compact.Obj S.Ob → Compact.Obj S.Ob → Type (max u v)
  | id (X : Compact.Obj S.Ob) : Term S X X
  | comp {X Y Z : Compact.Obj S.Ob} (f : Term S X Y) (g : Term S Y Z) : Term S X Z
  | tensor {X Y X' Y' : Compact.Obj S.Ob} (f : Term S X Y) (g : Term S X' Y') :
      Term S (.tensor X X') (.tensor Y Y')
  | assoc (X Y Z : Compact.Obj S.Ob) : Term S (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | assocInv (X Y Z : Compact.Obj S.Ob) : Term S (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
  | leftUnitor (X : Compact.Obj S.Ob) : Term S (.tensor .unit X) X
  | leftUnitorInv (X : Compact.Obj S.Ob) : Term S X (.tensor .unit X)
  | rightUnitor (X : Compact.Obj S.Ob) : Term S (.tensor X .unit) X
  | rightUnitorInv (X : Compact.Obj S.Ob) : Term S X (.tensor X .unit)
  | braid (X Y : Compact.Obj S.Ob) : Term S (.tensor X Y) (.tensor Y X)
  | unit (X : Compact.Obj S.Ob) : Term S .unit (.tensor (.dual X) X)
  | counit (X : Compact.Obj S.Ob) : Term S (.tensor X (.dual X)) .unit
  | box (b : S.Box) : Term S (S.dom b) (S.cod b)
  | dagger {X Y : Compact.Obj S.Ob} (f : Term S X Y) : Term S Y X

/-- The equation `f = g` follows from the axioms of dagger compact closed categories. -/
inductive Follows {S : Compact.Signature.{u, v}} : {X Y : Compact.Obj S.Ob} → Term S X Y → Term S X Y → Prop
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
  -- symmetric monoidal categories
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
  -- duals
  | unit_counit (X) :
      Follows (.comp (.tensor (.id X) (.unit X))
          (.comp (.assocInv X (.dual X) X) (.tensor (.counit X) (.id X))))
        (.comp (.rightUnitor X) (.leftUnitorInv X))
  | counit_unit (X) :
      Follows (.comp (.tensor (.unit X) (.id (.dual X)))
          (.comp (.assoc (.dual X) X (.dual X)) (.tensor (.id (.dual X)) (.counit X))))
        (.comp (.leftUnitor (.dual X)) (.rightUnitorInv (.dual X)))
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
  | dagger_counit (X) :
      Follows (.comp (.dagger (.counit X)) (.braid X (.dual X))) (.unit X)

variable {S : Compact.Signature.{u, v}} {X Y : Compact.Obj S.Ob}

/-! ### The diagram of a term -/

/-- The term with its daggers moved down to the boxes. -/
def Term.push : {X Y : Compact.Obj S.Ob} → Term S X Y → Compact.Term S.both X Y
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
  | _, _, .unit X => .unit (S := S.both) X
  | _, _, .counit X => .counit (S := S.both) X

/-- The diagram of a term, over the boxes and their daggers. -/
def Term.diagram (f : Term S X Y) : Compact.Diagram S.both X Y := f.push.diagram

/-- The dagger of a diagram is its mirror image. -/
theorem Term.dagger_iso (f : Term S X Y) :
    Graphical.Diagram.Iso f.dagger.diagram (Graphical.Diagram.mirror f.diagram) := f.push.dagger_iso

/-- Moving the daggers down keeps the axioms. -/
theorem Follows.push {f g : Term S X Y} (h : Follows f g) :
    Compact.Follows (S := S.both) f.push g.push := by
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
  | unit_counit => exact .unit_counit ..
  | counit_unit => exact .counit_unit ..
  | dagger_dagger f => exact Compact.follows_dagger_dagger (S := S) f.push
  | dagger_counit X =>
    exact .trans (.comp_assoc _ _ _) (.trans (.comp (.refl _) (.braid_braid _ _)) (.comp_id _))
  | _ => exact .refl _

/-- Soundness: when an equation follows from the axioms, its diagrams are isomorphic. -/
theorem Follows.iso {f g : Term S X Y} (h : Follows f g) :
    Graphical.Diagram.Iso f.diagram g.diagram := h.push.iso

/-! ### Completeness -/

/-- A box or its dagger. -/
def Term.ofBox : ∀ b : S.both.Box, Term S (S.both.dom b) (S.both.cod b)
  | .inl b => .box b
  | .inr b => .dagger (.box b)

/-- A term over the boxes and their daggers, as a term with daggers. -/
def Term.ofBoth : {X Y : Compact.Obj S.Ob} → Compact.Term S.both X Y → Term S X Y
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
  | _, _, .unit X => .unit (S := S) X
  | _, _, .counit X => .counit (S := S) X

theorem follows_ofBoth {X Y : Compact.Obj S.both.Ob} {f g : Compact.Term S.both X Y}
    (h : Compact.Follows (S := S.both) f g) :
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
  | unit_counit => exact .unit_counit ..
  | counit_unit => exact .counit_unit ..

/-- The dagger moves down to the boxes by the axioms. -/
theorem ofBoth_dagger {X Y : Compact.Obj S.both.Ob} (f : Compact.Term S.both X Y) :
    Follows (S := S) (.ofBoth (Compact.Term.dagger (S := S) f)) (.dagger (Term.ofBoth (S := S) f)) := by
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
  | unit X =>
    have h : Follows (S := S) (.dagger (.unit (S := S) X))
        (.comp (.braid (S := S) (.dual X) X) (.counit (S := S) X)) :=
      .trans (.dagger (.symm (.dagger_counit (S := S) X))) (.trans (.dagger_comp _ _)
        (.comp (.dagger_braid _ _) (.dagger_dagger _)))
    exact .symm h
  | counit X =>
    have h : Follows (S := S) (.comp (.unit (S := S) X) (.braid (S := S) (.dual X) X))
        (.dagger (.counit (S := S) X)) :=
      .trans (.comp (.symm (.dagger_counit (S := S) X)) (.refl _)) (.trans (.comp_assoc _ _ _)
        (.trans (.comp (.refl _) (.braid_braid _ _)) (.comp_id _)))
    exact h

/-- A term equals the one with its daggers moved down, by the axioms. -/
theorem ofBoth_push {X Y : Compact.Obj S.Ob} (f : Term S X Y) : Follows (.ofBoth f.push) f := by
  induction f with
  | comp f g ihf ihg => exact .comp ihf ihg
  | tensor f g ihf ihg => exact .tensor ihf ihg
  | dagger f ih => exact .trans (ofBoth_dagger _) (.dagger ih)
  | _ => exact .refl _

/-- **Coherence for dagger compact closed categories.** An equation follows from the
axioms if and only if the two diagrams are isomorphic. -/
theorem follows_iff_iso (f g : Term S X Y) :
    Follows f g ↔ Graphical.Diagram.Iso f.diagram g.diagram :=
  ⟨Follows.iso, fun h => (ofBoth_push f).symm.trans
    ((follows_ofBoth ((Compact.follows_iff_iso _ _).2 h)).trans (ofBoth_push g))⟩

/-! ### The categories -/

section Eval

  variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
    [LeftRigidCategory D]
    [Compact.DaggerCompactCategory D] (F : S.Ob → D)
    (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

  /-- The morphism that a term names, given an object for each object variable and a
  morphism for each box. -/
  def Term.eval : {X Y : Compact.Obj S.Ob} → Term S X Y → (X.eval F ⟶ Y.eval F)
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
    | _, _, .unit X => η_ (ᘁ(X.eval F)) (X.eval F)
    | _, _, .counit X => ε_ (ᘁ(X.eval F)) (X.eval F)
    | _, _, .box b => G b
    | _, _, .dagger f => Graphical.dagger f.eval

  theorem eval_push {X Y : Compact.Obj S.Ob} (f : Term S X Y) :
      Compact.Term.eval (S := S.both) F (Compact.evalBoth F G) f.push = f.eval F G := by
    induction f with
    | comp f g ihf ihg => exact congrArg₂ (· ≫ ·) ihf ihg
    | tensor f g ihf ihg => exact congrArg₂ (· ⊗ₘ ·) ihf ihg
    | dagger f ih => exact (Compact.eval_dagger F G f.push).trans (congrArg Graphical.dagger ih)
    | _ => rfl

  /-- An equation that follows from the axioms holds in every dagger compact closed category. -/
  theorem Follows.eval {f g : Term S X Y} (h : Follows f g) : f.eval F G = g.eval F G :=
    (eval_push F G f).symm.trans
      ((h.push.eval (S := S.both) F (Compact.evalBoth F G)).trans (eval_push F G g))

end Eval

end DisCoLean.Graphical.DaggerCompact
