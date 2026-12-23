import DisCoLean.Graphical.Biproduct.Dual
import DisCoLean.Graphical.Product.Coherence
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Coherence for biproduct categories

Theorem 6.3 of P. Selinger, *A survey of graphical languages for monoidal categories*
(arXiv:0908.3347): an equation between terms of biproduct categories follows from the
axioms if and only if it holds in the graphical language, up to isomorphism of diagrams,
the manipulations of its Table 8, and their duals.

* `Biproduct.Term S X Y`, the terms: those of finite product categories with a merge
  `X ⊗ X ⟶ X` and an initial map `I ⟶ X` for each object term;
* `Biproduct.Follows f g`, the equation `f = g` follows from the axioms of the survey;
* `Signature.merging`, the boxes with a dot that merges and one that starts a wire;
* `Biproduct.dual`, a term read backwards, where copy and merge, erase and start trade
  places;
* `Biproduct.Table`, the pictures of the manipulations: those of `Product.Table`, where a
  merge and a start count as boxes, and their duals;
* `Biproduct.follows_iff_moves`, Theorem 6.3.

Theorem 6.1 for the signature with merges says that copy and erase are natural for every
diagram, those with merges too. The other half is the dual of the same statement.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v u' v'

/-- The boxes read backwards. -/
def Signature.op (S : Signature.{u, v}) : Signature.{u, v} := ⟨S.Ob, S.Box, S.cod, S.dom⟩

/-- The boxes, a dot that merges two wires and a dot that starts a wire. -/
inductive Merging (S : Signature.{u, v}) : Type (max u v)
  | box (b : S.Box)
  | merge (a : S.Ob)
  | initial (a : S.Ob)

/-- The signature with a box that merges and one that starts a wire for each object variable. -/
def Signature.merging (S : Signature.{u, v}) : Signature.{u, max u v} where
  Ob := S.Ob
  Box := Merging S
  dom | .box b => S.dom b | .merge a => .tensor (.of a) (.of a) | .initial _ => .unit
  cod | .box b => S.cod b | .merge a => .of a | .initial a => .of a

/-- The signature with the four dots for each object variable. -/
abbrev Signature.bidotted (S : Signature.{u, v}) : Signature.{u, max u v} := S.merging.dotted

namespace Biproduct

/-- The morphism terms in the language of biproduct categories. -/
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
  | copy (X : Obj S.Ob) : Term S X (.tensor X X)
  | erase (X : Obj S.Ob) : Term S X .unit
  | merge (X : Obj S.Ob) : Term S (.tensor X X) X
  | initial (X : Obj S.Ob) : Term S .unit X

/-- A box or a dot. -/
def Term.ofBox {S : Signature.{u, v}} : ∀ b : S.bidotted.Box, Term S (S.bidotted.dom b) (S.bidotted.cod b)
  | .box (.box b) => .box b
  | .box (.merge a) => .merge (.of a)
  | .box (.initial a) => .initial (.of a)
  | .copy a => .copy (S := S) (.of a)
  | .erase a => .erase (S := S) (.of a)

/-- A term over the boxes and the dots, as a term with dots. -/
def Term.ofDotted {S : Signature.{u, v}} : {X Y : Obj S.bidotted.Ob} → Symmetric.Term S.bidotted X Y → Term S X Y
  | _, _, .comp f g => .comp (ofDotted f) (ofDotted g)
  | _, _, .tensor f g => .tensor (ofDotted f) (ofDotted g)
  | _, _, .box b => ofBox b
  | _, _, .id X => .id (S := S) X
  | _, _, .assoc X Y Z => .assoc (S := S) X Y Z
  | _, _, .assocInv X Y Z => .assocInv (S := S) X Y Z
  | _, _, .leftUnitor X => .leftUnitor (S := S) X
  | _, _, .leftUnitorInv X => .leftUnitorInv (S := S) X
  | _, _, .rightUnitor X => .rightUnitor (S := S) X
  | _, _, .rightUnitorInv X => .rightUnitorInv (S := S) X
  | _, _, .braid X Y => .braid (S := S) X Y

/-- The same swap, as a term with dots. -/
def Term.middle {S : Signature.{u, v}} (W X Y Z : Obj S.Ob) :
    Term S (.tensor (.tensor W X) (.tensor Y Z)) (.tensor (.tensor W Y) (.tensor X Z)) :=
  .ofDotted (Product.middle (S := S.bidotted) W X Y Z)

/-- The equation `f = g` follows from the axioms of biproduct categories. -/
inductive Follows {S : Signature.{u, v}} : {X Y : Obj S.Ob} → Term S X Y → Term S X Y → Prop
  -- equational reasoning
  | refl {X Y} (f : Term S X Y) : Follows f f
  | symm {X Y} {f g : Term S X Y} : Follows f g → Follows g f
  | trans {X Y} {f g h : Term S X Y} : Follows f g → Follows g h → Follows f h
  | comp {X Y Z} {f f' : Term S X Y} {g g' : Term S Y Z} :
      Follows f f' → Follows g g' → Follows (.comp f g) (.comp f' g')
  | tensor {X Y X' Y'} {f f' : Term S X Y} {g g' : Term S X' Y'} :
      Follows f f' → Follows g g' → Follows (.tensor f g) (.tensor f' g')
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
  -- copy and erase are natural
  | copy_natural {X Y} (f : Term S X Y) :
      Follows (.comp f (.copy Y)) (.comp (.copy X) (.tensor f f))
  | erase_natural {X Y} (f : Term S X Y) : Follows (.comp f (.erase Y)) (.erase X)
  -- commutative comonoids
  | copy_assoc (X) :
      Follows (.comp (.copy X) (.tensor (.id X) (.copy X)))
        (.comp (.copy X) (.comp (.tensor (.copy X) (.id X)) (.assoc X X X)))
  | copy_erase (X) : Follows (.comp (.copy X) (.tensor (.id X) (.erase X))) (.rightUnitorInv X)
  | erase_copy (X) : Follows (.comp (.copy X) (.tensor (.erase X) (.id X))) (.leftUnitorInv X)
  | copy_braid (X) : Follows (.comp (.copy X) (.braid X X)) (.copy X)
  -- copy and erase on composite objects
  | copy_unit : Follows (.copy .unit) (.leftUnitorInv .unit)
  | copy_tensor (X Y) :
      Follows (.copy (.tensor X Y)) (.comp (.tensor (.copy X) (.copy Y)) (.middle X X Y Y))
  | erase_unit : Follows (.erase .unit) (.id .unit)
  | erase_tensor (X Y) :
      Follows (.erase (.tensor X Y)) (.comp (.tensor (.erase X) (.erase Y)) (.leftUnitor .unit))
  -- merge and initial are natural
  | merge_natural {X Y} (f : Term S X Y) :
      Follows (.comp (.merge X) f) (.comp (.tensor f f) (.merge Y))
  | initial_natural {X Y} (f : Term S X Y) : Follows (.comp (.initial X) f) (.initial Y)
  -- commutative monoids
  | merge_assoc (X) :
      Follows (.comp (.tensor (.id X) (.merge X)) (.merge X))
        (.comp (.assocInv X X X) (.comp (.tensor (.merge X) (.id X)) (.merge X)))
  | merge_initial (X) : Follows (.comp (.tensor (.id X) (.initial X)) (.merge X)) (.rightUnitor X)
  | initial_merge (X) : Follows (.comp (.tensor (.initial X) (.id X)) (.merge X)) (.leftUnitor X)
  | braid_merge (X) : Follows (.comp (.braid X X) (.merge X)) (.merge X)
  -- merge and initial on composite objects
  | merge_unit : Follows (.merge .unit) (.leftUnitor .unit)
  | merge_tensor (X Y) :
      Follows (.merge (.tensor X Y)) (.comp (.middle X Y X Y) (.tensor (.merge X) (.merge Y)))
  | initial_unit : Follows (.initial .unit) (.id .unit)
  | initial_tensor (X Y) :
      Follows (.initial (.tensor X Y)) (.comp (.leftUnitorInv .unit) (.tensor (.initial X) (.initial Y)))

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-! ### The dual of a diagram with dots -/

/-- The dual of a box or of a dot. -/
def boxDual : ∀ b : S.bidotted.Box, Symmetric.Term S.op.bidotted (S.bidotted.cod b) (S.bidotted.dom b)
  | .box (.box b) => .box (S := S.op.bidotted) (.box (.box b))
  | .box (.merge a) => .box (S := S.op.bidotted) (.copy a)
  | .box (.initial a) => .box (S := S.op.bidotted) (.erase a)
  | .copy a => .box (S := S.op.bidotted) (.box (.merge a))
  | .erase a => .box (S := S.op.bidotted) (.box (.initial a))

/-- A term read backwards: copy and merge, erase and start trade places. -/
def dual {X Y : Obj S.bidotted.Ob} (f : Symmetric.Term S.bidotted X Y) :
    Symmetric.Term S.op.bidotted Y X := f.dual boxDual

theorem dual_dual {X Y : Obj S.bidotted.Ob} (f : Symmetric.Term S.bidotted X Y) :
    dual (S := S.op) (dual f) = f :=
  f.dual_dual boxDual (boxDual (S := S.op)) (by rintro ((_ | _ | _) | _ | _) <;> rfl)

/-- A dot that merges on each wire of an object term. -/
def mergeAll (X : Obj S.bidotted.Ob) : Symmetric.Term S.bidotted (.tensor X X) X :=
  dual (S := S.op) (Product.copyAll (S := S.op.merging) X)

/-- A dot that starts each wire of an object term. -/
def initialAll (X : Obj S.bidotted.Ob) : Symmetric.Term S.bidotted .unit X :=
  dual (S := S.op) (Product.eraseAll (S := S.op.merging) X)

/-! ### The diagram of a term -/

/-- The term with a dot on each wire that it copies, erases, merges or starts. -/
def Term.dotted : {X Y : Obj S.Ob} → Term S X Y → Symmetric.Term S.bidotted X Y
  | _, _, .comp f g => .comp f.dotted g.dotted
  | _, _, .tensor f g => .tensor f.dotted g.dotted
  | _, _, .box b => .box (S := S.bidotted) (.box (.box b))
  | _, _, .copy X => Product.copyAll (S := S.merging) X
  | _, _, .erase X => Product.eraseAll (S := S.merging) X
  | _, _, .id X => .id (S := S.bidotted) X
  | _, _, .assoc X Y Z => .assoc (S := S.bidotted) X Y Z
  | _, _, .assocInv X Y Z => .assocInv (S := S.bidotted) X Y Z
  | _, _, .leftUnitor X => .leftUnitor (S := S.bidotted) X
  | _, _, .leftUnitorInv X => .leftUnitorInv (S := S.bidotted) X
  | _, _, .rightUnitor X => .rightUnitor (S := S.bidotted) X
  | _, _, .rightUnitorInv X => .rightUnitorInv (S := S.bidotted) X
  | _, _, .braid X Y => .braid (S := S.bidotted) X Y
  | _, _, .merge X => mergeAll (S := S) X
  | _, _, .initial X => initialAll (S := S) X

/-- The diagram of a term. -/
def Term.diagram (f : Term S X Y) : Diagram S.bidotted X Y := f.dotted.diagram

/-- **The manipulations of diagrams**: those of finite product categories, over the boxes
and the dots that merge and start a wire, and their duals. -/
inductive Table : Pictures S.bidotted
  | copy {X Y : Obj S.bidotted.Ob} {l r : Symmetric.Term S.bidotted X Y}
      (h : Product.Table (S := S.merging) l r) : Table l r
  | merge {X Y : Obj S.bidotted.Ob} {l r : Symmetric.Term S.op.bidotted X Y}
      (h : Product.Table (S := S.op.merging) l r) : Table (dual (S := S.op) l) (dual (S := S.op) r)

/-! ### Soundness -/

theorem upto_copy {X Y : Obj S.bidotted.Ob} {f g : Symmetric.Term S.bidotted X Y}
    (h : Upto (Product.Table (S := S.merging)) f g) : Upto Table f g :=
  h.mono fun _ _ _ _ h => .move (.copy h)

theorem upto_merge {X Y : Obj S.bidotted.Ob} {f g : Symmetric.Term S.op.bidotted X Y}
    (h : Upto (Product.Table (S := S.op.merging)) f g) :
    Upto (Table (S := S)) (dual (S := S.op) f) (dual (S := S.op) g) :=
  h.dual (boxDual (S := S.op)) fun _ _ _ _ h => .move (.merge h)

/-- **Merge and start are natural for every diagram**, up to the manipulations. -/
theorem natural_upto {X Y : Obj S.bidotted.Ob} (f : Symmetric.Term S.bidotted X Y) :
    Upto Table (.comp (mergeAll X) f) (.comp (.tensor f f) (mergeAll Y)) ∧
    Upto Table (.comp (initialAll X) f) (initialAll Y) := by
  have h := Product.natural_upto (S := S.op.merging) (dual f)
  have h₁ : Upto Table (.comp (mergeAll X) (dual (S := S.op) (dual f)))
      (.comp (.tensor (dual (S := S.op) (dual f)) (dual (S := S.op) (dual f))) (mergeAll Y)) := upto_merge h.1
  have h₂ : Upto Table (.comp (initialAll X) (dual (S := S.op) (dual f))) (initialAll Y) := upto_merge h.2
  rw [dual_dual] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The dual of the swap of the middle two is such a swap. -/
theorem dual_middle (W X Y Z : Obj S.bidotted.Ob) : Symmetric.Follows
    (dual (S := S.op) (Product.middle (S := S.op.bidotted) W X Y Z)) (Product.middle (S := S.bidotted) W Y X Z) :=
  .trans (.comp_assoc ..) (.trans (.comp_assoc ..) (.comp_assoc ..))

/-- The axioms of biproduct categories hold up to the manipulations. -/
theorem Follows.upto {f g : Term S X Y} (h : Follows f g) : Upto Table f.dotted g.dotted := by
  induction h with
  | refl => exact .of (.refl _)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | id_comp => exact .of (.id_comp ..)
  | comp_id => exact .of (.comp_id ..)
  | comp_assoc => exact .of (.comp_assoc ..)
  | tensor_id => exact .of (.tensor_id ..)
  | tensor_comp => exact .of (.tensor_comp ..)
  | assoc_inv => exact .of (.assoc_inv ..)
  | inv_assoc => exact .of (.inv_assoc ..)
  | leftUnitor_inv => exact .of (.leftUnitor_inv ..)
  | inv_leftUnitor => exact .of (.inv_leftUnitor ..)
  | rightUnitor_inv => exact .of (.rightUnitor_inv ..)
  | inv_rightUnitor => exact .of (.inv_rightUnitor ..)
  | assoc_natural => exact .of (.assoc_natural ..)
  | leftUnitor_natural => exact .of (.leftUnitor_natural ..)
  | rightUnitor_natural => exact .of (.rightUnitor_natural ..)
  | pentagon => exact .of (.pentagon ..)
  | triangle => exact .of (.triangle ..)
  | braid_natural => exact .of (.braid_natural ..)
  | braid_braid => exact .of (.braid_braid ..)
  | hexagon => exact .of (.hexagon ..)
  | hexagon_inv => exact .of (.hexagon_inv ..)
  | copy_natural f => exact upto_copy ((Product.natural_upto (S := S.merging) f.dotted).1)
  | erase_natural f => exact upto_copy ((Product.natural_upto (S := S.merging) f.dotted).2)
  | copy_assoc X => exact upto_copy ((Product.comonoid_upto (S := S.merging) X).1)
  | copy_erase X => exact upto_copy ((Product.comonoid_upto (S := S.merging) X).2.1)
  | erase_copy X => exact upto_copy ((Product.comonoid_upto (S := S.merging) X).2.2.1)
  | copy_braid X => exact upto_copy ((Product.comonoid_upto (S := S.merging) X).2.2.2)
  -- `copyAll` and `eraseAll` unfold to the right sides
  | copy_unit => exact .of (.refl _)
  | copy_tensor => exact .of (.refl _)
  | erase_unit => exact .of (.refl _)
  | erase_tensor => exact .of (.refl _)
  | merge_natural f => exact (natural_upto f.dotted).1
  | initial_natural f => exact (natural_upto f.dotted).2
  | merge_assoc X =>
    exact .trans (upto_merge (Product.comonoid_upto (S := S.op.merging) X).1) (.of (.comp_assoc ..))
  | merge_initial X => exact upto_merge (Product.comonoid_upto (S := S.op.merging) X).2.1
  | initial_merge X => exact upto_merge (Product.comonoid_upto (S := S.op.merging) X).2.2.1
  | braid_merge X => exact upto_merge (Product.comonoid_upto (S := S.op.merging) X).2.2.2
  | merge_unit => exact .of (.refl _)
  | merge_tensor X Y => exact .of (.comp (dual_middle (S := S) X X Y Y) (.refl _))
  | initial_unit => exact .of (.refl _)
  | initial_tensor => exact .of (.refl _)

/-! ### Completeness -/

theorem ofDotted_copyAll : ∀ X : Obj S.bidotted.Ob, Follows (S := S) (.ofDotted (Product.copyAll (S := S.merging) X)) (.copy (S := S) X)
  | .of _ => .refl _
  | .unit => .symm .copy_unit
  | .tensor X Y => .trans (.comp (.tensor (ofDotted_copyAll X) (ofDotted_copyAll Y)) (.refl _))
      (.symm (.copy_tensor (S := S) X Y))

theorem ofDotted_eraseAll : ∀ X : Obj S.bidotted.Ob, Follows (S := S) (.ofDotted (Product.eraseAll (S := S.merging) X)) (.erase (S := S) X)
  | .of _ => .refl _
  | .unit => .symm .erase_unit
  | .tensor X Y => .trans (.comp (.tensor (ofDotted_eraseAll X) (ofDotted_eraseAll Y)) (.refl _))
      (.symm (.erase_tensor (S := S) X Y))

theorem ofDotted_follows {X Y : Obj S.bidotted.Ob} {f g : Symmetric.Term S.bidotted X Y}
    (h : Symmetric.Follows (S := S.bidotted) f g) :
    Follows (S := S) (Term.ofDotted (S := S) f) (Term.ofDotted (S := S) g) := by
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

theorem ofDotted_mergeAll : ∀ X : Obj S.bidotted.Ob, Follows (S := S) (.ofDotted (mergeAll X)) (.merge (S := S) X)
  | .of _ => .refl _
  | .unit => .symm .merge_unit
  | .tensor X Y => .trans (.comp (ofDotted_follows (dual_middle X X Y Y))
      (.tensor (ofDotted_mergeAll X) (ofDotted_mergeAll Y))) (.symm (.merge_tensor (S := S) X Y))

theorem ofDotted_initialAll : ∀ X : Obj S.bidotted.Ob,
    Follows (S := S) (.ofDotted (initialAll X)) (.initial (S := S) X)
  | .of _ => .refl _
  | .unit => .symm .initial_unit
  | .tensor X Y => .trans (.comp (.refl _) (.tensor (ofDotted_initialAll X) (ofDotted_initialAll Y)))
      (.symm (.initial_tensor (S := S) X Y))

/-- The manipulations of finite product categories follow from the axioms. -/
theorem ofDotted_copy {X Y : Obj S.bidotted.Ob} {f g : Symmetric.Term S.bidotted X Y}
    (h : Product.Table (S := S.merging) f g) :
    Follows (S := S) (Term.ofDotted (S := S) f) (Term.ofDotted (S := S) g) := by
  cases h with
  | assoc a => exact .copy_assoc (S := S) (.of a)
  | erase_right a => exact .copy_erase (S := S) (.of a)
  | erase_left a => exact .erase_copy (S := S) (.of a)
  | swap a => exact .copy_braid (S := S) (.of a)
  | copy b =>
    exact .trans (.comp (.refl _) (ofDotted_copyAll _)) (.trans (.copy_natural (.ofBox (.box b)))
      (.comp (.symm (ofDotted_copyAll _)) (.refl _)))
  | erase b =>
    exact .trans (.comp (.refl _) (ofDotted_eraseAll _)) (.trans (.erase_natural (.ofBox (.box b)))
      (.symm (ofDotted_eraseAll _)))

/-- So do their duals. -/
theorem ofDotted_merge {X Y : Obj S.op.bidotted.Ob} {f g : Symmetric.Term S.op.bidotted X Y}
    (h : Product.Table (S := S.op.merging) f g) :
    Follows (S := S) (Term.ofDotted (S := S) (dual (S := S.op) f)) (Term.ofDotted (S := S) (dual (S := S.op) g)) := by
  cases h with
  | assoc a => exact .trans (.merge_assoc (S := S) (.of a)) (.symm (.comp_assoc ..))
  | erase_right a => exact .merge_initial (S := S) (.of a)
  | erase_left a => exact .initial_merge (S := S) (.of a)
  | swap a => exact .braid_merge (S := S) (.of a)
  | copy b =>
    exact .trans (.comp (ofDotted_mergeAll (S := S) _) (.refl _)) (.trans
      (.merge_natural (.ofDotted (boxDual (S := S.op) (.box b))))
      (.comp (.refl _) (.symm (ofDotted_mergeAll (S := S) _))))
  | erase b =>
    exact .trans (.comp (ofDotted_initialAll (S := S) _) (.refl _)) (.trans
      (.initial_natural (.ofDotted (boxDual (S := S.op) (.box b))))
      (.symm (ofDotted_initialAll (S := S) _)))

theorem ofDotted_upto {X Y : Obj S.bidotted.Ob} {f g : Symmetric.Term S.bidotted X Y}
    (h : Upto Table f g) : Follows (S := S) (Term.ofDotted (S := S) f) (Term.ofDotted (S := S) g) := by
  induction h with
  | of h => exact ofDotted_follows h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | move h =>
    cases h with
    | copy h => exact ofDotted_copy h
    | merge h => exact ofDotted_merge h

theorem ofDotted_dotted {X Y : Obj S.Ob} (f : Term S X Y) : Follows (.ofDotted f.dotted) f := by
  induction f with
  | comp f g ihf ihg => exact .comp ihf ihg
  | tensor f g ihf ihg => exact .tensor ihf ihg
  | copy X => exact ofDotted_copyAll (S := S) X
  | erase X => exact ofDotted_eraseAll (S := S) X
  | merge X => exact ofDotted_mergeAll (S := S) X
  | initial X => exact ofDotted_initialAll (S := S) X
  | id | assoc | assocInv | leftUnitor | leftUnitorInv | rightUnitor | rightUnitorInv | braid | box =>
    exact .refl _

/-- **Coherence for biproduct categories** (Theorem 6.3). An equation follows from
the axioms if and only if its two diagrams are equal up to isomorphism and the
manipulations. -/
theorem follows_iff_moves (f g : Term S X Y) : Follows f g ↔ Moves Table f.diagram g.diagram :=
  ⟨fun h => h.upto.moves, fun h => (ofDotted_dotted f).symm.trans
    ((ofDotted_upto ((upto_iff_moves _ _).2 h)).trans (ofDotted_dotted g))⟩

/-! ### The categories -/

/-- A category where parallel morphisms add up: with finite products, it has biproducts,
and every category with biproducts is one, where `f + g` is `Δ ≫ (f ⊕ g) ≫ ∇`. -/
class Semiadditive (D : Type u') [Category.{v'} D] where
  add : ∀ A B : D, AddCommMonoid (A ⟶ B)
  add_comp {A B C : D} (f g : A ⟶ B) (h : B ⟶ C) : (f + g) ≫ h = f ≫ h + g ≫ h
  comp_add {A B C : D} (f : A ⟶ B) (g h : B ⟶ C) : f ≫ (g + h) = f ≫ g + f ≫ h
  zero_comp {A B C : D} (h : B ⟶ C) : (0 : A ⟶ B) ≫ h = 0
  comp_zero {A B C : D} (f : A ⟶ B) : f ≫ (0 : B ⟶ C) = 0

attribute [instance_reducible, instance] Semiadditive.add

instance {D : Type u'} [Category.{v'} D] [Preadditive D] : Semiadditive D where
  add _ _ := inferInstance
  add_comp := Preadditive.add_comp _ _ _
  comp_add := Preadditive.comp_add _ _ _
  zero_comp := fun _ => Limits.zero_comp
  comp_zero := fun _ => Limits.comp_zero

section Eval

  open CartesianMonoidalCategory

  variable {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
    [Semiadditive D]
    (F : S.Ob → D) (G : ∀ b, (S.dom b).eval F ⟶ (S.cod b).eval F)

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
    | _, _, .copy X => lift (𝟙 (X.eval F)) (𝟙 (X.eval F))
    | _, _, .erase X => toUnit (X.eval F)
    | _, _, .merge X => fst (X.eval F) (X.eval F) + snd (X.eval F) (X.eval F)
    | _, _, .initial X => (0 : 𝟙_ D ⟶ X.eval F)

  /-- An equation that follows from the axioms holds in every category with biproducts. -/
  theorem Follows.eval {f g : Term S X Y} (h : Follows f g) : f.eval F G = g.eval F G := by
    have h₀ {A B : D} (f : A ⟶ B) : f ≫ lift (𝟙 B) (𝟙 B) = lift (𝟙 A) (𝟙 A) ≫ (f ⊗ₘ f) := by simp
    have h₁ (A : D) : lift (𝟙 A) (𝟙 A) ≫ (𝟙 A ⊗ₘ lift (𝟙 A) (𝟙 A)) =
        lift (𝟙 A) (𝟙 A) ≫ (lift (𝟙 A) (𝟙 A) ⊗ₘ 𝟙 A) ≫ (α_ A A A).hom := by ext <;> simp
    have h₂ (A : D) : lift (𝟙 A) (𝟙 A) ≫ (𝟙 A ⊗ₘ toUnit A) = (ρ_ A).inv := by ext; simp
    have h₃ (A : D) : lift (𝟙 A) (𝟙 A) ≫ (toUnit A ⊗ₘ 𝟙 A) = (λ_ A).inv := by ext; simp
    have h₄ (A : D) : lift (𝟙 A) (𝟙 A) ≫ (β_ A A).hom = lift (𝟙 A) (𝟙 A) := by ext <;> simp
    have h₅ : lift (𝟙 (𝟙_ D)) (𝟙 (𝟙_ D)) = (λ_ (𝟙_ D)).inv := by ext
    have h₆ (A B : D) : lift (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) = (lift (𝟙 A) (𝟙 A) ⊗ₘ lift (𝟙 B) (𝟙 B)) ≫
        (α_ A A (B ⊗ B)).hom ≫ (𝟙 A ⊗ₘ (α_ A B B).inv) ≫ (𝟙 A ⊗ₘ ((β_ A B).hom ⊗ₘ 𝟙 B)) ≫
          (𝟙 A ⊗ₘ (α_ B A B).hom) ≫ (α_ A B (A ⊗ B)).inv := by ext <;> simp
    have k₀ {A B : D} (f : A ⟶ B) : (fst A A + snd A A) ≫ f = (f ⊗ₘ f) ≫ (fst B B + snd B B) := by
      simp [Semiadditive.add_comp, Semiadditive.comp_add]
    have k₁ (A : D) : (𝟙 A ⊗ₘ (fst A A + snd A A)) ≫ (fst A A + snd A A) =
        (α_ A A A).inv ≫ ((fst A A + snd A A) ⊗ₘ 𝟙 A) ≫ (fst A A + snd A A) := by
      simp [Semiadditive.comp_add, add_assoc]
    have k₂ (A : D) : (𝟙 A ⊗ₘ (0 : 𝟙_ D ⟶ A)) ≫ (fst A A + snd A A) = (ρ_ A).hom := by
      simp [Semiadditive.comp_add, Semiadditive.comp_zero, rightUnitor_hom]
    have k₃ (A : D) : ((0 : 𝟙_ D ⟶ A) ⊗ₘ 𝟙 A) ≫ (fst A A + snd A A) = (λ_ A).hom := by
      simp [Semiadditive.comp_add, Semiadditive.comp_zero, leftUnitor_hom]
    have k₄ (A : D) : (β_ A A).hom ≫ (fst A A + snd A A) = fst A A + snd A A := by
      simp [Semiadditive.comp_add, add_comm]
    have k₅ (A B : D) : fst (A ⊗ B) (A ⊗ B) + snd (A ⊗ B) (A ⊗ B) = ((α_ A B (A ⊗ B)).hom ≫
        (𝟙 A ⊗ₘ (α_ B A B).inv) ≫ (𝟙 A ⊗ₘ ((β_ B A).hom ⊗ₘ 𝟙 B)) ≫ (𝟙 A ⊗ₘ (α_ A B B).hom) ≫
          (α_ A A (B ⊗ B)).inv) ≫ ((fst A A + snd A A) ⊗ₘ (fst B B + snd B B)) := by
      ext <;> simp [Semiadditive.add_comp, Semiadditive.comp_add]
    have k₆ (A B : D) : (0 : 𝟙_ D ⟶ A ⊗ B) = (λ_ (𝟙_ D)).inv ≫ ((0 : 𝟙_ D ⟶ A) ⊗ₘ (0 : 𝟙_ D ⟶ B)) := by
      ext <;> simp [Semiadditive.zero_comp, Semiadditive.comp_zero]
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
    | tensor _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
    | id_comp => exact Category.id_comp _
    | comp_id => exact Category.comp_id _
    | comp_assoc => exact Category.assoc _ _ _
    | tensor_id => exact id_tensorHom_id _ _
    | tensor_comp => exact tensorHom_comp_tensorHom _ _ _ _
    | assoc_inv => exact Iso.hom_inv_id _
    | inv_assoc => exact Iso.inv_hom_id _
    | leftUnitor_inv => exact Iso.hom_inv_id _
    | inv_leftUnitor => exact Iso.inv_hom_id _
    | rightUnitor_inv => exact Iso.hom_inv_id _
    | inv_rightUnitor => exact Iso.inv_hom_id _
    | assoc_natural => exact associator_naturality _ _ _
    | leftUnitor_natural => exact (congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
    | rightUnitor_natural => exact (congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
    | pentagon =>
      exact (congrArg₂ (fun a b => a ≫ _ ≫ b) (tensorHom_id _ _) (id_tensorHom _ _)).trans (MonoidalCategory.pentagon _ _ _ _)
    | triangle =>
      exact (congrArg (_ ≫ ·) (id_tensorHom _ _)).trans ((MonoidalCategory.triangle _ _).trans (tensorHom_id _ _).symm)
    | braid_natural => exact BraidedCategory.braiding_naturality _ _
    | braid_braid => exact SymmetricCategory.symmetry _ _
    | hexagon =>
      exact (BraidedCategory.hexagon_forward _ _ _).trans
        (congrArg₂ (fun a b => a ≫ _ ≫ b) (tensorHom_id _ _) (id_tensorHom _ _)).symm
    | hexagon_inv =>
      exact (BraidedCategory.hexagon_reverse _ _ _).trans
        (congrArg₂ (fun a b => a ≫ _ ≫ b) (id_tensorHom _ _) (tensorHom_id _ _)).symm
    | copy_natural f => exact h₀ _
    | erase_natural => exact toUnit_unique _ _
    | copy_assoc X => exact h₁ _
    | copy_erase X => exact h₂ _
    | erase_copy X => exact h₃ _
    | copy_braid X => exact h₄ _
    | copy_unit => exact h₅
    | copy_tensor X Y => exact h₆ _ _
    | erase_unit => exact toUnit_unique _ _
    | erase_tensor => exact toUnit_unique _ _
    | merge_natural => exact k₀ _
    | initial_natural => exact Semiadditive.zero_comp _
    | merge_assoc => exact k₁ _
    | merge_initial => exact k₂ _
    | initial_merge => exact k₃ _
    | braid_merge => exact k₄ _
    | merge_unit => exact toUnit_unique _ _
    | merge_tensor => exact k₅ _ _
    | initial_unit => exact toUnit_unique _ _
    | initial_tensor => exact k₆ _ _

end Eval

end Biproduct

end DisCoLean.Graphical
