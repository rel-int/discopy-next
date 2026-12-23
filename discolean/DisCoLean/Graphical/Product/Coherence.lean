import DisCoLean.Graphical.Product.Comonoid
import DisCoLean.Graphical.Product.Moves
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Coherence for finite product categories

Theorem 6.1 of P. Selinger, *A survey of graphical languages for monoidal categories*
(arXiv:0908.3347): an equation between terms of finite product categories follows from the
axioms if and only if it holds in the graphical language, up to isomorphism of diagrams
and the manipulations of its Table 8: the axioms of commutative comonoids, and
that copy and erase are natural.

* `Product.Term S X Y`, the terms: those of symmetric monoidal categories with a copy
  `X ⟶ X ⊗ X` and an erase `X ⟶ I` for each object term;
* `Product.Follows f g`, the equation `f = g` follows from the axioms of the survey;
* `Signature.dotted`, the boxes with a dot that copies and one that erases for each object
  variable, over which the diagrams are drawn: a copy of a composite object is a dot on
  each of its wires (`Product.copyAll`);
* `Product.Table`, the pictures of the manipulations, only on variables;
* `Product.follows_iff_moves`, Theorem 6.1.

It is a consequence of Theorem 3.12. What the pictures say of a variable has to be
proved of a composite object, and naturality of a box of every term: this is
`Product.comon` and `Product.isComonHom`.
-/

namespace DisCoLean.Graphical

open CategoryTheory MonoidalCategory

universe u v u' v'

/-- The boxes of a diagram with dots. -/
inductive Dotted (S : Signature.{u, v}) : Type (max u v)
  | box (b : S.Box)
  | copy (a : S.Ob)
  | erase (a : S.Ob)

/-- The signature with a box that copies and one that erases for each object variable. -/
def Signature.dotted (S : Signature.{u, v}) : Signature.{u, max u v} where
  Ob := S.Ob
  Box := Dotted S
  dom | .box b => S.dom b | .copy a => .of a | .erase a => .of a
  cod | .box b => S.cod b | .copy a => .tensor (.of a) (.of a) | .erase _ => .unit

/-- The object term of a variable, as one of the signature with dots. -/
abbrev Signature.wire (S : Signature.{u, v}) (a : S.Ob) : Obj S.dotted.Ob := .of a

namespace Product

/-- The morphism terms in the language of finite product categories. -/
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

/-- The swap of the middle two of four object terms. -/
def middle {S : Signature.{u, v}} (W X Y Z : Obj S.Ob) : Symmetric.Term S
    (.tensor (.tensor W X) (.tensor Y Z)) (.tensor (.tensor W Y) (.tensor X Z)) :=
  .comp (.assoc W X (.tensor Y Z)) (.comp (.tensor (.id W) (.assocInv X Y Z))
    (.comp (.tensor (.id W) (.tensor (.braid X Y) (.id Z)))
      (.comp (.tensor (.id W) (.assoc Y X Z)) (.assocInv W Y (.tensor X Z)))))

/-- A box or a dot. -/
def Term.ofBox {S : Signature.{u, v}} : ∀ b : S.dotted.Box, Term S (S.dotted.dom b) (S.dotted.cod b)
  | .box b => .box b
  | .copy a => .copy (.of a)
  | .erase a => .erase (.of a)

/-- A term over the boxes and the dots, as a term with copies and erases. -/
def Term.ofDotted {S : Signature.{u, v}} : {X Y : Obj S.dotted.Ob} → Symmetric.Term S.dotted X Y → Term S X Y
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

/-- The same swap, as a term with copies and erases. -/
def Term.middle {S : Signature.{u, v}} (W X Y Z : Obj S.Ob) :
    Term S (.tensor (.tensor W X) (.tensor Y Z)) (.tensor (.tensor W Y) (.tensor X Z)) :=
  .ofDotted (Product.middle (S := S.dotted) W X Y Z)

/-- The equation `f = g` follows from the axioms of finite product categories. -/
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

variable {S : Signature.{u, v}} {X Y : Obj S.Ob}

/-! ### The diagram of a term -/

/-- A dot that copies on each wire of an object term. -/
def copyAll : ∀ X : Obj S.dotted.Ob, Symmetric.Term S.dotted X (.tensor X X)
  | .of a => .box (S := S.dotted) (.copy a)
  | .unit => .leftUnitorInv .unit
  | .tensor X Y => .comp (.tensor (copyAll X) (copyAll Y)) (middle X X Y Y)

/-- A dot that erases on each wire of an object term. -/
def eraseAll : ∀ X : Obj S.dotted.Ob, Symmetric.Term S.dotted X .unit
  | .of a => .box (S := S.dotted) (.erase a)
  | .unit => .id .unit
  | .tensor X Y => .comp (.tensor (eraseAll X) (eraseAll Y)) (.leftUnitor .unit)

/-- The term with a dot on each wire that it copies or erases. -/
def Term.dotted : {X Y : Obj S.Ob} → Term S X Y → Symmetric.Term S.dotted X Y
  | _, _, .comp f g => .comp f.dotted g.dotted
  | _, _, .tensor f g => .tensor f.dotted g.dotted
  | _, _, .box b => .box (S := S.dotted) (.box b)
  | _, _, .copy X => copyAll (S := S) X
  | _, _, .erase X => eraseAll (S := S) X
  | _, _, .id X => .id (S := S.dotted) X
  | _, _, .assoc X Y Z => .assoc (S := S.dotted) X Y Z
  | _, _, .assocInv X Y Z => .assocInv (S := S.dotted) X Y Z
  | _, _, .leftUnitor X => .leftUnitor (S := S.dotted) X
  | _, _, .leftUnitorInv X => .leftUnitorInv (S := S.dotted) X
  | _, _, .rightUnitor X => .rightUnitor (S := S.dotted) X
  | _, _, .rightUnitorInv X => .rightUnitorInv (S := S.dotted) X
  | _, _, .braid X Y => .braid (S := S.dotted) X Y

/-- The diagram of a term. -/
def Term.diagram (f : Term S X Y) : Diagram S.dotted X Y := f.dotted.diagram

/-- **The manipulations of diagrams**: the axioms of commutative comonoids on a wire, and
moving a box through a copy or an erase. -/
inductive Table : Pictures S.dotted
  | assoc (a : S.Ob) : Table
      (.comp (copyAll (S.wire a)) (.tensor (.id (S.wire a)) (copyAll (S.wire a))))
      (.comp (copyAll (S.wire a)) (.comp (.tensor (copyAll (S.wire a)) (.id (S.wire a))) (.assoc (S.wire a) (S.wire a) (S.wire a))))
  | erase_right (a : S.Ob) : Table
      (.comp (copyAll (S.wire a)) (.tensor (.id (S.wire a)) (eraseAll (S.wire a)))) (.rightUnitorInv (S.wire a))
  | erase_left (a : S.Ob) : Table
      (.comp (copyAll (S.wire a)) (.tensor (eraseAll (S.wire a)) (.id (S.wire a)))) (.leftUnitorInv (S.wire a))
  | swap (a : S.Ob) : Table (.comp (copyAll (S.wire a)) (.braid (S.wire a) (S.wire a))) (copyAll (S.wire a))
  | copy (b : S.Box) : Table
      (.comp (.box (S := S.dotted) (.box b)) (copyAll (S := S) (S.cod b)))
      (.comp (copyAll (S := S) (S.dom b))
        (.tensor (.box (S := S.dotted) (.box b)) (.box (S := S.dotted) (.box b))))
  | erase (b : S.Box) : Table
      (.comp (.box (S := S.dotted) (.box b)) (eraseAll (S := S) (S.cod b))) (eraseAll (S := S) (S.dom b))

/-! ### Soundness -/

section Comonoid

  open _root_.DisCoLean.Graphical.Mod ComonObj

  variable (S) in
  /-- The category of diagrams with dots, up to the manipulations. -/
  abbrev Dots : Type u := Mod S.dotted Table

  /-- Each object term is a comonoid up to the manipulations. -/
  @[instance_reducible]
  def comon : ∀ X : Obj S.dotted.Ob, ComonObj (ob Table X)
    | .of a =>
      { counit := of Table (eraseAll (S.wire a))
        comul := of Table (copyAll (S.wire a))
        counit_comul := Mod.of_eq.2 (.move (Table.erase_left (S := S) a))
        comul_counit := Mod.of_eq.2 (.move (Table.erase_right (S := S) a))
        comul_assoc := Mod.of_eq.2 (.move (Table.assoc (S := S) a)) }
    | .unit => ComonObj.instTensorUnit (Dots S)
    | .tensor X Y =>
      let := comon X
      let := comon Y
      inferInstanceAs (ComonObj (ob Table X ⊗ ob Table Y))

  attribute [local instance] comon

  theorem comul_eq : ∀ X : Obj S.dotted.Ob, Δ[ob Table X] = of Table (copyAll X)
    | .of _ => rfl
    | .unit => rfl
    | .tensor X Y => (Comon.tensorObj_comul (ob Table X) (ob Table Y)).trans
        (congrArg₂ (fun f g => (f ⊗ₘ g) ≫ tensorμ (ob Table X) (ob Table X) (ob Table Y) (ob Table Y))
          (comul_eq X) (comul_eq Y))

  theorem counit_eq : ∀ X : Obj S.dotted.Ob, ε[ob Table X] = of Table (eraseAll X)
    | .of _ => rfl
    | .unit => rfl
    | .tensor X Y => (Comon.tensorObj_counit (ob Table X) (ob Table Y)).trans
        (congrArg₂ (fun f g => (f ⊗ₘ g) ≫ (λ_ (𝟙_ (Dots S))).hom) (counit_eq X) (counit_eq Y))

  instance comm : ∀ X : Obj S.dotted.Ob, IsCommComonObj (ob Table X)
    | .of a => ⟨Mod.of_eq.2 (.move (Table.swap (S := S) a))⟩
    | .unit => CommComon.instCommComonObjUnit
    | .tensor X Y =>
      have := comm X
      have := comm Y
      inferInstanceAs (IsCommComonObj (ob Table X ⊗ ob Table Y))

  /-- **Copy and erase are natural for every diagram**, up to the manipulations. -/
  theorem isComonHom {X Y : Obj S.dotted.Ob} (f : Symmetric.Term S.dotted X Y) :
      IsComonHom (of Table f) := by
    induction f with
    | id X => exact inferInstanceAs (IsComonHom (𝟙 (ob Table X)))
    | @comp X Y Z f g ihf ihg => exact inferInstanceAs (IsComonHom (of Table f ≫ of Table g))
    | tensor f g ihf ihg => exact comon_tensorHom (of Table f) (of Table g) ihf ihg
    | assoc X Y Z => exact comon_associator (ob Table X) (ob Table Y) (ob Table Z)
    | assocInv X Y Z => exact comon_associator_inv (ob Table X) (ob Table Y) (ob Table Z)
    | leftUnitor X => exact comon_leftUnitor (ob Table X)
    | leftUnitorInv X => exact comon_leftUnitor_inv (ob Table X)
    | rightUnitor X => exact comon_rightUnitor (ob Table X)
    | rightUnitorInv X => exact comon_rightUnitor_inv (ob Table X)
    | braid X Y => exact comon_braiding (ob Table X) (ob Table Y)
    | box b =>
      rcases b with b | a | a
      · refine ⟨?_, ?_⟩
        · exact (congrArg _ (counit_eq _)).trans ((Mod.of_eq.2 (.move (Table.erase b))).trans (counit_eq _).symm)
        · refine (congrArg _ (comul_eq _)).trans ((Mod.of_eq.2 (.move (Table.copy b))).trans ?_)
          exact congrArg (· ≫ (of Table (.box (S := S.dotted) (.box b)) ⊗ₘ
            of Table (.box (S := S.dotted) (.box b)))) (comul_eq (S := S) (S.dom b)).symm
      · exact comon_comul (ob Table (S.wire a))
      · exact comon_counit (ob Table (S.wire a))

  theorem natural_upto {X Y : Obj S.dotted.Ob} (f : Symmetric.Term S.dotted X Y) :
      Upto Table (.comp f (copyAll Y)) (.comp (copyAll X) (.tensor f f)) ∧
      Upto Table (.comp f (eraseAll Y)) (eraseAll X) := by
    have h := (isComonHom f).hom_comul
    have k := (isComonHom f).hom_counit
    rw [comul_eq, comul_eq] at h
    rw [counit_eq, counit_eq] at k
    exact ⟨Mod.of_eq.1 h, Mod.of_eq.1 k⟩

  theorem comonoid_upto (X : Obj S.dotted.Ob) :
      Upto Table (.comp (copyAll X) (.tensor (.id X) (copyAll X)))
        (.comp (copyAll X) (.comp (.tensor (copyAll X) (.id X)) (.assoc X X X))) ∧
      Upto Table (.comp (copyAll X) (.tensor (.id X) (eraseAll X))) (.rightUnitorInv X) ∧
      Upto Table (.comp (copyAll X) (.tensor (eraseAll X) (.id X))) (.leftUnitorInv X) ∧
      Upto Table (.comp (copyAll X) (.braid X X)) (copyAll X) := by
    have h := comul_assoc (ob Table X)
    have h₁ := comul_counit (ob Table X)
    have h₂ := counit_comul (ob Table X)
    have h₃ := IsCommComonObj.comul_comm (ob Table X)
    rw [comul_eq] at h h₁ h₂ h₃
    rw [counit_eq] at h₁ h₂
    exact ⟨Mod.of_eq.1 h, Mod.of_eq.1 h₁, Mod.of_eq.1 h₂, Mod.of_eq.1 h₃⟩

  /-- The axioms of finite product categories hold up to the manipulations. -/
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
    | copy_natural f => exact (natural_upto f.dotted).1
    | erase_natural f => exact (natural_upto f.dotted).2
    | copy_assoc X => exact (comonoid_upto (S := S) X).1
    | copy_erase X => exact (comonoid_upto (S := S) X).2.1
    | erase_copy X => exact (comonoid_upto (S := S) X).2.2.1
    | copy_braid X => exact (comonoid_upto (S := S) X).2.2.2
    -- `copyAll` and `eraseAll` unfold to the right sides
    | copy_unit => exact .of (.refl _)
    | copy_tensor => exact .of (.refl _)
    | erase_unit => exact .of (.refl _)
    | erase_tensor => exact .of (.refl _)

end Comonoid

/-! ### Completeness -/

theorem ofDotted_copyAll : ∀ X : Obj S.dotted.Ob, Follows (S := S) (.ofDotted (copyAll X)) (.copy (S := S) X)
  | .of _ => .refl _
  | .unit => .symm .copy_unit
  | .tensor X Y => .trans (.comp (.tensor (ofDotted_copyAll X) (ofDotted_copyAll Y)) (.refl _))
      (.symm (.copy_tensor (S := S) X Y))

theorem ofDotted_eraseAll : ∀ X : Obj S.dotted.Ob, Follows (S := S) (.ofDotted (eraseAll X)) (.erase (S := S) X)
  | .of _ => .refl _
  | .unit => .symm .erase_unit
  | .tensor X Y => .trans (.comp (.tensor (ofDotted_eraseAll X) (ofDotted_eraseAll Y)) (.refl _))
      (.symm (.erase_tensor (S := S) X Y))

theorem ofDotted_follows {X Y : Obj S.dotted.Ob} {f g : Symmetric.Term S.dotted X Y}
    (h : Symmetric.Follows (S := S.dotted) f g) :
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

/-- The manipulations follow from the axioms of finite product categories. -/
theorem ofDotted_upto {X Y : Obj S.dotted.Ob} {f g : Symmetric.Term S.dotted X Y}
    (h : Upto Table f g) : Follows (S := S) (Term.ofDotted (S := S) f) (Term.ofDotted (S := S) g) := by
  induction h with
  | of h => exact ofDotted_follows h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | comp _ _ ih ih' => exact .comp ih ih'
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | move h =>
    cases h with
    | assoc a => exact .copy_assoc (S := S) (.of a)
    | erase_right a => exact .copy_erase (S := S) (.of a)
    | erase_left a => exact .erase_copy (S := S) (.of a)
    | swap a => exact .copy_braid (S := S) (.of a)
    | copy b =>
      exact .trans (.comp (.refl _) (ofDotted_copyAll _)) (.trans (.copy_natural (.box b))
        (.comp (.symm (ofDotted_copyAll _)) (.refl _)))
    | erase b =>
      exact .trans (.comp (.refl _) (ofDotted_eraseAll _)) (.trans (.erase_natural (.box b))
        (.symm (ofDotted_eraseAll _)))

theorem ofDotted_dotted {X Y : Obj S.Ob} (f : Term S X Y) : Follows (.ofDotted f.dotted) f := by
  induction f with
  | comp f g ihf ihg => exact .comp ihf ihg
  | tensor f g ihf ihg => exact .tensor ihf ihg
  | copy X => exact ofDotted_copyAll (S := S) X
  | erase X => exact ofDotted_eraseAll (S := S) X
  | id | assoc | assocInv | leftUnitor | leftUnitorInv | rightUnitor | rightUnitorInv | braid | box =>
    exact .refl _

/-- **Coherence for finite product categories** (Theorem 6.1). An equation follows from
the axioms if and only if its two diagrams are equal up to isomorphism and the
manipulations. -/
theorem follows_iff_moves (f g : Term S X Y) : Follows f g ↔ Moves Table f.diagram g.diagram :=
  ⟨fun h => h.upto.moves, fun h => (ofDotted_dotted f).symm.trans
    ((ofDotted_upto ((upto_iff_moves _ _).2 h)).trans (ofDotted_dotted g))⟩

/-! ### The categories -/

section Eval

  open CartesianMonoidalCategory

  variable {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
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

  /-- An equation that follows from the axioms holds in every category with finite products. -/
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

end Eval

end Product

end DisCoLean.Graphical
