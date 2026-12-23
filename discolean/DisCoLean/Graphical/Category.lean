import DisCoLean.Graphical.Dagger.Category
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Coherence for categories and dagger categories

Theorems 2.1 and 7.2 of P. Selinger, *A survey of graphical languages for monoidal
categories* (arXiv:0908.3347): an equation between terms of categories, or of dagger
categories, follows from the axioms if and only if the diagrams of its two sides are
isomorphic.

A signature is a quiver, and a diagram is boxes one after the other, i.e. a path of the
quiver. There is one way to match the boxes of two rows, so isomorphic diagrams are equal
paths. A diagram with daggers is a path over the boxes and their daggers
(`Quiver.Symmetrify`, which is `Signature.both` for a quiver), and its dagger is the reversed
path, i.e. its mirror image.

* `Categorical.Term`, `Categorical.Follows`, `Categorical.follows_iff`, Theorem 2.1;
* `DaggerCategorical.Term`, `DaggerCategorical.Follows`, `DaggerCategorical.follows_iff`,
  Theorem 7.2.
-/

namespace DisCoLean.Graphical

open CategoryTheory Quiver

universe u v u' v'

namespace Categorical

  /-- The morphism terms in the language of categories. -/
  inductive Term (V : Type u) [Quiver.{v} V] : V → V → Type (max u v)
    | id (X : V) : Term V X X
    | comp {X Y Z : V} (f : Term V X Y) (g : Term V Y Z) : Term V X Z
    | box {X Y : V} (b : X ⟶ Y) : Term V X Y

  variable {V : Type u} [Quiver.{v} V]

  /-- The equation `f = g` follows from the axioms of categories. -/
  inductive Follows : {X Y : V} → Term V X Y → Term V X Y → Prop
    -- equational reasoning
    | refl {X Y} (f : Term V X Y) : Follows f f
    | symm {X Y} {f g : Term V X Y} : Follows f g → Follows g f
    | trans {X Y} {f g h : Term V X Y} : Follows f g → Follows g h → Follows f h
    | comp {X Y Z} {f f' : Term V X Y} {g g' : Term V Y Z} :
        Follows f f' → Follows g g' → Follows (.comp f g) (.comp f' g')
    -- categories
    | id_comp {X Y} (f : Term V X Y) : Follows (.comp (.id X) f) f
    | comp_id {X Y} (f : Term V X Y) : Follows (.comp f (.id Y)) f
    | comp_assoc {W X Y Z} (f : Term V W X) (g : Term V X Y) (h : Term V Y Z) :
        Follows (.comp (.comp f g) h) (.comp f (.comp g h))

  variable {X Y : V}

  /-- The diagram of a term: its boxes, one after the other. -/
  def Term.diagram : {X Y : V} → Term V X Y → Path X Y
    | _, _, .id _ => .nil
    | _, _, .comp f g => f.diagram.comp g.diagram
    | _, _, .box b => b.toPath

  /-- The term that composes the boxes of a diagram. -/
  def Term.ofPath {X : V} : {Y : V} → Path X Y → Term V X Y
    | _, .nil => .id X
    | _, .cons p b => .comp (ofPath p) (.box b)

  theorem ofPath_comp {X Y Z : V} (p : Path X Y) (q : Path Y Z) :
      Follows (.ofPath (p.comp q)) (.comp (.ofPath p) (.ofPath q)) := by
    induction q with
    | nil => exact .symm (.comp_id _)
    | cons q b ih => exact .trans (.comp ih (.refl _)) (.comp_assoc _ _ _)

  theorem ofPath_diagram {X Y : V} (f : Term V X Y) : Follows (.ofPath f.diagram) f := by
    induction f with
    | id X => exact .refl _
    | comp f g ihf ihg => exact .trans (ofPath_comp _ _) (.comp ihf ihg)
    | box b => exact .id_comp _

  /-- Soundness: when an equation follows from the axioms, its two diagrams are the same. -/
  theorem Follows.diagram_eq {f g : Term V X Y} (h : Follows f g) : f.diagram = g.diagram := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ Path.comp ih ih'
    | id_comp => exact Path.nil_comp _
    | comp_id => exact Path.comp_nil _
    | comp_assoc => exact Path.comp_assoc _ _ _

  /-- **Coherence for categories** (Theorem 2.1). An equation follows from the axioms if
  and only if the two diagrams are the same. -/
  theorem follows_iff (f g : Term V X Y) : Follows f g ↔ f.diagram = g.diagram :=
    ⟨Follows.diagram_eq, fun h => (ofPath_diagram f).symm.trans (h ▸ ofPath_diagram g)⟩

  /-- The morphism that a term names, given a morphism for each box. -/
  def Term.eval {D : Type u'} [Category.{v'} D] (F : V ⥤q D) :
      {X Y : V} → Term V X Y → (F.obj X ⟶ F.obj Y)
    | _, _, .id X => 𝟙 (F.obj X)
    | _, _, .comp f g => f.eval F ≫ g.eval F
    | _, _, .box b => F.map b

  /-- An equation that follows from the axioms holds in every category. -/
  theorem Follows.eval {D : Type u'} [Category.{v'} D] (F : V ⥤q D) {f g : Term V X Y}
      (h : Follows f g) : f.eval F = g.eval F := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
    | id_comp => exact Category.id_comp _
    | comp_id => exact Category.comp_id _
    | comp_assoc => exact Category.assoc _ _ _

end Categorical

namespace DaggerCategorical

  /-- The morphism terms in the language of dagger categories. -/
  inductive Term (V : Type u) [Quiver.{v} V] : V → V → Type (max u v)
    | id (X : V) : Term V X X
    | comp {X Y Z : V} (f : Term V X Y) (g : Term V Y Z) : Term V X Z
    | box {X Y : V} (b : X ⟶ Y) : Term V X Y
    | dagger {X Y : V} (f : Term V X Y) : Term V Y X

  variable {V : Type u} [Quiver.{v} V]

  /-- The equation `f = g` follows from the axioms of dagger categories. -/
  inductive Follows : {X Y : V} → Term V X Y → Term V X Y → Prop
    -- equational reasoning
    | refl {X Y} (f : Term V X Y) : Follows f f
    | symm {X Y} {f g : Term V X Y} : Follows f g → Follows g f
    | trans {X Y} {f g h : Term V X Y} : Follows f g → Follows g h → Follows f h
    | comp {X Y Z} {f f' : Term V X Y} {g g' : Term V Y Z} :
        Follows f f' → Follows g g' → Follows (.comp f g) (.comp f' g')
    | dagger {X Y} {f f' : Term V X Y} : Follows f f' → Follows (.dagger f) (.dagger f')
    -- categories
    | id_comp {X Y} (f : Term V X Y) : Follows (.comp (.id X) f) f
    | comp_id {X Y} (f : Term V X Y) : Follows (.comp f (.id Y)) f
    | comp_assoc {W X Y Z} (f : Term V W X) (g : Term V X Y) (h : Term V Y Z) :
        Follows (.comp (.comp f g) h) (.comp f (.comp g h))
    -- the dagger
    | dagger_id (X) : Follows (.dagger (.id X)) (.id X)
    | dagger_comp {X Y Z} (f : Term V X Y) (g : Term V Y Z) :
        Follows (.dagger (.comp f g)) (.comp (.dagger g) (.dagger f))
    | dagger_dagger {X Y} (f : Term V X Y) : Follows (.dagger (.dagger f)) f

  variable {X Y : V}

  /-- The diagrams: rows of boxes and of their daggers. -/
  abbrev Diagram (V : Type u) [Quiver.{v} V] (X Y : V) : Type (max u v) :=
    Path (V := Symmetrify V) X Y

  /-- The diagram of a term: its dagger is its mirror image. -/
  def Term.diagram : {X Y : V} → Term V X Y → Diagram V X Y
    | _, _, .id _ => .nil
    | _, _, .comp f g => f.diagram.comp g.diagram
    | _, _, .box b => Hom.toPath (V := Symmetrify V) (.inl b)
    | _, _, .dagger f => f.diagram.reverse

  /-- The term that composes the boxes of a diagram. -/
  def Term.ofPath {X : V} : {Y : V} → Diagram V X Y → Term V X Y
    | _, .nil => .id X
    | _, .cons p (.inl b) => .comp (ofPath p) (.box b)
    | _, .cons p (.inr b) => .comp (ofPath p) (.dagger (.box b))

  theorem ofPath_comp {X Y Z : V} (p : Diagram V X Y) (q : Diagram V Y Z) :
      Follows (.ofPath (p.comp q)) (.comp (.ofPath p) (.ofPath q)) := by
    induction q with
    | nil => exact .symm (.comp_id _)
    | cons q b ih => rcases b with b | b <;> exact .trans (.comp ih (.refl _)) (.comp_assoc _ _ _)

  /-- The dagger moves down to the boxes by the axioms. -/
  theorem ofPath_reverse {X Y : V} (p : Diagram V X Y) :
      Follows (.ofPath p.reverse) (.dagger (.ofPath p)) := by
    induction p with
    | nil => exact .symm (.dagger_id _)
    | cons p b ih =>
      rcases b with b | b
      · exact .trans (ofPath_comp _ _) (.trans (.comp (.id_comp _) ih) (.symm (.dagger_comp _ _)))
      · exact .trans (ofPath_comp _ _) (.trans (.comp (.trans (.id_comp _)
          (.symm (.dagger_dagger _))) ih) (.symm (.dagger_comp _ _)))

  theorem ofPath_diagram {X Y : V} (f : Term V X Y) : Follows (.ofPath f.diagram) f := by
    induction f with
    | id X => exact .refl _
    | comp f g ihf ihg => exact .trans (ofPath_comp _ _) (.comp ihf ihg)
    | box b => exact .id_comp _
    | dagger f ih => exact .trans (ofPath_reverse _) (.dagger ih)

  /-- Soundness: when an equation follows from the axioms, its two diagrams are the same. -/
  theorem Follows.diagram_eq {f g : Term V X Y} (h : Follows f g) : f.diagram = g.diagram := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ Path.comp ih ih'
    | dagger _ ih => exact congrArg Path.reverse ih
    | id_comp => exact Path.nil_comp _
    | comp_id => exact Path.comp_nil _
    | comp_assoc => exact Path.comp_assoc _ _ _
    | dagger_id => rfl
    | dagger_comp f g => exact Path.reverse_comp f.diagram g.diagram
    | dagger_dagger f => exact Path.reverse_reverse f.diagram

  /-- **Coherence for dagger categories** (Theorem 7.2). An equation follows from the
  axioms if and only if the two diagrams are the same. -/
  theorem follows_iff (f g : Term V X Y) : Follows f g ↔ f.diagram = g.diagram :=
    ⟨Follows.diagram_eq, fun h => (ofPath_diagram f).symm.trans (h ▸ ofPath_diagram g)⟩

  /-- The morphism that a term names, given a morphism for each box. -/
  def Term.eval {D : Type u'} [Category.{v'} D] [DaggerCategory D] (F : V ⥤q D) :
      {X Y : V} → Term V X Y → (F.obj X ⟶ F.obj Y)
    | _, _, .id X => 𝟙 (F.obj X)
    | _, _, .comp f g => f.eval F ≫ g.eval F
    | _, _, .box b => F.map b
    | _, _, .dagger f => Graphical.dagger (f.eval F)

  /-- An equation that follows from the axioms holds in every dagger category. -/
  theorem Follows.eval {D : Type u'} [Category.{v'} D] [DaggerCategory D] (F : V ⥤q D)
      {f g : Term V X Y} (h : Follows f g) : f.eval F = g.eval F := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
    | dagger _ ih => exact congrArg Graphical.dagger ih
    | id_comp => exact Category.id_comp _
    | comp_id => exact Category.comp_id _
    | comp_assoc => exact Category.assoc _ _ _
    | dagger_id => exact DaggerCategory.dagger_id _
    | dagger_comp => exact DaggerCategory.dagger_comp _ _
    | dagger_dagger => exact DaggerCategory.dagger_dagger _

end DaggerCategorical

end DisCoLean.Graphical
