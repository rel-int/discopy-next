import DisCoLean.Cat.Congruence
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Functor
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Checker

/-!
# Folding an arrow: arrows are the free category on their boxes

An arrow is a list of boxes, so a typed arrow for each box extends to every
arrow, into any category: the identity for the empty list, and a box then the
rest for the others. This is `cat.Functor.__call__` on arrows, and the fold
is a functor: it sends the composition of arrows to that of the category, by
induction on the first arrow. It respects the steps of a level when each step
folds to related arrows, by induction on the relation: a step in context is
the step, composed on either side.

Every level reads a diagram back as a term this way, a layer at a time.
-/

namespace DisCoLean.Cat.Arrow

open CategoryTheory Extrinsic

variable {Ob : Type} {Box : Type} [ExtrinsicQuiver Ob Box] [Checker Box]
  {Ar : Type} [ExtrinsicCategory Ob Ar]

namespace Typing

  variable {b : Box} {bs : List Box} {X Y Y' Z : Ob}

  omit [Checker Box] in
  /-- An empty arrow starts where it ends. -/
  theorem nil_inv (h : Typing (⟨[], X, Y⟩ : Arrow Box) X Y) : X = Y := by cases h; rfl

  /-- A box then a list of boxes: the box ends where the rest starts. -/
  theorem cons_inv (h : Typing (⟨b :: bs, X, Z⟩ : Arrow Box) X Z) :
      ExtrinsicQuiver.Typing b X (Checker.cod b) ∧
        Typing (⟨bs, Checker.cod b, Z⟩ : Arrow Box) (Checker.cod b) Z := by
    cases h with
    | cons hb hbs =>
      obtain rfl := Checker.cod_eq hb
      exact ⟨hb, hbs⟩

  /-- A list of boxes typed from one object ends at one object. -/
  theorem cod_unique (h : Typing (⟨bs, X, Y⟩ : Arrow Box) X Y)
      (h' : Typing (⟨bs, X, Y'⟩ : Arrow Box) X Y') : Y = Y' := by
    induction bs generalizing X with
    | nil => exact (nil_inv h).symm.trans (nil_inv h')
    | cons b bs ih => exact ih (cons_inv h).2 (cons_inv h').2

  /-- A list of boxes typed to one object starts at one object. -/
  theorem dom_unique (h : Typing (⟨bs, X, Z⟩ : Arrow Box) X Z)
      (h' : Typing (⟨bs, Y, Z⟩ : Arrow Box) Y Z) : X = Y := by
    cases bs with
    | nil => exact (nil_inv h).trans (nil_inv h').symm
    | cons b bs => exact (Checker.dom_eq (cons_inv h).1).symm.trans (Checker.dom_eq (cons_inv h').1)

end Typing

/-- `Functor.__call__` on a list of boxes typed from `X` to `Y`: the identity,
or a box then the rest. -/
def foldList (q : ∀ {A B : Ob}, Extrinsic.Hom Box A B → Extrinsic.Hom Ar A B) :
    (bs : List Box) → (X Y : Ob) → Typing (⟨bs, X, Y⟩ : Arrow Box) X Y → Extrinsic.Hom Ar X Y
  | [], _, _, h => (ExtrinsicCategory.id _).cast rfl h.nil_inv
  | b :: bs, _, Y, h =>
    ExtrinsicCategory.comp (q ⟨b, h.cons_inv.1⟩) (foldList q bs (Checker.cod b) Y h.cons_inv.2)

namespace Hom

  variable (q : ∀ {A B : Ob}, Extrinsic.Hom Box A B → Extrinsic.Hom Ar A B) {A B C : Ob}

  /-- **The fold of a typed arrow**: a typed arrow for each box, extended to
  every arrow, the identity on objects. -/
  def fold (f : Hom Box A B) : Extrinsic.Hom Ar A B := foldList q f.val.inside A B f.property.self

  variable {q}

  theorem fold_congr_val {f g : Hom Box A B} (h : f.val.inside = g.val.inside) :
      fold q f = fold q g := by
    obtain ⟨⟨fs, X, Y⟩, hf⟩ := f
    obtain ⟨⟨gs, X', Y'⟩, hg⟩ := g
    obtain rfl : fs = gs := h
    rfl

  @[simp] theorem fold_id (X : Ob) : fold q (Hom.id X) = ExtrinsicCategory.id X := rfl

  theorem fold_cons (b : Extrinsic.Hom Box A B) (f : Hom Box B C) :
      fold q (Hom.cons b f) = ExtrinsicCategory.comp (q b) (fold q f) := by
    obtain ⟨b, hb⟩ := b
    obtain rfl := Checker.cod_eq hb
    rfl

  theorem fold_box (b : Extrinsic.Hom Box A B) :
      fold q (Hom.box b) ≈ q b := by
    rw [Hom.box, fold_cons, fold_id]
    exact ExtrinsicCategory.comp_id _

  /-- The fold sends composition to composition, by induction on the first
  arrow. -/
  theorem fold_comp (f : Hom Box A B) (g : Hom Box B C) :
      fold q (f.comp g) ≈ ExtrinsicCategory.comp (fold q f) (fold q g) := by
    induction f using Hom.induction with
    | id X =>
      rw [Hom.id_comp, fold_id]
      exact Setoid.symm (ExtrinsicCategory.id_comp _)
    | cons b f ih =>
      rw [Hom.cons_comp, fold_cons, fold_cons]
      exact Setoid.trans (ExtrinsicCategory.comp_congr (Setoid.refl _) (ih g))
        (Setoid.symm (ExtrinsicCategory.assoc _ _ _))

  /-- A list of boxes in context folds to the fold of the list, composed on
  either side. -/
  theorem fold_context {pre ls post : List Box} {X Y U V : Ob}
      (h : Typing (⟨pre ++ ls ++ post, X, Y⟩ : Arrow Box) X Y)
      (hpre : Typing (⟨pre, X, U⟩ : Arrow Box) X U) (hls : Typing (⟨ls, U, V⟩ : Arrow Box) U V)
      (hpost : Typing (⟨post, V, Y⟩ : Arrow Box) V Y) :
      fold q ⟨_, h⟩ ≈ ExtrinsicCategory.comp
        (ExtrinsicCategory.comp (fold q ⟨_, hpre⟩) (fold q ⟨_, hls⟩)) (fold q ⟨_, hpost⟩) := by
    have e : fold q ⟨_, h⟩ = fold q ((Hom.comp ⟨_, hpre⟩ ⟨_, hls⟩).comp ⟨_, hpost⟩) :=
      fold_congr_val rfl
    rw [e]
    exact Setoid.trans (fold_comp _ _)
      (ExtrinsicCategory.comp_congr (fold_comp _ _) (Setoid.refl _))

  variable [Congruence Box]

  /-- **The fold respects the steps** when each step of the level folds to
  related arrows: by induction on the relation, a step in context being the
  step composed on either side. -/
  theorem fold_rel
      (hq : ∀ {ls ls' : List Box} (_ : Congruence.Generator ls ls') {U V : Ob}
        (h : Typing ⟨ls, U, V⟩ U V) (h' : Typing ⟨ls', U, V⟩ U V),
        fold q ⟨_, h⟩ ≈ fold q ⟨_, h'⟩)
      {f g : Hom Box A B} (h : Rel f.val g.val) : fold q f ≈ fold q g := by
    induction h using Rel.hom_induction with
    | refl => exact Setoid.refl _
    | trans _ _ ih ih' => exact Setoid.trans ih ih'
    | @step pre ls ls' post X Y s hl hr =>
      obtain ⟨V, hl₁, hpost⟩ := Typing.split hl
      obtain ⟨U, hpre, hls⟩ := Typing.split hl₁
      obtain ⟨V', hr₁, hpost'⟩ := Typing.split hr
      obtain ⟨U', hpre', hls'⟩ := Typing.split hr₁
      obtain rfl := Typing.cod_unique hpre hpre'
      obtain rfl := Typing.dom_unique hpost hpost'
      refine Setoid.trans (fold_context hl hpre hls hpost) (Setoid.trans ?_
        (Setoid.symm (fold_context hr hpre hls' hpost)))
      refine ExtrinsicCategory.comp_congr (ExtrinsicCategory.comp_congr (Setoid.refl _) ?_)
        (Setoid.refl _)
      cases s with
      | forward s => exact hq s hls hls'
      | backward s => exact Setoid.symm (hq s hls' hls)

  variable (q) in
  /-- **The fold as a functor** from arrows up to the steps, the identity on
  objects, when each step folds to related arrows. -/
  def foldFunctor
      (hq : ∀ {ls ls' : List Box} (_ : Congruence.Generator ls ls') {U V : Ob}
        (h : Typing ⟨ls, U, V⟩ U V) (h' : Typing ⟨ls', U, V⟩ U V),
        fold q ⟨_, h⟩ ≈ fold q ⟨_, h'⟩) :
      ExtrinsicFunctor (Arrow Box) Ar where
    obj X := X
    map := fold q
    map_congr h := fold_rel hq h
    map_id _ := Setoid.refl _
    map_comp f g := by exact fold_comp f g

end Hom

end DisCoLean.Cat.Arrow
