import DisCoLean.Doctrine.Normalising
import Mathlib.Logic.Relation

/-!
# Python's rewrites

`discopy.rewrite`: a rewrite is the data of how one diagram goes to another,
a sequence of layers, each a diagram with a hole filled by a step. Python
builds rewrites, e.g. `Diagram.normalization` and `interchanges_to`, and it
also checks that two diagrams are related without building any, e.g.
`InterchangeEquation`: the two code paths agree when rewrites are sound and
complete for the relation of `Diagrams`, which is a proposition.

The rewrites of every module are built once, by `Cat.Rewrite`, from its layers
and its steps: their operations and laws are definitions and theorems here.
What a module proves is that the step classes of Python generate its relation,
e.g. the swap of `monoidal.Interchange`, and that `Diagram.normalization`
rewrites a diagram into its normal form.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- A step of a module in context between two diagrams of the same type:
`pre ≫ ls ≫ post` to `pre ≫ ls' ≫ post`, for a step from `ls` to `ls'`. -/
inductive InContext {Ob Layer : Type} [ExtrinsicQuiver Ob Layer]
    (Step : List Layer → List Layer → Type) : Cat.Arrow (Ob := Ob) Layer → Cat.Arrow Layer → Prop
  | mk {pre ls ls' post : List Layer} {X Y : Ob} : Step ls ls' →
      Cat.Arrow.Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y →
      Cat.Arrow.Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y →
      InContext Step ⟨pre ++ ls ++ post, X, Y⟩ ⟨pre ++ ls' ++ post, X, Y⟩

/-- **The relation of arrows is the specification**: two arrows are related
exactly when steps in context, either way, go from one to the other. -/
theorem InContext.rel_iff {Ob Layer : Type} [ExtrinsicQuiver Ob Layer] [Cat.Congruence Layer]
    {f g : Cat.Arrow (Ob := Ob) Layer} :
    Cat.Arrow.Rel f g ↔ Relation.EqvGen (InContext Cat.Congruence.Step) f g := by
  constructor
  · rintro ⟨r⟩
    induction r using Cat.Arrow.Hom.induction with
    | id => exact .refl _
    | cons c _ ih =>
      obtain ⟨c, hc⟩ := c
      cases hc with
      | mk s hl hr => exact .trans _ _ _ (.rel _ _ (.mk s hl hr)) ih
  · intro h
    induction h with
    | rel _ _ h => cases h with | mk s hl hr => exact .step s hl hr
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'


/-- **Python's rewrites of a module of DisCoPy**: its step classes, which
generate the relation of its diagrams, and `Diagram.normalization`. -/
class Rewriting (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T]
    [Diagrams σ T] [Normalising σ T] where
  /-- The step classes of Python on consecutive layers, e.g.
  `monoidal.Interchange`. -/
  Step (S : σ) [Signature.Hashable S] : List (Diagrams.Layer S) → List (Diagrams.Layer S) → Type
  /-- **The steps of Python generate the relation**: related diagrams are
  steps in context apart, either way, e.g. the swaps of `InterchangeEquation`
  generate the interchange law. -/
  generates {S : σ} [Signature.Hashable S] {f g : Diagrams.Diagram S} :
    f ≈ g ↔ Relation.EqvGen (InContext (Step S)) f g
  /-- `Diagram.normalization`: the rewrite from a diagram to its normal form. -/
  normalization {S : σ} [Signature.Hashable S] (f : Diagrams.Diagram S) :
    Normalising.Normalisable f →
      Cat.Rewrite.Hom (Diagrams.Layer S) f (Normalising.normalForm f)

namespace Rewriting

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]
    {S : σ} [Signature.Hashable S] {f g h k : Diagrams.Diagram S}

  /-- `rewrite.Rewrite`, typed: from a diagram to a diagram. -/
  abbrev Rewrite (S : σ) [Signature.Hashable S] (f g : Diagrams.Diagram S) : Type :=
    Cat.Rewrite.Hom (Diagrams.Layer S) f g

  /-- `Rewrite.id`. -/
  abbrev id (f : Diagrams.Diagram S) : Rewrite S f f := Cat.Arrow.Hom.id f

  /-- `Rewrite.then`. -/
  abbrev comp (r : Rewrite S f g) (r' : Rewrite S g h) : Rewrite S f h := r.comp r'

  /-- `Rewrite.dagger`: each step reversed. -/
  abbrev dagger (r : Rewrite S f g) : Rewrite S g f := Cat.Rewrite.Hom.dagger r

  /-- The rewrites of a module are a category on the nose, as Python compares
  them: `abc.Precategory`. -/
  theorem id_comp (r : Rewrite S f g) : comp (id f) r = r := Cat.Arrow.Hom.id_comp r

  theorem comp_id (r : Rewrite S f g) : comp r (id g) = r := Cat.Arrow.Hom.comp_id r

  theorem assoc (r : Rewrite S f g) (r' : Rewrite S g h) (r'' : Rewrite S h k) :
      comp (comp r r') r'' = comp r (comp r' r'') :=
    Cat.Arrow.Hom.comp_assoc r r' r''

  /-- **Rewrites are sound and complete**: two diagrams are related exactly
  when Python can rewrite one into the other. -/
  theorem equiv_iff_nonempty : f ≈ g ↔ Nonempty (Rewrite S f g) := Iff.rfl

  /-- Rewrites are sound: a rewrite relates its ends. -/
  theorem sound (r : Rewrite S f g) : f ≈ g := ⟨r⟩

  /-- `interchanges_to`, as Python builds it: from a diagram down to the
  normal form and back up to another with the same normal form. -/
  def through_normal_form [Normalising σ T] [Rewriting σ T] (nf : Normalising.Normalisable f)
      (ng : Normalising.Normalisable g) (h : Normalising.normalForm f = Normalising.normalForm g) :
      Rewrite S f g :=
    comp (normalization f nf) (h ▸ dagger (normalization g ng))

  /-- The rewrites of a module whose step classes are the steps of its
diagrams, given `Diagram.normalization`. -/
  @[reducible] def ofSteps [Normalising σ T]
      (normalization : ∀ {S : σ} [Signature.Hashable S] (f : Diagrams.Diagram S),
        Normalising.Normalisable f → Rewrite S f (Normalising.normalForm f)) :
      Rewriting σ T where
    Step _ _ := Cat.Congruence.Step
    generates := InContext.rel_iff
    normalization := normalization

end Rewriting

end DisCoLean.Doctrine
