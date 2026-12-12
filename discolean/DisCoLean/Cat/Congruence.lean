import DisCoLean.Cat.Arrow

/-!
# Arrows up to local steps

A level of the hierarchy compares its arrows up to local steps: a list of
consecutive boxes is replaced by another, anywhere in an arrow. `cat` has
none and compares arrows on the nose; `monoidal` has the interchange law on
layers. `Arrow.Rel` is the equivalence the steps generate between typed
arrows, and arrows are a category up to it, whatever the steps: the laws of
`abc.Category` are proved here once, for every level.
-/

namespace DisCoLean.Cat

open CategoryTheory Extrinsic

/-- The directed local generators of a level's rewrites. -/
class Congruence (Box : Type) where
  Generator : List Box → List Box → Type

namespace Congruence

  /-- A directed generator, forwards or reversed. -/
  inductive Step {Box : Type} [Congruence Box] : List Box → List Box → Type
    | forward {ls ls' : List Box} : Generator ls ls' → Step ls ls'
    | backward {ls ls' : List Box} : Generator ls ls' → Step ls' ls

  /-- Reverse a step. -/
  def Step.dagger {Box : Type} [Congruence Box] {ls ls' : List Box} :
      Step ls ls' → Step ls' ls
    | .forward s => .backward s
    | .backward s => .forward s

  @[simp] theorem Step.dagger_dagger {Box : Type} [Congruence Box]
      {ls ls' : List Box} (s : Step ls ls') : s.dagger.dagger = s := by
    cases s <;> rfl

end Congruence

namespace Arrow

  variable {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]

  /-- The equivalence that the steps generate, anywhere in a typed arrow. -/
  inductive Rel : Arrow Box → Arrow Box → Prop
    | refl (f : Arrow Box) : Rel f f
    | symm {f g : Arrow Box} : Rel f g → Rel g f
    | trans {f g h : Arrow Box} : Rel f g → Rel g h → Rel f h
    | step {pre ls ls' post : List Box} {X Y : Ob} : Congruence.Step ls ls' →
        Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y → Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y →
        Rel ⟨pre ++ ls ++ post, X, Y⟩ ⟨pre ++ ls' ++ post, X, Y⟩

  namespace Rel

    variable {f f' g g' : Arrow Box} {A B C : Ob}

    theorem of_eq (h : f = g) : Rel f g := h ▸ .refl f

    /-- Related arrows have the same types, by induction on the relation. -/
    theorem typing_iff (h : Rel f g) : f.Typing A B ↔ g.Typing A B := by
      induction h with
      | refl => exact Iff.rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | step _ hf hg =>
        constructor
        · intro h
          obtain rfl := h.dom_eq
          obtain rfl := h.cod_eq
          exact hg
        · intro h
          obtain rfl := h.dom_eq
          obtain rfl := h.cod_eq
          exact hf

    /-- **Induction on the relation between typed arrows.** The relation is
    on raw arrows, as a program compares them. Between two arrows of the same
    type, every arrow it goes through has that type, by `typing_iff`: a proof
    by induction stays in `Hom Box A B`, and carries no typing. -/
    @[elab_as_elim]
    theorem hom_induction {motive : ∀ {A B : Ob} (f g : Hom Box A B), Rel f.val g.val → Prop}
        (refl : ∀ {A B : Ob} (f : Hom Box A B), motive f f (.refl f.val))
        (symm : ∀ {A B : Ob} {f g : Hom Box A B} (h : Rel f.val g.val),
          motive f g h → motive g f h.symm)
        (trans : ∀ {A B : Ob} {f g k : Hom Box A B} (h : Rel f.val g.val)
          (h' : Rel g.val k.val), motive f g h → motive g k h' → motive f k (h.trans h'))
        (step : ∀ {pre ls ls' post : List Box} {X Y : Ob} (s : Congruence.Step ls ls')
          (hl : Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
          (hr : Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y), motive ⟨_, hl⟩ ⟨_, hr⟩ (.step s hl hr))
        {A B : Ob} {f g : Hom Box A B} (h : Rel f.val g.val) : motive f g h := by
      suffices aux : ∀ {f g : Arrow Box} (h : Rel f g) {A B : Ob} (hf : f.Typing A B)
          (hg : g.Typing A B), motive ⟨f, hf⟩ ⟨g, hg⟩ h from aux h f.property g.property
      intro f g h
      induction h with
      | refl f => intro A B hf _; exact refl ⟨f, hf⟩
      | symm h ih => intro A B hf hg; exact symm h (ih hg hf)
      | trans h h' ih ih' =>
        intro A B hf hg
        exact trans h h' (ih hf (h.typing_iff.1 hf)) (ih' (h.typing_iff.1 hf) hg)
      | step s hl hr =>
        intro A B hf hg
        obtain rfl := hf.dom_eq
        obtain rfl := hf.cod_eq
        exact step s hl hr

    /-- A step above an arrow is a step. -/
    theorem comp_right {f f' : Hom Box A B} (h : Rel f.val f'.val) (g : Hom Box B C) :
        Rel (f.comp g).val (f'.comp g).val := by
      induction h using hom_induction generalizing C with
      | refl => exact .refl _
      | symm _ ih => exact (ih g).symm
      | trans _ _ ih ih' => exact (ih g).trans (ih' g)
      | @step pre ls ls' post X Y s hl hr =>
        have hl' := Typing.append hl g.property.self
        have hr' := Typing.append hr g.property.self
        have e : ∀ m : List Box,
            pre ++ m ++ post ++ g.val.inside = pre ++ m ++ (post ++ g.val.inside) :=
          fun m => List.append_assoc _ _ _
        simp only [Hom.comp_val, e] at hl' hr' ⊢
        exact .step s hl' hr'

    /-- A step below an arrow is a step. -/
    theorem comp_left (f : Hom Box A B) {g g' : Hom Box B C} (h : Rel g.val g'.val) :
        Rel (f.comp g).val (f.comp g').val := by
      induction h using hom_induction generalizing A with
      | refl => exact .refl _
      | symm _ ih => exact (ih f).symm
      | trans _ _ ih ih' => exact (ih f).trans (ih' f)
      | @step pre ls ls' post X Y s hl hr =>
        have hl' := Typing.append f.property.self hl
        have hr' := Typing.append f.property.self hr
        have e : ∀ m : List Box,
            f.val.inside ++ (pre ++ m ++ post) = f.val.inside ++ pre ++ m ++ post :=
          fun m => by simp only [List.append_assoc]
        simp only [Hom.comp_val, e] at hl' hr' ⊢
        exact .step s hl' hr'

    /-- A map of boxes that keeps their typing and their steps, along a map of
    objects, keeps the relation: by induction on the relation. -/
    theorem map (F : Ob → Ob) (w : Box → Box)
        (hw : ∀ {b : Box} {U V : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing (w b) (F U) (F V))
        (hs : ∀ {ls ls' : List Box}, Congruence.Step ls ls' →
          Congruence.Step (ls.map w) (ls'.map w))
        {f g : Hom Box A B} (h : Rel f.val g.val) :
        Rel (f.map F w hw).val (g.map F w hw).val := by
      induction h using hom_induction with
      | refl => exact .refl _
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | step s hl hr =>
        have hl' := Typing.map F w hw hl
        have hr' := Typing.map F w hw hr
        simp only [Hom.map_val, List.map_append] at hl' hr' ⊢
        exact .step (hs s) hl' hr'

  end Rel

  /-- Arrows are a category up to the steps of the level. Identities are
  units and composition is associative on the nose, as lists append. -/
  instance category : ExtrinsicCategory Ob (Arrow Box) where
    toExtrinsicQuiver := quiver
    r := Rel
    iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩
    id := Hom.id
    comp := Hom.comp
    comp_congr {_ _ _ _ f' g _} hf hg := (Rel.comp_right hf g).trans (Rel.comp_left f' hg)
    id_comp f := Rel.of_eq (congrArg Subtype.val (Hom.id_comp f))
    comp_id f := Rel.of_eq (congrArg Subtype.val (Hom.comp_id f))
    assoc f g h := Rel.of_eq (congrArg Subtype.val (Hom.comp_assoc f g h))

  theorem rel_def {f g : Arrow Box} : f ≈ g ↔ Rel f g := Iff.rfl

  /-- The relation on typed arrows is the one on raw arrows: the setoid of
  each boundary is that of a subtype. -/
  theorem hom_rel_def {A B : Ob} {f g : Hom Box A B} : f ≈ g ↔ Rel f.val g.val := Iff.rfl

  @[simp] theorem id_def (X : Ob) : (ExtrinsicCategory.id X : Hom Box X X) = Hom.id X := rfl

  @[simp] theorem comp_def {A B C : Ob} (f : Hom Box A B) (g : Hom Box B C) :
      ExtrinsicCategory.comp f g = f.comp g := rfl

  namespace Hom

    variable {A B C : Ob}

    /-- Composition is a congruence, on the left. -/
    theorem comp_congr_left {f f' : Hom Box A B} (h : f ≈ f') (g : Hom Box B C) :
        f.comp g ≈ f'.comp g := Rel.comp_right h g

    /-- Composition is a congruence, on the right. -/
    theorem comp_congr_right (f : Hom Box A B) {g g' : Hom Box B C} (h : g ≈ g') :
        f.comp g ≈ f.comp g' := Rel.comp_left f h

  end Hom

end Arrow

/-- `cat` compares arrows of boxes on the nose: it has no step. -/
class Congruence.Discrete (Box : Type) [Congruence Box] : Prop where
  not_generator {ls ls' : List Box} : IsEmpty (Congruence.Generator ls ls')

/-- With no step, related arrows are equal. -/
theorem Arrow.Rel.eq {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]
    [Congruence.Discrete Box] {f g : Arrow Box} (h : Rel f g) : f = g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step s =>
    cases s with
    | forward s => exact False.elim <| (Congruence.Discrete.not_generator (Box := Box)).false s
    | backward s => exact False.elim <| (Congruence.Discrete.not_generator (Box := Box)).false s

end DisCoLean.Cat
