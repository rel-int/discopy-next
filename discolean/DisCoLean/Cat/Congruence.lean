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

/-- The local steps a level compares its arrows up to. -/
class Congruence (Box : Type) where
  Step : List Box → List Box → Prop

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
    by induction stays in `Hom (Arrow Box) A B`, and carries no typing. -/
    @[elab_as_elim]
    theorem hom_induction
        {motive : ∀ {A B : Ob} (f g : Hom (Arrow Box) A B), Rel f.val g.val → Prop}
        (refl : ∀ {A B : Ob} (f : Hom (Arrow Box) A B), motive f f (.refl f.val))
        (symm : ∀ {A B : Ob} {f g : Hom (Arrow Box) A B} (h : Rel f.val g.val),
          motive f g h → motive g f h.symm)
        (trans : ∀ {A B : Ob} {f g k : Hom (Arrow Box) A B} (h : Rel f.val g.val)
          (h' : Rel g.val k.val), motive f g h → motive g k h' → motive f k (h.trans h'))
        (step : ∀ {pre ls ls' post : List Box} {X Y : Ob} (s : Congruence.Step ls ls')
          (hl : Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
          (hr : Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y), motive ⟨_, hl⟩ ⟨_, hr⟩ (.step s hl hr))
        {A B : Ob} {f g : Hom (Arrow Box) A B} (h : Rel f.val g.val) : motive f g h := by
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
    theorem comp_right {f f' : Hom (Arrow Box) A B} (h : Rel f.val f'.val)
        (g : Hom (Arrow Box) B C) :
        Rel ⟨f.val.inside ++ g.val.inside, f.val.dom, g.val.cod⟩
          ⟨f'.val.inside ++ g.val.inside, f'.val.dom, g.val.cod⟩ := by
      induction h using hom_induction generalizing C with
      | refl => exact .refl _
      | symm _ ih => exact (ih g).symm
      | trans _ _ ih ih' => exact (ih g).trans (ih' g)
      | @step pre ls ls' post X Y s hl hr =>
        obtain ⟨g, hg⟩ := g
        have hl' := Typing.append hl hg.self
        have hr' := Typing.append hr hg.self
        have e : ∀ m : List Box, pre ++ m ++ post ++ g.inside = pre ++ m ++ (post ++ g.inside) :=
          fun m => List.append_assoc _ _ _
        obtain rfl := hg.cod_eq
        show Rel ⟨pre ++ ls ++ post ++ g.inside, X, g.cod⟩ ⟨pre ++ ls' ++ post ++ g.inside, X, g.cod⟩
        simp only [e] at hl' hr' ⊢
        exact .step s hl' hr'

    /-- A step below an arrow is a step. -/
    theorem comp_left (f : Hom (Arrow Box) A B) {g g' : Hom (Arrow Box) B C}
        (h : Rel g.val g'.val) :
        Rel ⟨f.val.inside ++ g.val.inside, f.val.dom, g.val.cod⟩
          ⟨f.val.inside ++ g'.val.inside, f.val.dom, g'.val.cod⟩ := by
      induction h using hom_induction generalizing A with
      | refl => exact .refl _
      | symm _ ih => exact (ih f).symm
      | trans _ _ ih ih' => exact (ih f).trans (ih' f)
      | @step pre ls ls' post X Y s hl hr =>
        obtain ⟨f, hf⟩ := f
        have hl' := Typing.append hf.self hl
        have hr' := Typing.append hf.self hr
        have e : ∀ m : List Box, f.inside ++ (pre ++ m ++ post) = f.inside ++ pre ++ m ++ post :=
          fun m => by simp only [List.append_assoc]
        obtain rfl := hf.dom_eq
        show Rel ⟨f.inside ++ (pre ++ ls ++ post), f.dom, Y⟩ ⟨f.inside ++ (pre ++ ls' ++ post), f.dom, Y⟩
        simp only [e] at hl' hr' ⊢
        exact .step s hl' hr'

    /-- A step in a context is a step: related lists of boxes stay related
    between two typed lists. -/
    theorem context {pre as bs post : List Box} {W X Y Z : Ob} (hpre : Typing ⟨pre, W, X⟩ W X)
        (has : Typing ⟨as, X, Y⟩ X Y) (hpost : Typing ⟨post, Y, Z⟩ Y Z)
        (h : Rel ⟨as, X, Y⟩ ⟨bs, X, Y⟩) :
        Rel ⟨pre ++ as ++ post, W, Z⟩ ⟨pre ++ bs ++ post, W, Z⟩ :=
      have hbs := h.typing_iff.1 has
      comp_right (f := ⟨_, hpre.append has⟩) (f' := ⟨_, hpre.append hbs⟩)
        (comp_left ⟨_, hpre⟩ (g := ⟨_, has⟩) (g' := ⟨_, hbs⟩) h) ⟨_, hpost⟩

    /-- A map of boxes that keeps their typing and their steps, along a map of
    objects, keeps the relation: by induction on the relation. -/
    theorem map (F : Ob → Ob) (w : Box → Box)
        (hw : ∀ {b : Box} {U V : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing (w b) (F U) (F V))
        (hs : ∀ {ls ls' : List Box}, Congruence.Step ls ls' →
          Congruence.Step (ls.map w) (ls'.map w))
        (h : Rel f g) :
        Rel ⟨f.inside.map w, F f.dom, F f.cod⟩ ⟨g.inside.map w, F g.dom, F g.cod⟩ := by
      induction h with
      | refl => exact .refl _
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | step s hl hr =>
        have hl' := Typing.map F w hw hl
        have hr' := Typing.map F w hw hr
        simp only [List.map_append] at hl' hr' ⊢
        exact .step (hs s) hl' hr'

  end Rel

  /-- Arrows are a category up to the steps of the level. Identities are
  units and composition is associative on the nose, as lists append. -/
  instance category : ExtrinsicCategory Ob (Arrow Box) where
    toExtrinsicQuiver := quiver
    r := Rel
    iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩
    id X := ⟨id X, .id X⟩
    comp f g := ⟨comp f.val g.val (f.property.cod_eq.trans g.property.dom_eq.symm),
      f.property.comp g.property _⟩
    comp_congr {_ _ _ _ f' g _} hf hg := (Rel.comp_right hf g).trans (Rel.comp_left f' hg)
    id_comp f := by
      obtain ⟨⟨bs, X, Y⟩, hf⟩ := f
      obtain rfl := hf.dom_eq
      exact .refl _
    comp_id f := by
      obtain ⟨⟨bs, X, Y⟩, hf⟩ := f
      obtain rfl := hf.cod_eq
      simp only [comp, id, List.append_nil]
      exact .refl _
    assoc f g h := by
      simp only [comp, List.append_assoc]
      exact .refl _

  theorem rel_def {f g : Arrow Box} : f ≈ g ↔ Rel f g := Iff.rfl

  /-- The relation on typed arrows is the one on raw arrows: the setoid of
  each boundary is that of a subtype. -/
  theorem hom_rel_def {A B : Ob} {f g : Hom (Arrow Box) A B} : f ≈ g ↔ Rel f.val g.val := Iff.rfl

  @[simp] theorem id_val (X : Ob) : (ExtrinsicCategory.id X : Hom (Arrow Box) X X).val = id X :=
    rfl

  @[simp] theorem comp_inside {A B C : Ob} (f : Hom (Arrow Box) A B) (g : Hom (Arrow Box) B C) :
      (ExtrinsicCategory.comp f g).val.inside = f.val.inside ++ g.val.inside := rfl

end Arrow

/-- `cat` compares arrows of boxes on the nose: it has no step. -/
class Congruence.Discrete (Box : Type) [Congruence Box] : Prop where
  not_step {ls ls' : List Box} : ¬Congruence.Step ls ls'

/-- With no step, related arrows are equal. -/
theorem Arrow.Rel.eq {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]
    [Congruence.Discrete Box] {f g : Arrow Box} (h : Rel f g) : f = g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step s => exact absurd s Congruence.Discrete.not_step

end DisCoLean.Cat
