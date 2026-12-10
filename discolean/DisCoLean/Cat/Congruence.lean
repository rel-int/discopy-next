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

    /-- A step above an arrow is a step. -/
    theorem comp_right (h : Rel f f') (hf : f.Typing A B) (hg : g.Typing B C) :
        Rel ⟨f.inside ++ g.inside, f.dom, g.cod⟩ ⟨f'.inside ++ g.inside, f'.dom, g.cod⟩ := by
      induction h with
      | refl => exact .refl _
      | symm h ih => exact (ih (h.typing_iff.2 hf)).symm
      | trans h _ ih ih' => exact (ih hf).trans (ih' (h.typing_iff.1 hf))
      | @step pre ls ls' post X Y s hl hr =>
        have hY : Y = B := hf.cod_eq
        subst hY
        have hC : g.cod = C := hg.cod_eq
        subst hC
        have hg' : Typing ⟨g.inside, Y, g.cod⟩ Y g.cod := hg.self
        have hl' := Typing.append hl hg'
        have hr' := Typing.append hr hg'
        have e : ∀ m : List Box, pre ++ m ++ post ++ g.inside = pre ++ m ++ (post ++ g.inside) :=
          fun m => List.append_assoc _ _ _
        show Rel ⟨pre ++ ls ++ post ++ g.inside, X, g.cod⟩ ⟨pre ++ ls' ++ post ++ g.inside, X, g.cod⟩
        simp only [e] at hl' hr' ⊢
        exact .step s hl' hr'

    /-- A step below an arrow is a step. -/
    theorem comp_left (h : Rel g g') (hf : f.Typing A B) (hg : g.Typing B C) :
        Rel ⟨f.inside ++ g.inside, f.dom, g.cod⟩ ⟨f.inside ++ g'.inside, f.dom, g'.cod⟩ := by
      induction h with
      | refl => exact .refl _
      | symm h ih => exact (ih (h.typing_iff.2 hg)).symm
      | trans h _ ih ih' => exact (ih hg).trans (ih' (h.typing_iff.1 hg))
      | @step pre ls ls' post X Y s hl hr =>
        have hX : X = B := hg.dom_eq
        subst hX
        have hA : f.dom = A := hf.dom_eq
        subst hA
        have hf' : Typing ⟨f.inside, f.dom, X⟩ f.dom X := hf.self
        have hl' := Typing.append hf' hl
        have hr' := Typing.append hf' hr
        have e : ∀ m : List Box, f.inside ++ (pre ++ m ++ post) = f.inside ++ pre ++ m ++ post :=
          fun m => by simp only [List.append_assoc]
        show Rel ⟨f.inside ++ (pre ++ ls ++ post), f.dom, Y⟩ ⟨f.inside ++ (pre ++ ls' ++ post), f.dom, Y⟩
        simp only [e] at hl' hr' ⊢
        exact .step s hl' hr'

    /-- A step in a context is a step: related lists of boxes stay related
    between two typed lists. -/
    theorem context {pre as bs post : List Box} {W X Y Z : Ob} (hpre : Typing ⟨pre, W, X⟩ W X)
        (has : Typing ⟨as, X, Y⟩ X Y) (hpost : Typing ⟨post, Y, Z⟩ Y Z)
        (h : Rel ⟨as, X, Y⟩ ⟨bs, X, Y⟩) :
        Rel ⟨pre ++ as ++ post, W, Z⟩ ⟨pre ++ bs ++ post, W, Z⟩ :=
      comp_right (comp_left h hpre has) (hpre.append has) hpost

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
    comp_congr {_ _ _ f f' g g'} hf hg :=
      (Rel.comp_right hf f.property g.property).trans
        (Rel.comp_left hg f'.property g.property)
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
