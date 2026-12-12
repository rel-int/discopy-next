import DisCoLean.Cat.Arrow

/-!
# Rewrites: arrows up to local steps, with the proof as data

A level of the hierarchy compares its arrows up to local steps: a list of
consecutive boxes is replaced by another, anywhere in an arrow. `cat` has
none and compares arrows on the nose; `monoidal` has the interchange law on
layers.

A `Rewrite` is a proof that two arrows are related, as data: `rewrite.Rewrite`,
an `Arrow` one level up, whose objects are the arrows of the level and whose
boxes are `Rewrite.Layer`s, `rewrite.Layer` with one hole, i.e. a step in a
context `pre ≫ − ≫ post`. The typing, the identity, the composition and
the checker of arrows are reused as they stand. `Arrow.Rel` says that some
rewrite goes between two arrows, the rewrite forgotten: it is the
equivalence the steps generate, and arrows are a category up to it, whatever
the steps: the laws of `abc.Category` are proved here once, for every level.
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

namespace Rewrite

  /-- `rewrite.Layer` with one hole: a step of the level in the context
  `pre ≫ − ≫ post`, between `X` and `Y`, the boundary of the arrows it
  rewrites. -/
  structure Layer (Box : Type) {Ob : Type} [ExtrinsicQuiver Ob Box] [Congruence Box] where
    pre : List Box
    {ls ls' : List Box}
    step : Congruence.Step ls ls'
    post : List Box
    X : Ob
    Y : Ob

  namespace Layer

    variable {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]
      {c : Layer Box} {f g : Arrow Box} {A B C : Ob}

    /-- `Layer.dom`: the context with the hole filled by the domain of the step. -/
    def dom (c : Layer Box) : Arrow Box := ⟨c.pre ++ c.ls ++ c.post, c.X, c.Y⟩

    /-- `Layer.cod`: the context with the hole filled by the codomain of the step. -/
    def cod (c : Layer Box) : Arrow Box := ⟨c.pre ++ c.ls' ++ c.post, c.X, c.Y⟩

    /-- A layer rewrites its domain into its codomain, when both type. -/
    inductive Typing : Layer Box → Arrow Box → Arrow Box → Prop
      | mk {pre ls ls' post : List Box} {X Y : Ob} (s : Congruence.Step ls ls')
          (hl : Arrow.Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
          (hr : Arrow.Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y) :
          Typing ⟨pre, s, post, X, Y⟩ ⟨pre ++ ls ++ post, X, Y⟩ ⟨pre ++ ls' ++ post, X, Y⟩

    /-- The objects of rewrites are the arrows of the level. -/
    instance quiver : ExtrinsicQuiver (Arrow Box) (Layer Box) := ⟨Typing⟩

    theorem Typing.dom_eq (h : Typing c f g) : f = c.dom := by cases h; rfl

    theorem Typing.cod_eq (h : Typing c f g) : g = c.cod := by cases h; rfl

    /-- The two arrows a layer rewrites have the same type. -/
    theorem Typing.typing_iff (h : Typing c f g) : f.Typing A B ↔ g.Typing A B := by
      cases h with
      | mk _ hl hr =>
        constructor
        · intro h
          obtain rfl := h.dom_eq
          obtain rfl := h.cod_eq
          exact hr
        · intro h
          obtain rfl := h.dom_eq
          obtain rfl := h.cod_eq
          exact hl

    /-- The checks of `Layer.__init__`: both sides of the layer are arrows. -/
    instance checker [Checker Box] [DecidableEq Ob] : Checker (Layer Box) where
      dom := dom
      cod := cod
      check c := Checker.check c.dom && Checker.check c.cod
      typing_iff {c f g} := by
        constructor
        · intro h
          cases h with
          | mk s hl hr =>
            exact ⟨(Bool.and_eq_true _ _).mpr ⟨Checker.check_eq hl, Checker.check_eq hr⟩, rfl, rfl⟩
        · rintro ⟨h, rfl, rfl⟩
          obtain ⟨h, h'⟩ := (Bool.and_eq_true _ _).mp h
          cases c with
          | @mk pre ls ls' s post X Y =>
            exact .mk s (Checker.typing_of_check h) (Checker.typing_of_check h')

    /-- `Layer.dagger`: the step reversed, in the same context. -/
    def dagger (c : Layer Box) : Layer Box := ⟨c.pre, c.step.dagger, c.post, c.X, c.Y⟩

    @[simp] theorem dagger_dagger (c : Layer Box) : c.dagger.dagger = c := by
      cases c
      simp [dagger]

    theorem Typing.dagger (h : Typing c f g) : Typing c.dagger g f := by
      cases h with
      | mk s hl hr => exact .mk s.dagger hr hl

    /-- A layer below an arrow: the context grows on the left. -/
    def whiskerLeft (c : Layer Box) (bs : List Box) (A : Ob) : Layer Box :=
      ⟨bs ++ c.pre, c.step, c.post, A, c.Y⟩

    /-- A layer above an arrow: the context grows on the right. -/
    def whiskerRight (c : Layer Box) (bs : List Box) (B : Ob) : Layer Box :=
      ⟨c.pre, c.step, c.post ++ bs, c.X, B⟩

    theorem Typing.whiskerLeft {bs : List Box} (hb : Arrow.Typing ⟨bs, A, B⟩ A B)
        (h : Typing c f g) (hf : f.Typing B C) :
        Typing (c.whiskerLeft bs A) ⟨bs ++ f.inside, A, C⟩ ⟨bs ++ g.inside, A, C⟩ := by
      cases h with
      | @mk pre ls ls' post X Y s hl hr =>
        obtain rfl := hf.dom_eq
        obtain rfl := hf.cod_eq
        have e : ∀ m : List Box, bs ++ (pre ++ m ++ post) = bs ++ pre ++ m ++ post :=
          fun m => by simp only [List.append_assoc]
        dsimp only
        rw [e, e]
        exact .mk s (by simpa only [List.append_assoc] using Arrow.Typing.append hb hl)
          (by simpa only [List.append_assoc] using Arrow.Typing.append hb hr)

    theorem Typing.whiskerRight {bs : List Box} (h : Typing c f g) (hf : f.Typing A B)
        (hb : Arrow.Typing ⟨bs, B, C⟩ B C) :
        Typing (c.whiskerRight bs C) ⟨f.inside ++ bs, A, C⟩ ⟨g.inside ++ bs, A, C⟩ := by
      cases h with
      | @mk pre ls ls' post X Y s hl hr =>
        obtain rfl := hf.dom_eq
        obtain rfl := hf.cod_eq
        have e : ∀ m : List Box, pre ++ m ++ post ++ bs = pre ++ m ++ (post ++ bs) :=
          fun m => List.append_assoc _ _ _
        dsimp only
        rw [e, e]
        exact .mk s (by simpa only [List.append_assoc] using Arrow.Typing.append hl hb)
          (by simpa only [List.append_assoc] using Arrow.Typing.append hr hb)

    /-- A map of boxes along a map of objects and one of steps. -/
    def map {Ob' Box' : Type} [ExtrinsicQuiver Ob' Box'] [Congruence Box'] (F : Ob → Ob')
        (w : Box → Box')
        (hs : ∀ {ls ls' : List Box}, Congruence.Step ls ls' →
          Congruence.Step (ls.map w) (ls'.map w))
        (c : Layer Box) : Layer Box' :=
      ⟨c.pre.map w, hs c.step, c.post.map w, F c.X, F c.Y⟩

    theorem Typing.map {Ob' Box' : Type} [ExtrinsicQuiver Ob' Box'] [Congruence Box']
        (F : Ob → Ob') (w : Box → Box')
        (hw : ∀ {b : Box} {U V : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing (w b) (F U) (F V))
        (hs : ∀ {ls ls' : List Box}, Congruence.Step ls ls' →
          Congruence.Step (ls.map w) (ls'.map w))
        (h : Typing c f g) : Typing (c.map F w hs) (f.map F w) (g.map F w) := by
      cases h with
      | @mk pre ls ls' post X Y s hl hr =>
        have e : ∀ m : List Box,
            (pre ++ m ++ post).map w = pre.map w ++ m.map w ++ post.map w :=
          fun m => by simp only [List.map_append]
        show Typing _ ⟨(pre ++ ls ++ post).map w, F X, F Y⟩ ⟨(pre ++ ls' ++ post).map w, F X, F Y⟩
        rw [e, e]
        exact .mk (hs s) (by simpa only [List.map_append] using Arrow.Typing.map F w hw hl)
          (by simpa only [List.map_append] using Arrow.Typing.map F w hw hr)

  end Layer

end Rewrite

/-- `rewrite.Rewrite`: an arrow of layers, between the arrows of the level. -/
abbrev Rewrite (Box : Type) {Ob : Type} [ExtrinsicQuiver Ob Box] [Congruence Box] : Type :=
  Arrow (Rewrite.Layer Box)

namespace Rewrite

  variable {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box] {f g : Arrow Box} {A B C : Ob}

  /-- A typed rewrite: `testable.Hom`, on rewrites. -/
  abbrev Hom (Box : Type) {Ob : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]
      (f g : Arrow Box) : Type :=
    Arrow.Hom (Layer Box) f g

  /-- `Rewrite.dagger`: the layers reversed, each reversed. -/
  def dagger (r : Rewrite Box) : Rewrite Box := Arrow.dagger Layer.dagger r

  namespace Hom

    /-- `Rewrite.dagger`, typed. -/
    protected def dagger (r : Hom Box f g) : Hom Box g f :=
      Arrow.Hom.dagger Layer.dagger (fun h => Layer.Typing.dagger h) r

    /-- A rewrite below an arrow is typed layer by layer. -/
    theorem typing_whiskerLeft {cs : List (Layer Box)} {bs : List Box}
        (hb : Arrow.Typing ⟨bs, A, B⟩ A B) (hf : f.Typing B C) (h : Arrow.Typing ⟨cs, f, g⟩ f g) :
        Arrow.Typing ⟨cs.map (Layer.whiskerLeft · bs A), ⟨bs ++ f.inside, A, C⟩,
          ⟨bs ++ g.inside, A, C⟩⟩ ⟨bs ++ f.inside, A, C⟩ ⟨bs ++ g.inside, A, C⟩ := by
      induction cs generalizing f with
      | nil => cases h; exact .id _
      | cons c cs ih =>
        cases h with
        | cons hc hcs =>
          exact .cons (Layer.Typing.whiskerLeft hb hc hf)
            (ih ((Layer.Typing.typing_iff hc).1 hf) hcs)

    /-- A rewrite above an arrow is typed layer by layer. -/
    theorem typing_whiskerRight {cs : List (Layer Box)} {bs : List Box}
        (hf : f.Typing A B) (hb : Arrow.Typing ⟨bs, B, C⟩ B C) (h : Arrow.Typing ⟨cs, f, g⟩ f g) :
        Arrow.Typing ⟨cs.map (Layer.whiskerRight · bs C), ⟨f.inside ++ bs, A, C⟩,
          ⟨g.inside ++ bs, A, C⟩⟩ ⟨f.inside ++ bs, A, C⟩ ⟨g.inside ++ bs, A, C⟩ := by
      induction cs generalizing f with
      | nil => cases h; exact .id _
      | cons c cs ih =>
        cases h with
        | cons hc hcs =>
          exact .cons (Layer.Typing.whiskerRight hc hf hb)
            (ih ((Layer.Typing.typing_iff hc).1 hf) hcs)

    /-- The `whiskerLeft` of `abc.Precategory`: a rewrite below an arrow. -/
    protected def whiskerLeft {g g' : Arrow.Hom Box B C} (r : Hom Box g.val g'.val)
        (f : Arrow.Hom Box A B) : Hom Box (f.comp g).val (f.comp g').val :=
      ⟨⟨r.val.inside.map (Layer.whiskerLeft · f.val.inside A), (f.comp g).val, (f.comp g').val⟩, by
        rw [Arrow.Hom.comp_val, Arrow.Hom.comp_val]
        exact typing_whiskerLeft f.property.self g.property r.property.self⟩

    /-- The `whiskerRight` of `abc.Precategory`: a rewrite above an arrow. -/
    protected def whiskerRight {f f' : Arrow.Hom Box A B} (r : Hom Box f.val f'.val)
        (g : Arrow.Hom Box B C) : Hom Box (f.comp g).val (f'.comp g).val :=
      ⟨⟨r.val.inside.map (Layer.whiskerRight · g.val.inside C), (f.comp g).val, (f'.comp g).val⟩, by
        rw [Arrow.Hom.comp_val, Arrow.Hom.comp_val]
        exact typing_whiskerRight f.property g.property.self r.property.self⟩

    /-- A map of boxes that keeps their typing and their steps, along a map of
    objects, maps a rewrite layer by layer. -/
    protected def map {Ob' Box' : Type} [ExtrinsicQuiver Ob' Box'] [Congruence Box']
        (F : Ob → Ob') (w : Box → Box')
        (hw : ∀ {b : Box} {U V : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing (w b) (F U) (F V))
        (hs : ∀ {ls ls' : List Box}, Congruence.Step ls ls' →
          Congruence.Step (ls.map w) (ls'.map w))
        (r : Hom Box f g) : Hom Box' (f.map F w) (g.map F w) :=
      Arrow.Hom.map (Arrow.map F w) (Layer.map F w hs) (fun h => Layer.Typing.map F w hw hs h) r

  end Hom

end Rewrite

namespace Arrow

  variable {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]

  /-- Two arrows are related when some rewrite goes from one to the other:
  the equivalence the steps generate, the rewrite forgotten. -/
  def Rel (f g : Arrow Box) : Prop := Nonempty (Rewrite.Hom Box f g)

  namespace Rel

    variable {f g k : Arrow Box} {A B C : Ob}

    theorem refl (f : Arrow Box) : Rel f f := ⟨Hom.id f⟩

    theorem symm (h : Rel f g) : Rel g f := h.elim fun r => ⟨Rewrite.Hom.dagger r⟩

    theorem trans (h : Rel f g) (h' : Rel g k) : Rel f k :=
      h.elim fun r => h'.elim fun r' => ⟨r.comp r'⟩

    /-- A step, anywhere in a typed arrow: a rewrite of one layer. -/
    theorem step {pre ls ls' post : List Box} {X Y : Ob} (s : Congruence.Step ls ls')
        (hl : Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y) (hr : Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y) :
        Rel ⟨pre ++ ls ++ post, X, Y⟩ ⟨pre ++ ls' ++ post, X, Y⟩ :=
      ⟨Hom.box ⟨⟨pre, s, post, X, Y⟩, Rewrite.Layer.Typing.mk s hl hr⟩⟩

    theorem of_eq (h : f = g) : Rel f g := h ▸ refl f

    /-- Related arrows have the same types, by induction on the rewrite. -/
    theorem typing_iff (h : Rel f g) : f.Typing A B ↔ g.Typing A B := by
      obtain ⟨r⟩ := h
      induction r using Hom.induction with
      | id => exact Iff.rfl
      | cons c _ ih => exact (Rewrite.Layer.Typing.typing_iff c.property).trans ih

    /-- **Induction on the relation between typed arrows.** The relation is
    on raw arrows, as a program compares them. Between two arrows of the same
    type, every arrow the rewrite goes through has that type, by
    `typing_iff`: a proof by induction on the rewrite stays in
    `Hom Box A B`, and carries no typing. Reversal needs no case: a step is
    reversed by the dagger of its layer. -/
    @[elab_as_elim]
    theorem hom_induction {motive : ∀ {A B : Ob} (f g : Hom Box A B), Rel f.val g.val → Prop}
        (refl : ∀ {A B : Ob} (f : Hom Box A B), motive f f (.refl f.val))
        (trans : ∀ {A B : Ob} {f g k : Hom Box A B} (h : Rel f.val g.val)
          (h' : Rel g.val k.val), motive f g h → motive g k h' → motive f k (h.trans h'))
        (step : ∀ {pre ls ls' post : List Box} {X Y : Ob} (s : Congruence.Step ls ls')
          (hl : Typing ⟨pre ++ ls ++ post, X, Y⟩ X Y)
          (hr : Typing ⟨pre ++ ls' ++ post, X, Y⟩ X Y), motive ⟨_, hl⟩ ⟨_, hr⟩ (.step s hl hr))
        {A B : Ob} {f g : Hom Box A B} (h : Rel f.val g.val) : motive f g h := by
      suffices aux : ∀ {f g : Arrow Box} (r : Rewrite.Hom Box f g) {A B : Ob} (hf : f.Typing A B)
          (hg : g.Typing A B), motive ⟨f, hf⟩ ⟨g, hg⟩ ⟨r⟩ from
        h.elim fun r => aux r f.property g.property
      intro f g r
      induction r using Hom.induction with
      | id f => intro A B hf _; exact refl ⟨f, hf⟩
      | cons c r ih =>
        intro A B hf hg
        obtain ⟨c, hc⟩ := c
        cases hc with
        | @mk pre ls ls' post X Y s hl hr =>
          obtain rfl := hf.dom_eq
          obtain rfl := hf.cod_eq
          exact trans (Rel.step s hl hr) ⟨r⟩ (step s hl hr) (ih hr hg)

    /-- A rewrite above an arrow is a rewrite. -/
    theorem comp_right {f f' : Hom Box A B} (h : Rel f.val f'.val) (g : Hom Box B C) :
        Rel (f.comp g).val (f'.comp g).val :=
      h.elim fun r => ⟨Rewrite.Hom.whiskerRight r g⟩

    /-- A rewrite below an arrow is a rewrite. -/
    theorem comp_left (f : Hom Box A B) {g g' : Hom Box B C} (h : Rel g.val g'.val) :
        Rel (f.comp g).val (f.comp g').val :=
      h.elim fun r => ⟨Rewrite.Hom.whiskerLeft r f⟩

    /-- A map of boxes that keeps their typing and their steps, along a map of
    objects, keeps the relation: it maps the rewrite. -/
    theorem map {Ob' Box' : Type} [ExtrinsicQuiver Ob' Box'] [Congruence Box']
        (F : Ob → Ob') (w : Box → Box')
        (hw : ∀ {b : Box} {U V : Ob}, ExtrinsicQuiver.Typing b U V →
          ExtrinsicQuiver.Typing (w b) (F U) (F V))
        (hs : ∀ {ls ls' : List Box}, Congruence.Step ls ls' →
          Congruence.Step (ls.map w) (ls'.map w))
        {f g : Hom Box A B} (h : Rel f.val g.val) :
        Rel (f.map F w hw).val (g.map F w hw).val := by
      rw [Hom.val_map, Hom.val_map]
      exact h.elim fun r => ⟨Rewrite.Hom.map F w hw hs r⟩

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

/-- With no step, a rewrite has no layer: related arrows are equal. -/
theorem Arrow.Rel.eq {Ob Box : Type} [ExtrinsicQuiver Ob Box] [Congruence Box]
    [Congruence.Discrete Box] {f g : Arrow Box} (h : Rel f g) : f = g := by
  obtain ⟨r⟩ := h
  induction r using Arrow.Hom.induction with
  | id => rfl
  | cons c _ ih =>
    refine Eq.trans ?_ ih
    obtain ⟨c, hc⟩ := c
    cases hc with
    | mk s _ _ =>
      cases s with
      | forward s => exact (Congruence.Discrete.not_generator (Box := Box)).elim s
      | backward s => exact (Congruence.Discrete.not_generator (Box := Box)).elim s

end DisCoLean.Cat
