import DisCoLean.Monoidal.Congruence
import DisCoLean.Monoidal.Functor

/-!
# Coherence: monoidal diagrams are the free monoidal category

`eval` is the functor from the free monoidal category to diagrams that sends a
box to itself, and `quote` reads a diagram back: a layer is the tensor of its
components and a diagram the composite of its layers. They are inverse up to
the relations, so `eval` presents an equivalence of categories, as `Cat.free`.

Every statement is about typed terms and typed diagrams, `Free.Hom` and
`Diagram.Hom`, and each proof is an induction that stays in them:

* `Diagram.Hom.quote_congr`, on the relation between typed diagrams
  (`Cat.Arrow.Rel.hom_induction`): an interchange read back is an instance of
  bifunctoriality;
* `quote_eval`, on a typed term (`Free.Hom.induction`): reading back sends the
  composition and the tensor of diagrams to those of terms, up to the axioms;
* `eval_quote`, on a typed diagram (`Cat.Arrow.Hom.induction`): a layer read
  back as a tensor of its components evaluates to itself, a box at a time by
  interchange.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature}

section coherence

  variable [DecidableEq S.Ob] [Free.Axioms S]

  /-- A box, as a typed diagram. -/
  def box (b : S.Box) : Diagram.Hom S (Ty S) (S.dom b) (S.cod b) := Diagram.Hom.box b

  /-- The functor of DisCoPy that is the identity on boxes. -/
  def evalFunctor (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      Functor S (Diagram S (Ty S)) :=
    Functor.mk (MonoidHom.id _) box

  /-- `Functor.__call__` of the identity on boxes is `Free.toDiagram`, by
  induction on the typed term. -/
  theorem Free.map_evalFunctor {A B : Ty S} (t : Free.Hom S A B) :
      ((evalFunctor S).map t).val = t.val.toDiagram := by
    induction t using Free.Hom.induction with
    | id A => exact congrArg Subtype.val (Functor.map_id A)
    | box b => exact congrArg Subtype.val (Functor.map_box b)
    | comp f g ihf ihg =>
      rw [Functor.map_comp]
      show Cat.Arrow.mk (((evalFunctor S).map f).val.inside ++ ((evalFunctor S).map g).val.inside)
        ((evalFunctor S).map f).val.dom ((evalFunctor S).map g).val.cod = _
      rw [ihf, ihg]
      rfl
    | tensor f g ihf ihg =>
      rw [Functor.map_tensor]
      refine (Diagram.Hom.tensor_eq ((evalFunctor S).map f) ((evalFunctor S).map g)).symm.trans ?_
      rw [ihf, ihg]
      rfl

  /-! ### Reading back -/

  omit [DecidableEq S.Ob] in
  /-- A type is an identity, a box is itself. -/
  def Layer.Component.quote : Layer.Component S (Ty S) → Free S
    | .plumbing X => .id X
    | .box b => .box b

  omit [DecidableEq S.Ob] in
  /-- A layer is the tensor of its components. -/
  def Layer.quote (l : Layer S (Ty S)) : Free S := l.inside.foldr (.tensor ·.quote ·) (.id 1)

  /-- A diagram is the composite of its layers. -/
  def Diagram.quote (f : Diagram S (Ty S)) : Free S :=
    f.inside.foldr (.comp ·.quote ·) (.id f.cod)

  omit [DecidableEq S.Ob] [Free.Axioms S] in
  theorem Layer.Component.Typing.quote {c : Layer.Component S (Ty S)} {X Y : Ty S}
      (h : c.Typing X Y) : c.quote.Typing X Y := by
    cases h with
    | plumbing X => exact .id X
    | box b => exact .box b

  omit [DecidableEq S.Ob] [Free.Axioms S] in
  theorem Layer.Typing.quote {l : Layer S (Ty S)} {X Y : Ty S} (h : l.Typing X Y) :
      l.quote.Typing X Y := by
    induction h with
    | nil => exact .id 1
    | cons hc _ ih => exact .tensor hc.quote ih

  omit [Free.Axioms S] in
  /-- Reading back keeps the typing, by induction on the derivation. -/
  theorem Diagram.Typing.quote {f : Diagram S (Ty S)} {A B : Ty S} (h : Cat.Arrow.Typing f A B) :
      (Diagram.quote f).Typing A B := by
    induction h with
    | id X => exact .id X
    | cons hl _ ih => exact .comp hl.2.quote ih

  /-- A word read back, typed by its own boundary. -/
  def Layer.quoteSelf (l : Layer S (Ty S)) : Free.Hom S l.dom l.cod :=
    ⟨l.quote, (Layer.typing_self l).quote⟩

  /-- A typed layer read back. -/
  protected def Layer.Hom.quote {A B : Ty S} (l : Layer.Hom S (Ty S) A B) : Free.Hom S A B :=
    ⟨l.val.quote, l.property.2.quote⟩

  namespace Diagram.Hom

    variable {A B C : Ty S}

    /-- A typed diagram read back. -/
    protected def quote (f : Diagram.Hom S (Ty S) A B) : Free.Hom S A B :=
      ⟨Diagram.quote f.val, Diagram.Typing.quote f.property⟩

    omit [Free.Axioms S] in
    @[simp] theorem quote_val (f : Diagram.Hom S (Ty S) A B) :
        f.quote.val = Diagram.quote f.val := rfl

    omit [Free.Axioms S] in
    theorem quote_id (X : Ty S) :
        Hom.quote (Cat.Arrow.Hom.id X : Diagram.Hom S (Ty S) X X) = Free.Hom.id X := rfl

    omit [Free.Axioms S] in
    /-- A layer then a diagram reads back as the layer then the reading. -/
    theorem quote_cons (l : Layer.Hom S (Ty S) A B) (f : Diagram.Hom S (Ty S) B C) :
        Hom.quote (Cat.Arrow.Hom.cons l f) = l.quote.comp f.quote := by
      have e : Diagram.quote f.val = f.val.inside.foldr (.comp ·.quote ·) (.id C) := by
        rw [Diagram.quote, f.property.cod_eq]
      refine Subtype.ext ?_
      show _ = Free.comp l.val.quote (Diagram.quote f.val)
      rw [e]
      rfl

  end Diagram.Hom

  /-! ### Reading a layer back

  `Layer.normalise` tensors types and drops the empty one: read back, these
  are the axioms `tensor_unitality` and `tensor_unit`. -/

  namespace Layer

    omit [DecidableEq S.Ob] in
    /-- The concatenation of two words is their tensor. -/
    theorem quote_append (as bs : List (Component S (Ty S))) :
        Free.Rel (Layer.quote ⟨as ++ bs⟩) (.tensor (Layer.quote ⟨as⟩) (Layer.quote ⟨bs⟩)) := by
      induction as with
      | nil => exact .symm (.one_tensor _)
      | cons c as ih => exact .trans (.tensor_congr (.refl _) ih) (.symm (.tensor_assoc _ _ _))

    omit [DecidableEq S.Ob] in
    theorem quote_push (X : Ty S) (ds : List (Component S (Ty S))) :
        Free.Rel (Layer.quote ⟨Layer.push X ds⟩) (.tensor (.id X) (Layer.quote ⟨ds⟩)) := by
      cases ds with
      | nil => exact .refl _
      | cons d ds =>
        cases d with
        | box b => exact .refl _
        | plumbing Y =>
          exact .trans (.tensor_congr (.symm (.tensor_id X Y)) (.refl _)) (.tensor_assoc _ _ _)

    /-- A word and its normal form are the same term, by induction on the word. -/
    theorem quote_normalise (cs : List (Component S (Ty S))) :
        Free.Rel (Layer.quote ⟨normalise cs⟩) (Layer.quote ⟨cs⟩) := by
      induction cs with
      | nil => exact .refl _
      | cons c cs ih =>
        cases c with
        | box b => exact .tensor_congr (.refl _) ih
        | plumbing X =>
          rw [normalise]
          split
          · rename_i h
            subst h
            exact .trans ih (.symm (.one_tensor _))
          · exact .trans (quote_push X _) (.tensor_congr (.refl _) ih)

    theorem quote_whisker (X : Ty S) (l : Layer S (Ty S)) (Y : Ty S) :
        Free.Rel (l.whisker X Y).quote (.tensor (.id X) (.tensor l.quote (.id Y))) :=
      .trans (quote_normalise _) <| .tensor_congr (.refl _) <|
        .trans (quote_append l.inside [.ty Y]) (.tensor_congr (.refl _) (.tensor_one _))

    theorem quote_whisker_right (l : Layer S (Ty S)) (Y : Ty S) :
        Free.Rel (l.whisker 1 Y).quote (.tensor l.quote (.id Y)) :=
      .trans (quote_whisker 1 l Y) (.one_tensor _)

    theorem quote_whisker_left (X : Ty S) (l : Layer S (Ty S)) :
        Free.Rel (l.whisker X 1).quote (.tensor (.id X) l.quote) :=
      .trans (quote_whisker X l 1) (.tensor_congr (.refl _) (.tensor_one _))

    theorem quote_tensor (l m : Layer S (Ty S)) :
        Free.Rel (l.tensor m).quote (.tensor l.quote m.quote) :=
      .trans (quote_normalise _) (quote_append _ _)

    /-- An interchange read back is an instance of `bifunctoriality`. -/
    theorem Interchange.quote {ls ls' : List (Layer S (Ty S))} (h : Interchange ls ls')
        (t : Free S) :
        Free.Rel (ls.foldr (.comp ·.quote ·) t) (ls'.foldr (.comp ·.quote ·) t) := by
      cases h with
      | left l m =>
        have hl := (typing_self l).quote
        have hm := (typing_self m).quote
        have e : Free.Rel (l.tensor m).quote
            (.comp (l.whisker 1 m.dom).quote (m.whisker l.cod 1).quote) :=
          calc Free.Rel (l.tensor m).quote (.tensor l.quote m.quote) := quote_tensor l m
            Free.Rel _ (.tensor (.comp l.quote (.id l.cod)) (.comp (.id m.dom) m.quote)) :=
              .tensor_congr (.symm (.comp_id hl)) (.symm (.id_comp hm))
            Free.Rel _ (.comp (.tensor l.quote (.id m.dom)) (.tensor (.id l.cod) m.quote)) :=
              .tensor_comp hl (.id _) (.id _) hm
            Free.Rel _ (.comp (l.whisker 1 m.dom).quote (m.whisker l.cod 1).quote) :=
              .comp_congr (.symm (quote_whisker_right l _)) (.symm (quote_whisker_left _ m))
        exact .trans (.comp_congr e (.refl t)) (.assoc _ _ _)
      | right l m =>
        have hl := (typing_self l).quote
        have hm := (typing_self m).quote
        have e : Free.Rel (l.tensor m).quote
            (.comp (m.whisker l.dom 1).quote (l.whisker 1 m.cod).quote) :=
          calc Free.Rel (l.tensor m).quote (.tensor l.quote m.quote) := quote_tensor l m
            Free.Rel _ (.tensor (.comp (.id l.dom) l.quote) (.comp m.quote (.id m.cod))) :=
              .tensor_congr (.symm (.id_comp hl)) (.symm (.comp_id hm))
            Free.Rel _ (.comp (.tensor (.id l.dom) m.quote) (.tensor l.quote (.id m.cod))) :=
              .tensor_comp (.id _) hl hm (.id _)
            Free.Rel _ (.comp (m.whisker l.dom 1).quote (l.whisker 1 m.cod).quote) :=
              .comp_congr (.symm (quote_whisker_left _ m)) (.symm (quote_whisker_right l _))
        exact .trans (.comp_congr e (.refl t)) (.assoc _ _ _)

  end Layer

  /-! ### Reading a diagram back -/

  namespace Diagram

    omit [DecidableEq S.Ob] in
    theorem quote_foldr_congr (ls : List (Layer S (Ty S))) {t u : Free S} (h : Free.Rel t u) :
        Free.Rel (ls.foldr (.comp ·.quote ·) t) (ls.foldr (.comp ·.quote ·) u) := by
      induction ls with
      | nil => exact h
      | cons l ls ih => exact .comp_congr (.refl _) ih

    namespace Hom

      variable {A B C D : Ty S}

      /-- Reading a composite back gives the composite, up to associativity:
      by induction on the first diagram. -/
      theorem quote_comp (f : Hom S (Ty S) A B) (g : Hom S (Ty S) B C) :
          Hom.quote (f.comp g) ≈ f.quote.comp g.quote := by
        induction f using Cat.Arrow.Hom.induction with
        | id X =>
          rw [Cat.Arrow.Hom.id_comp]
          exact .symm (.id_comp g.quote.property)
        | cons l f ih =>
          rw [Cat.Arrow.Hom.cons_comp, quote_cons, quote_cons]
          exact .trans (.comp_congr (.refl _) (ih g)) (.symm (.assoc _ _ _))

      /-- Layers then layers read back as the composite of their readings. -/
      theorem quote_foldr (f : Hom S (Ty S) A B) (g : Hom S (Ty S) B C) :
          Free.Rel (f.val.inside.foldr (.comp ·.quote ·)
              (g.val.inside.foldr (.comp ·.quote ·) (.id C)))
            (.comp (Diagram.quote f.val) (Diagram.quote g.val)) := by
        have e : Free.Rel (Diagram.quote (f.comp g).val)
            (.comp (Diagram.quote f.val) (Diagram.quote g.val)) := quote_comp f g
        rwa [Cat.Arrow.Hom.comp_val, show Diagram.quote ⟨f.val.inside ++ g.val.inside, A, C⟩ =
          f.val.inside.foldr (.comp ·.quote ·) (g.val.inside.foldr (.comp ·.quote ·) (.id C)) from
          List.foldr_append ..] at e

      omit [Free.Axioms S] in
      theorem whisker_cons (X : Ty S) (l : Layer.Hom S (Ty S) A B) (f : Hom S (Ty S) B C)
          (Y : Ty S) :
          Hom.whisker X (Cat.Arrow.Hom.cons l f) Y =
            Cat.Arrow.Hom.cons (l.whisker X Y) (f.whisker X Y) := rfl

      /-- Reading a whiskered diagram back whiskers its term: by induction on
      the diagram, a layer at a time by `bifunctoriality`. The two sides have
      equal types, by associativity of the tensor of types. -/
      theorem quote_whisker (X : Ty S) (f : Hom S (Ty S) A B) (Y : Ty S) :
          (f.whisker X Y).quote ≈ ((Free.Hom.id X).tensor (f.quote.tensor (Free.Hom.id Y))).cast
            (mul_assoc X A Y).symm (mul_assoc X B Y).symm := by
        induction f using Cat.Arrow.Hom.induction with
        | id A =>
          show Free.Rel (.id (X * A * Y)) (.tensor (.id X) (.tensor (.id A) (.id Y)))
          refine .symm (.trans (.tensor_congr (.refl _) (.tensor_id A Y)) ?_)
          exact .trans (.tensor_id X (A * Y)) (.of_eq (by rw [← mul_assoc]))
        | cons l f ih =>
          have hQl := (Layer.Hom.quote l).property
          have hQf := (Hom.quote f).property
          rw [whisker_cons, quote_cons, quote_cons]
          calc Free.Rel (.comp (l.val.whisker X Y).quote (Diagram.quote (Hom.whisker X f Y).val))
                (.comp (.tensor (.id X) (.tensor l.val.quote (.id Y)))
                  (.tensor (.id X) (.tensor (Diagram.quote f.val) (.id Y)))) :=
              .comp_congr (Layer.quote_whisker X l.val Y) ih
            Free.Rel _ (.tensor (.comp (.id X) (.id X))
                (.comp (.tensor l.val.quote (.id Y)) (.tensor (Diagram.quote f.val) (.id Y)))) :=
              .symm (.tensor_comp (.id X) (.id X) (.tensor hQl (.id Y)) (.tensor hQf (.id Y)))
            Free.Rel _ (.tensor (.id X)
                (.tensor (.comp l.val.quote (Diagram.quote f.val)) (.comp (.id Y) (.id Y)))) :=
              .tensor_congr (.id_comp (.id X)) (.symm (.tensor_comp hQl hQf (.id Y) (.id Y)))
            Free.Rel _ (.tensor (.id X)
                (.tensor (.comp l.val.quote (Diagram.quote f.val)) (.id Y))) :=
              .tensor_congr (.refl _) (.tensor_congr (.refl _) (.id_comp (.id Y)))

      theorem quote_whisker_right (f : Hom S (Ty S) A B) (Y : Ty S) :
          (f.whisker_right Y).quote ≈ f.quote.tensor (Free.Hom.id Y) := by
        have e : Free.Rel (Diagram.quote (Hom.whisker 1 f Y).val)
            (.tensor (.id 1) (.tensor (Diagram.quote f.val) (.id Y))) := quote_whisker 1 f Y
        have hv : (Hom.whisker 1 f Y).val = (f.whisker_right Y).val := by
          simp only [whisker_val, whisker_right_val, one_mul]
        rw [hv] at e
        exact .trans e (.one_tensor _)

      theorem quote_whisker_left (X : Ty S) (f : Hom S (Ty S) A B) :
          (f.whisker_left X).quote ≈ (Free.Hom.id X).tensor f.quote := by
        have e : Free.Rel (Diagram.quote (Hom.whisker X f 1).val)
            (.tensor (.id X) (.tensor (Diagram.quote f.val) (.id 1))) := quote_whisker X f 1
        have hv : (Hom.whisker X f 1).val = (f.whisker_left X).val := by
          simp only [whisker_val, whisker_left_val, mul_one]
        rw [hv] at e
        exact .trans e (.tensor_congr (.refl _) (.tensor_one _))

      /-- Reading a tensor back gives the tensor: `f ⊗ g` is `f ⊗ C` then
      `B ⊗ g`, by `bifunctoriality`. -/
      theorem quote_tensor (f : Hom S (Ty S) A B) (g : Hom S (Ty S) C D) :
          (f.tensor g).quote ≈ f.quote.tensor g.quote :=
        Free.Rel.trans (quote_comp (f.whisker_right C) (g.whisker_left B)) <|
          .trans (.comp_congr (quote_whisker_right f C) (quote_whisker_left B g)) <|
          .trans (.symm (.tensor_comp f.quote.property (.id B) (.id C) g.quote.property)) <|
          .tensor_congr (.comp_id f.quote.property) (.id_comp g.quote.property)

    end Hom

  end Diagram

  /-- A term is related to the reading of its diagram, by induction on the
  typed term. -/
  theorem quote_eval {A B : Ty S} (t : Free.Hom S A B) :
      (t.toDiagram : Diagram.Hom S (Ty S) A B).quote ≈ t := by
    induction t using Free.Hom.induction with
    | id A => exact Free.Rel.refl _
    | box b => exact .trans (.comp_congr (.tensor_one _) (.refl _)) (.comp_id (.box b))
    | comp f g ihf ihg =>
      rw [Free.Hom.toDiagram_comp]
      exact .trans (Diagram.Hom.quote_comp _ _) (.comp_congr ihf ihg)
    | tensor f g ihf ihg =>
      rw [Free.Hom.toDiagram_tensor]
      exact .trans (Diagram.Hom.quote_tensor _ _) (.tensor_congr ihf ihg)

  /-! ### An axiom of the level, as diagrams

  An axiom relates the diagrams of its two sides, in any context, and the
  readings of those diagrams: the steps of the level are its axioms. -/

  namespace Diagram

    variable {A B : Ty S}

    /-- An axiom holds of the diagrams of its two sides, whiskered. -/
    theorem rel_ax_whisker {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u) (X Y : Ty S) :
        Hom.whisker X (t.toDiagram : Hom S (Ty S) A B) Y ≈ Hom.whisker X u.toDiagram Y := by
      have e := Cat.Arrow.Rel.step (pre := []) (post := []) (X := X * A * Y) (Y := X * B * Y)
        (show Cat.Congruence.Step _ _ from .forward (Layer.Step.ax (P := Ty S) X Y h))
        (by rw [List.nil_append, List.append_nil]
            exact (Hom.whisker X (t.toDiagram : Hom S (Ty S) A B) Y).property)
        (by rw [List.nil_append, List.append_nil]
            exact (Hom.whisker X (u.toDiagram : Hom S (Ty S) A B) Y).property)
      simp only [List.nil_append, List.append_nil] at e
      exact e

    /-- An axiom holds of the diagrams of its two sides. -/
    theorem rel_ax {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u) :
        (t.toDiagram : Hom S (Ty S) A B) ≈ u.toDiagram := by
      have e : Cat.Arrow.Rel (Hom.whisker 1 (t.toDiagram : Hom S (Ty S) A B) 1).val
          (Hom.whisker 1 (u.toDiagram : Hom S (Ty S) A B) 1).val := rel_ax_whisker h 1 1
      rw [Hom.whisker_one_one, Hom.whisker_one_one] at e
      exact e

    /-- An axiom whiskered, read back, is the axiom between two identities. -/
    theorem quote_ax_whisker {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u) (X Y : Ty S) :
        (Hom.whisker X (t.toDiagram : Hom S (Ty S) A B) Y).quote ≈
          (Hom.whisker X (u.toDiagram : Hom S (Ty S) A B) Y).quote :=
      Free.Rel.trans (Hom.quote_whisker X t.toDiagram Y) <|
        .trans (.tensor_congr (.refl _) (.tensor_congr
          (.trans (quote_eval t) (.trans (.ax h) (.symm (quote_eval u)))) (.refl _)))
          (.symm (Hom.quote_whisker X u.toDiagram Y))

    /-- Related diagrams read back as related terms: by induction on the
    relation between typed diagrams, an interchange anywhere in a diagram
    being `bifunctoriality` and an axiom of the level itself. -/
    theorem Hom.quote_congr {f g : Hom S (Ty S) A B} (h : f ≈ g) : f.quote ≈ g.quote := by
      induction h using Cat.Arrow.Rel.hom_induction with
      | refl => exact Free.Rel.refl _
      | trans _ _ ih ih' => exact .trans ih ih'
      | @step pre ls ls' post X Y s hl hr =>
        show Free.Rel ((pre ++ ls ++ post).foldr (.comp ·.quote ·) (.id Y))
          ((pre ++ ls' ++ post).foldr (.comp ·.quote ·) (.id Y))
        simp only [List.foldr_append]
        refine quote_foldr_congr pre ?_
        have forward : ∀ {ms ms' : List (Layer S (Ty S))}
            (s : Cat.Congruence.Generator ms ms')
            (hl : Cat.Arrow.Typing ⟨pre ++ ms ++ post, X, Y⟩ X Y)
            (hr : Cat.Arrow.Typing ⟨pre ++ ms' ++ post, X, Y⟩ X Y),
            Free.Rel (ms.foldr (.comp ·.quote ·) (post.foldr (.comp ·.quote ·) (.id Y)))
              (ms'.foldr (.comp ·.quote ·) (post.foldr (.comp ·.quote ·) (.id Y))) := by
          intro ms ms' s hl hr
          cases s with
          | interchange s => exact Layer.Interchange.quote s _
          | merge s =>
            cases s with
            | merge p q h =>
              simp only [Layer.ofPlumbing_ty, List.nil_append]
              exact .refl _
          | slide s =>
            cases s with
            | slide b h =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              simp only [Layer.ofPlumbing_ty, List.nil_append]
              exact .refl _
          | @ax A B t u X' Y' h =>
            have hT := (Hom.whisker X' (t.toDiagram : Hom S (Ty S) A B) Y').property
            have hU := (Hom.whisker X' (u.toDiagram : Hom S (Ty S) A B) Y').property
            by_cases hn : (t.val.toDiagram : Diagram S (Ty S)).inside = [] ∧
                (u.val.toDiagram : Diagram S (Ty S)).inside = []
            · rw [hn.1, hn.2]
              exact .refl _
            · have hpost : Cat.Arrow.Typing ⟨post, X' * B * Y', Y⟩ (X' * B * Y') Y := by
                by_cases h1 : (t.val.toDiagram : Diagram S (Ty S)).inside = []
                · exact typing_post (by simpa using fun h2 => hn ⟨h1, h2⟩) hU hr
                · exact typing_post (by simpa using h1) hT hl
              exact (Hom.quote_foldr (Hom.whisker X' t.toDiagram Y') ⟨_, hpost⟩).trans <| .trans
                (.comp_congr (quote_ax_whisker h X' Y') (.refl _))
                (Hom.quote_foldr (Hom.whisker X' u.toDiagram Y') ⟨_, hpost⟩).symm
        cases s with
        | forward s => exact forward s hl hr
        | backward s => exact (forward s hr hl).symm

  end Diagram

  /-! ### Evaluating a layer read back

  A word, read back as the tensor of its components, evaluates to the layer
  of its normal form, or to the identity when it has no box: a type at a time
  on the nose, and a box at a time by interchange. -/

  namespace Layer

    /-- The diagram of a word: one layer, or none when the word has no box. -/
    def toDiagram (l : Layer S (Ty S)) : Diagram S (Ty S) :=
      if l.boxes.isEmpty then Diagram.id l.dom else ⟨[⟨normalise l.inside⟩], l.dom, l.cod⟩

    omit [Free.Axioms S] in
    theorem toDiagram_of_isEmpty {l : Layer S (Ty S)} (h : l.boxes.isEmpty = true) :
        l.toDiagram = Diagram.id l.dom := by
      simp only [toDiagram, h, ↓reduceIte]

    omit [Free.Axioms S] in
    theorem toDiagram_of_not_isEmpty {l : Layer S (Ty S)} (h : ¬l.boxes.isEmpty = true) :
        l.toDiagram = ⟨[⟨normalise l.inside⟩], l.dom, l.cod⟩ := by
      simp [toDiagram, h]

    omit [Free.Axioms S] in
    theorem toDiagram_typing (l : Layer S (Ty S)) : Cat.Arrow.Typing l.toDiagram l.dom l.cod := by
      by_cases h : l.boxes.isEmpty = true
      · rw [toDiagram_of_isEmpty h, ← dom_eq_cod_of_boxes_eq_nil (List.isEmpty_iff.1 h)]
        exact .id _
      · rw [toDiagram_of_not_isEmpty h]
        exact .cons (typing_normalise fun e => h (List.isEmpty_iff.2 e)) (.id _)

    omit [Free.Axioms S] in
    /-- The diagram of a layer is the layer. -/
    theorem toDiagram_of_valid {l : Layer S (Ty S)} (h : l.valid) :
        l.toDiagram = ⟨[l], l.dom, l.cod⟩ := by
      rw [toDiagram_of_not_isEmpty fun e => h.2 (List.isEmpty_iff.1 e), h.1]

    omit [Free.Axioms S] in
    /-- The diagram of a word, typed by its own boundary. -/
    def toDiagramSelf (l : Layer S (Ty S)) : Diagram.Hom S (Ty S) l.dom l.cod :=
      ⟨l.toDiagram, toDiagram_typing l⟩

    omit [Free.Axioms S] in
    /-- A type beside the diagram of a word is the diagram of the longer word. -/
    theorem id_tensor_toDiagram (X : Ty S) (cs : List (Component S (Ty S))) :
        Diagram.tensor (Diagram.id X) (toDiagram ⟨cs⟩) = toDiagram ⟨.plumbing X :: cs⟩ := by
      have hb : boxes ⟨.plumbing X :: cs⟩ = boxes ⟨cs⟩ := by simp [boxes, Component.isBox]
      have hd : dom ⟨.plumbing X :: cs⟩ = X * dom ⟨cs⟩ := List.prod_cons
      have hc : cod ⟨.plumbing X :: cs⟩ = X * cod ⟨cs⟩ := List.prod_cons
      by_cases h : (boxes ⟨cs⟩).isEmpty = true
      · rw [toDiagram_of_isEmpty h, toDiagram_of_isEmpty (hb ▸ h), hd]
        exact Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (Cat.Arrow.Hom.id (dom ⟨cs⟩))
      · rw [toDiagram_of_not_isEmpty h, toDiagram_of_not_isEmpty (hb ▸ h), hd, hc]
        refine (Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (Cat.Arrow.Hom.box
          (⟨⟨normalise cs⟩, typing_normalise fun e => h (List.isEmpty_iff.2 e)⟩ :
            Layer.Hom S (Ty S) (dom ⟨cs⟩) (cod ⟨cs⟩)))).trans ?_
        show Cat.Arrow.mk [Layer.whisker X ⟨normalise cs⟩ 1] _ _ = _
        rw [whisker_left_normalise]
        rfl

    /-- A box beside the diagram of a word is the diagram of the longer word,
    by interchange when the word has a box. -/
    theorem box_tensor_toDiagram (b : S.Box) (cs : List (Component S (Ty S))) :
        Cat.Arrow.Rel (Diagram.tensor (Diagram.box b) (toDiagram ⟨cs⟩))
          (toDiagram ⟨.box b :: cs⟩) := by
      have hd : dom ⟨.box b :: cs⟩ = S.dom b * dom ⟨cs⟩ := List.prod_cons
      have hc : cod ⟨.box b :: cs⟩ = S.cod b * cod ⟨cs⟩ := List.prod_cons
      have hb : ¬(boxes ⟨.box b :: cs⟩).isEmpty = true := by simp [boxes, Component.isBox]
      rw [toDiagram_of_not_isEmpty hb, hd, hc]
      by_cases h : (boxes ⟨cs⟩).isEmpty = true
      · have e := dom_eq_cod_of_boxes_eq_nil (List.isEmpty_iff.1 h)
        have hw : Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩) = ⟨normalise (.box b :: cs)⟩ := by
          refine congrArg Layer.mk ?_
          show normalise (Component.ty 1 :: ([Component.box b] ++ [Component.ty (dom ⟨cs⟩)])) =
            normalise ([Component.box b] ++ cs)
          rw [Component.ty_one, normalise_cons_one]
          exact normalise_append_congr rfl
            (normalise_eq_of_boxes_eq_nil (List.isEmpty_iff.1 h)).symm
        rw [toDiagram_of_isEmpty h, show Diagram.tensor (Diagram.box b) (Diagram.id (dom ⟨cs⟩)) = _
          from Diagram.Hom.tensor_eq (Diagram.Hom.box b) (Cat.Arrow.Hom.id (dom ⟨cs⟩)), ← e]
        refine .of_eq ?_
        show Cat.Arrow.mk [Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩)] _ _ = _
        rw [hw]
        rfl
      · have hm := typing_normalise (S := S) (cs := cs) fun e => h (List.isEmpty_iff.2 e)
        have ht : (⟨[.box b]⟩ : Layer S (Ty S)).tensor ⟨normalise cs⟩ =
            ⟨normalise (.box b :: cs)⟩ :=
          congrArg Layer.mk (normalise_append_normalise [.box b] cs)
        have r : Cat.Arrow.Rel
            (⟨[(⟨[.box b]⟩ : Layer S (Ty S)).tensor ⟨normalise cs⟩], S.dom b * dom ⟨cs⟩,
              S.cod b * cod ⟨cs⟩⟩ : Diagram S (Ty S))
            ⟨[Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩), Layer.whisker (S.cod b) ⟨normalise cs⟩ 1],
              S.dom b * dom ⟨cs⟩, S.cod b * cod ⟨cs⟩⟩ :=
          Diagram.rel_tensor_left (Layer.Hom.box b) ⟨⟨normalise cs⟩, hm⟩
        rw [ht] at r
        rw [toDiagram_of_not_isEmpty h,
          show Diagram.tensor (Diagram.box b) ⟨[⟨normalise cs⟩], dom ⟨cs⟩, cod ⟨cs⟩⟩ = _ from
            Diagram.Hom.tensor_eq (Diagram.Hom.box b) (Cat.Arrow.Hom.box ⟨⟨normalise cs⟩, hm⟩)]
        exact r.symm

    /-- A word read back evaluates to its diagram, by induction on the word:
    the tensor of diagrams is a congruence. -/
    theorem toDiagram_quote (cs : List (Component S (Ty S))) :
        (quoteSelf ⟨cs⟩).toDiagram ≈ toDiagramSelf ⟨cs⟩ := by
      induction cs with
      | nil => exact Cat.Arrow.Rel.refl _
      | cons c cs ih =>
        cases c with
        | plumbing X =>
          show Cat.Arrow.Rel (Diagram.tensor (Diagram.id X) (Layer.quote ⟨cs⟩).toDiagram) _
          rw [show Diagram.tensor (Diagram.id X) (Layer.quote ⟨cs⟩).toDiagram = _ from
            Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (quoteSelf ⟨cs⟩).toDiagram]
          refine Cat.Arrow.Rel.trans (Diagram.Hom.tensor_congr (Setoid.refl _) ih) (.of_eq ?_)
          exact (Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (toDiagramSelf ⟨cs⟩)).symm.trans
            (id_tensor_toDiagram X cs)
        | box b =>
          show Cat.Arrow.Rel (Diagram.tensor (Diagram.box b) (Layer.quote ⟨cs⟩).toDiagram) _
          rw [show Diagram.tensor (Diagram.box b) (Layer.quote ⟨cs⟩).toDiagram = _ from
            Diagram.Hom.tensor_eq (Diagram.Hom.box b) (quoteSelf ⟨cs⟩).toDiagram]
          refine Cat.Arrow.Rel.trans (Diagram.Hom.tensor_congr (Setoid.refl _) ih) ?_
          rw [← Diagram.Hom.tensor_eq (Diagram.Hom.box b) (toDiagramSelf ⟨cs⟩)]
          exact box_tensor_toDiagram b cs

  end Layer

  /-- A diagram is related to the diagram of its reading, by induction on the
  typed diagram: a layer at a time, as composition is a congruence. -/
  theorem eval_quote {A B : Ty S} (f : Diagram.Hom S (Ty S) A B) : f.quote.toDiagram ≈ f := by
    induction f using Cat.Arrow.Hom.induction with
    | id X => exact Cat.Arrow.Rel.refl _
    | cons l f ih =>
      have r : Cat.Arrow.Rel (Layer.quote l.val).toDiagram (Layer.toDiagram l.val) :=
        Layer.toDiagram_quote l.val.inside
      rw [Layer.toDiagram_of_valid l.property.1, Layer.Hom.dom_eq l, Layer.Hom.cod_eq l] at r
      rw [Diagram.Hom.quote_cons, Free.Hom.toDiagram_comp, Cat.Arrow.Hom.cons_eq]
      exact Setoid.trans (Cat.Arrow.Hom.comp_congr_left r _) (Cat.Arrow.Hom.comp_congr_right _ ih)

  /-- The identity on boxes respects the axioms of the level, which are steps
  of its diagrams. -/
  theorem evalFunctor_sound : (evalFunctor S).Sound := fun {_ _ t u} h => by
    refine Subtype.equiv_iff.2 ?_
    rw [Free.map_evalFunctor, Free.map_evalFunctor]
    exact Diagram.rel_ax h

  /-- Evaluate a term as a diagram: the functor that is the identity on boxes. -/
  def eval (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      ExtrinsicFunctor (Free S) (Diagram S (Ty S)) :=
    (evalFunctor S).toExtrinsicFunctor evalFunctor_sound

  /-- **Coherence for a level whose plumbing is its types**: evaluation has an
  inverse up to the relations, those of `abc.MonoidalCategory` and the axioms
  of the level on terms, the interchange law and the same axioms on diagrams. -/
  def coherence (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] : (eval S).Inverse where
    quote f := Diagram.Hom.quote f
    quote_congr h := Diagram.Hom.quote_congr h
    quote_map f := by
      show Free.Rel (Diagram.quote ((evalFunctor S).map f).val) f.val
      rw [Free.map_evalFunctor]
      exact quote_eval f
    map_quote g := by
      show Cat.Arrow.Rel ((evalFunctor S).map (Diagram.Hom.quote g)).val g.val
      rw [Free.map_evalFunctor]
      exact eval_quote g
    obj_surjective A := ⟨A, rfl⟩

  /-- Diagrams up to interchange and the axioms of a level are its free
  category: `eval` is full, faithful and essentially surjective. For
  `monoidal`, which has no axiom of its own, monoidal diagrams up to
  interchange are the free monoidal category. -/
  theorem free (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      (eval S).toFunctor.IsEquivalence :=
    (coherence S).isEquivalence

  /-- Both sides are monoidal categories of Mathlib. -/
  example : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance
  example : MonoidalCategory (Extrinsic.Cat (Diagram S (Ty S))) := inferInstance

end coherence

end DisCoLean.Monoidal
