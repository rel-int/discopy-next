import DisCoLean.Monoidal.Congruence
import DisCoLean.Monoidal.Functor
import DisCoLean.Cat.Fold

/-!
# Coherence: what monoidal diagrams prove of their layers

Coherence is `Doctrine.Coherent.ofReadback`, the argument every module
shares; this file proves what is monoidal's own, for every level from
`monoidal` on: a layer reads back as the tensor of its components and a
diagram as the composite of its layers, and then

* `quote_eval`, by induction on a typed term (`Free.Hom.induction`): reading
  back sends the composition and the tensor of diagrams to those of terms, up
  to the axioms;
* `Diagram.quote_step`, for each step: an interchange read back is an instance
  of bifunctoriality, and an axiom of the level is itself, by `quote_eval`;
* `Layer.eval_quote`, for each layer: read back as a tensor of its
  components, it evaluates to itself, a box at a time by interchange.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature}

section coherence

  variable [DecidableEq S.Ob] [Free.Axioms S]

  /-- A box, as a typed diagram. -/
  def box (b : S.Box) : Diagram.Hom S (Ty S) (S.dom b) (S.cod b) := Diagram.Hom.box b

  /-- The functor of DisCoPy that is the identity on boxes and on bubbles. -/
  def evalFunctor (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      Functor S (Diagram S (Ty S)) :=
    Functor.mk (MonoidHom.id _) box Diagram.Hom.bubble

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
    | bubble b f ih =>
      rw [Functor.map_bubble]
      show Diagram.bubble b ((evalFunctor S).map f).val = _
      rw [ih]
      rfl

  /-! ### Reading back

  A layer reads back as the tensor of its components, a diagram as the
  composite of its layers, and a bubble as the bubble around the reading of
  its arg: components, the boxes they hold and the words of their layers are
  read back together, by mutual recursion. -/

  omit [DecidableEq S.Ob] [Free.Axioms S] in
  mutual

    /-- A type is an identity, a box is itself. -/
    def Layer.Component.quote : Layer.Component S (Ty S) → Free S
      | .plumbing X => .id X
      | .box b => b.quote

    /-- A box of the signature is itself, a bubble the bubble around the
    reading of its arg. -/
    def Layer.Box.quote : Layer.Box S (Ty S) → Free S
      | .box b => .box b
      | .bubble b ls => .bubble b (Layer.quoteWords ls (S.argCod b))

    /-- A word is the tensor of its components. -/
    def Layer.quoteWord : List (Layer.Component S (Ty S)) → Free S
      | [] => .id 1
      | c :: cs => .tensor c.quote (Layer.quoteWord cs)

    /-- The words of the layers of a diagram to `Y` are the composite of
    their readings. -/
    def Layer.quoteWords : List (List (Layer.Component S (Ty S))) → Ty S → Free S
      | [], Y => .id Y
      | cs :: ls, Y => .comp (Layer.quoteWord cs) (Layer.quoteWords ls Y)

  end

  omit [DecidableEq S.Ob] in
  /-- A layer is the tensor of its components. -/
  def Layer.quote (l : Layer S (Ty S)) : Free S := Layer.quoteWord l.inside

  /-- A diagram is the composite of its layers. -/
  def Diagram.quote (f : Diagram S (Ty S)) : Free S :=
    f.inside.foldr (.comp ·.quote ·) (.id f.cod)

  omit [Free.Axioms S] in
  /-- The words a bubble holds read back as the diagram of their layers. -/
  theorem Layer.quoteWords_map (ls : List (Layer S (Ty S))) (X Y : Ty S) :
      Layer.quoteWords (ls.map Layer.inside) Y = Diagram.quote ⟨ls, X, Y⟩ := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      show Free.comp _ _ = Free.comp _ _
      rw [ih]
      rfl

  omit [Free.Axioms S] in
  mutual

    /-- A well formed component reads back as a term of its type. -/
    theorem Layer.Component.typing_quote : (c : Layer.Component S (Ty S)) → c.WF →
        c.quote.Typing c.dom c.cod
      | .plumbing X, _ => .id X
      | .box b, h => Layer.Box.typing_quote b h

    theorem Layer.Box.typing_quote : (b : Layer.Box S (Ty S)) → b.WF →
        b.quote.Typing b.dom b.cod
      | .box b, _ => .box b
      | .bubble b ls, h => .bubble b (Layer.typing_quoteWords ls _ _ h)

    theorem Layer.typing_quoteWord : (cs : List (Layer.Component S (Ty S))) → Layer.AllWF cs →
        (Layer.quoteWord cs).Typing (Layer.dom ⟨cs⟩) (Layer.cod ⟨cs⟩)
      | [], _ => .id 1
      | c :: cs, h => (Free.Typing.tensor (Layer.Component.typing_quote c h.1)
          (Layer.typing_quoteWord cs h.2)).cast List.prod_cons.symm List.prod_cons.symm

    theorem Layer.typing_quoteWords : (ls : List (List (Layer.Component S (Ty S)))) →
        (X Y : Ty S) → Layer.Chain ls X Y → (Layer.quoteWords ls Y).Typing X Y
      | [], X, _, h => (show X = _ from h) ▸ .id X
      | cs :: ls, _, Y, h =>
        .comp (h.2.1 ▸ Layer.typing_quoteWord cs h.1.2.2) (Layer.typing_quoteWords ls _ Y h.2.2)

  end

  omit [Free.Axioms S] in
  theorem Layer.Typing.quote {l : Layer S (Ty S)} {X Y : Ty S} (h : l.Typing X Y)
      (hw : Layer.AllWF l.inside) : l.quote.Typing X Y := by
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 h
    exact Layer.typing_quoteWord _ hw

  omit [Free.Axioms S] in
  /-- Reading back keeps the typing, by induction on the derivation. -/
  theorem Diagram.Typing.quote {f : Diagram S (Ty S)} {A B : Ty S} (h : Cat.Arrow.Typing f A B) :
      (Diagram.quote f).Typing A B := by
    induction h with
    | id X => exact .id X
    | cons hl _ ih => exact .comp (Layer.Typing.quote hl.2 hl.1.2.2) ih

  /-- A well formed word read back, typed by its own boundary. -/
  def Layer.quoteSelf (l : Layer S (Ty S)) (hw : Layer.AllWF l.inside) : Free.Hom S l.dom l.cod :=
    ⟨l.quote, Layer.Typing.quote (Layer.typing_self l) hw⟩

  /-- A typed layer read back. -/
  protected def Layer.Hom.quote {A B : Ty S} (l : Layer.Hom S (Ty S) A B) : Free.Hom S A B :=
    ⟨l.val.quote, Layer.Typing.quote l.property.2 l.property.1.2.2⟩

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

    /-- A diagram read back is the fold of its layers read back. -/
    theorem fold_eq [DecidableEq S.Box] [DecidableEq S.Bubble] (f : Diagram.Hom S (Ty S) A B) :
        Cat.Arrow.Hom.fold Layer.Hom.quote f = f.quote := by
      induction f using Cat.Arrow.Hom.induction with
      | id X => rfl
      | cons l f ih => rw [Cat.Arrow.Hom.fold_cons, quote_cons, ih]; rfl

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

    /-- A split read back is an instance of `tensor_whiskering`, or of
    `bifunctoriality` with the right part first. -/
    theorem Interchange.quote {ls ls' : List (Layer S (Ty S))}
        (h : Interchange (Free.Axioms.Interchange S) ls ls') (hw : ∀ l ∈ ls, AllWF l.inside)
        (t : Free S) :
        Free.Rel (ls.foldr (.comp ·.quote ·) t) (ls'.foldr (.comp ·.quote ·) t) := by
      cases h with
      | left l m =>
        obtain ⟨hwl, hwm⟩ := allWF_append.1 (allWF_of_normalise (hw _ (List.mem_singleton_self _)))
        have hl := Layer.Typing.quote (typing_self l) hwl
        have hm := Layer.Typing.quote (typing_self m) hwm
        have e : Free.Rel (l.tensor m).quote
            (.comp (l.whisker 1 m.dom).quote (m.whisker l.cod 1).quote) :=
          calc Free.Rel (l.tensor m).quote (.tensor l.quote m.quote) := quote_tensor l m
            Free.Rel _ (.comp (.tensor l.quote (.id m.dom)) (.tensor (.id l.cod) m.quote)) :=
              .tensor_whiskering hl hm
            Free.Rel _ (.comp (l.whisker 1 m.dom).quote (m.whisker l.cod 1).quote) :=
              .comp_congr (.symm (quote_whisker_right l _)) (.symm (quote_whisker_left _ m))
        exact .trans (.comp_congr e (.refl t)) (.assoc _ _ _)
      | right hi l m =>
        obtain ⟨hwl, hwm⟩ := allWF_append.1 (allWF_of_normalise (hw _ (List.mem_singleton_self _)))
        have hl := Layer.Typing.quote (typing_self l) hwl
        have hm := Layer.Typing.quote (typing_self m) hwm
        have e : Free.Rel (l.tensor m).quote
            (.comp (m.whisker l.dom 1).quote (l.whisker 1 m.cod).quote) :=
          calc Free.Rel (l.tensor m).quote (.tensor l.quote m.quote) := quote_tensor l m
            Free.Rel _ (.tensor (.comp (.id l.dom) l.quote) (.comp m.quote (.id m.cod))) :=
              .tensor_congr (.symm (.id_comp hl)) (.symm (.comp_id hm))
            Free.Rel _ (.comp (.tensor (.id l.dom) m.quote) (.tensor l.quote (.id m.cod))) :=
              .bifunctoriality hi (.id _) hl hm (.id _)
            Free.Rel _ (.comp (m.whisker l.dom 1).quote (l.whisker 1 m.cod).quote) :=
              .comp_congr (.symm (quote_whisker_left _ m)) (.symm (quote_whisker_right l _))
        exact .trans (.comp_congr e (.refl t)) (.assoc _ _ _)

  end Layer

  /-! ### Reading a diagram back -/

  namespace Diagram

    namespace Hom

      variable {A B C D : Ty S}

      /-- Reading a composite back gives the composite: `Cat.Arrow.Hom.fold_comp`. -/
      theorem quote_comp (f : Hom S (Ty S) A B) (g : Hom S (Ty S) B C) :
          Hom.quote (f.comp g) ≈ f.quote.comp g.quote := by
        classical
        rw [← fold_eq, ← fold_eq, ← fold_eq]
        exact Cat.Arrow.Hom.fold_comp f g

      omit [Free.Axioms S] in
      theorem whisker_cons (X : Ty S) (l : Layer.Hom S (Ty S) A B) (f : Hom S (Ty S) B C)
          (Y : Ty S) :
          Hom.whisker X (Cat.Arrow.Hom.cons l f) Y =
            Cat.Arrow.Hom.cons (l.whisker X Y) (f.whisker X Y) := rfl

      /-- Reading a whiskered diagram back whiskers its term: by induction on
      the diagram, a layer at a time as whiskering is a functor. The two sides have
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
            Free.Rel _ (.tensor (.id X)
                (.comp (.tensor l.val.quote (.id Y)) (.tensor (Diagram.quote f.val) (.id Y)))) :=
              .symm (.left_whiskering X (.tensor hQl (.id Y)) (.tensor hQf (.id Y)))
            Free.Rel _ (.tensor (.id X)
                (.tensor (.comp l.val.quote (Diagram.quote f.val)) (.id Y))) :=
              .tensor_congr (.refl _) (.symm (.right_whiskering hQl hQf Y))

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
      `B ⊗ g`, by `tensor_whiskering`. -/
      theorem quote_tensor (f : Hom S (Ty S) A B) (g : Hom S (Ty S) C D) :
          (f.tensor g).quote ≈ f.quote.tensor g.quote :=
        Free.Rel.trans (quote_comp (f.whisker_right C) (g.whisker_left B)) <|
          .trans (.comp_congr (quote_whisker_right f C) (quote_whisker_left B g)) <|
          .symm (.tensor_whiskering f.quote.property g.quote.property)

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
    | bubble b f ih =>
      let d : Diagram.Hom S (Ty S) _ _ := f.toDiagram
      have e : Layer.quoteWords (d.val.inside.map Layer.inside) (S.argCod b) = d.quote.val := by
        rw [Layer.quoteWords_map _ (S.argDom b), Diagram.Hom.quote_val, Diagram.quote,
          Diagram.quote, d.property.cod_eq]
      show Free.Rel (.comp (.tensor (.bubble b (Layer.quoteWords (d.val.inside.map Layer.inside)
        (S.argCod b))) (.id 1)) (.id (S.bubbleCod b))) (.bubble b f.val)
      rw [e]
      exact .trans (.comp_congr (.tensor_one _) (.refl _))
        (.trans (.comp_id (.bubble b d.quote.property)) (.bubble_congr b ih))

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

    omit [Free.Axioms S] in
    /-- Each layer of a typed diagram is well formed. -/
    theorem allWF_of_typing {ls : List (Layer S (Ty S))} {U V : Ty S}
        (h : Cat.Arrow.Typing (⟨ls, U, V⟩ : Diagram S (Ty S)) U V) :
        ∀ l ∈ ls, Layer.AllWF l.inside := fun l hl => by
      obtain ⟨_, _, hl⟩ := h.forall_mem l hl
      exact hl.1.2.2

    /-- Layers in context read back to related terms when they do, wherever
    the context: the fold of their readings composed on either side. -/
    theorem quote_context {pre ls ls' post : List (Layer S (Ty S))} {X Y : Ty S}
        (h : Cat.Arrow.Typing (⟨pre ++ ls ++ post, X, Y⟩ : Diagram S (Ty S)) X Y)
        (h' : Cat.Arrow.Typing (⟨pre ++ ls' ++ post, X, Y⟩ : Diagram S (Ty S)) X Y)
        (hs : ∀ {U V : Ty S} (hl : Cat.Arrow.Typing (⟨ls, U, V⟩ : Diagram S (Ty S)) U V)
          (hl' : Cat.Arrow.Typing (⟨ls', U, V⟩ : Diagram S (Ty S)) U V),
          Hom.quote ⟨_, hl⟩ ≈ Hom.quote ⟨_, hl'⟩) :
        Hom.quote ⟨_, h⟩ ≈ Hom.quote ⟨_, h'⟩ := by
      classical
      obtain ⟨V, hl₁, hpost⟩ := Cat.Arrow.Typing.split h
      obtain ⟨U, hpre, hls⟩ := Cat.Arrow.Typing.split hl₁
      obtain ⟨V', hr₁, hpost'⟩ := Cat.Arrow.Typing.split h'
      obtain ⟨U', hpre', hls'⟩ := Cat.Arrow.Typing.split hr₁
      obtain rfl := Cat.Arrow.Typing.cod_unique hpre hpre'
      obtain rfl := Cat.Arrow.Typing.dom_unique hpost hpost'
      rw [← Hom.fold_eq, ← Hom.fold_eq]
      refine Setoid.trans (Cat.Arrow.Hom.fold_context h hpre hls hpost) (Setoid.trans ?_
        (Setoid.symm (Cat.Arrow.Hom.fold_context h' hpre hls' hpost)))
      refine ExtrinsicCategory.comp_congr (ExtrinsicCategory.comp_congr (Setoid.refl _) ?_)
        (Setoid.refl _)
      rw [Hom.fold_eq, Hom.fold_eq]
      exact hs hls hls'

    /-- **A step reads back to related terms**: an interchange is an
    instance of `bifunctoriality`, an axiom of the level is itself, its two
    sides whiskered, and a step inside a bubble reads back to related args,
    by induction on the step. -/
    theorem quote_step {ls ls' : List (Layer S (Ty S))} (s : Layer.Step ls ls') {U V : Ty S}
        (h : Cat.Arrow.Typing (⟨ls, U, V⟩ : Diagram S (Ty S)) U V)
        (h' : Cat.Arrow.Typing (⟨ls', U, V⟩ : Diagram S (Ty S)) U V) :
        Hom.quote ⟨_, h⟩ ≈ Hom.quote ⟨_, h'⟩ := by
      induction s generalizing U V with
      | interchange s => exact Layer.Interchange.quote s (allWF_of_typing h) (.id V)
      | @ax A B t u X Y hax =>
        have hT := (Hom.whisker X (t.toDiagram : Hom S (Ty S) A B) Y).property
        have hU := (Hom.whisker X (u.toDiagram : Hom S (Ty S) A B) Y).property
        by_cases hn : (t.val.toDiagram : Diagram S (Ty S)).inside = [] ∧
            (u.val.toDiagram : Diagram S (Ty S)).inside = []
        · have e : (t.val.toDiagram : Diagram S (Ty S)).inside.map (Layer.whisker X · Y) =
              (u.val.toDiagram : Diagram S (Ty S)).inside.map (Layer.whisker X · Y) := by
            rw [hn.1, hn.2]
          exact Free.Rel.of_eq (congrArg (fun ls => Diagram.quote ⟨ls, U, V⟩) e)
        · have hUV : U = X * A * Y ∧ V = X * B * Y := by
            by_cases h1 : (t.val.toDiagram : Diagram S (Ty S)).inside = []
            · exact Cat.Arrow.Typing.unique (fun h h' => Layer.typing_unique h h')
                (by simpa using fun h2 => hn ⟨h1, h2⟩) h' hU
            · exact Cat.Arrow.Typing.unique (fun h h' => Layer.typing_unique h h')
                (by simpa using h1) h hT
          obtain ⟨rfl, rfl⟩ := hUV
          exact quote_ax_whisker hax X Y
      | @bubble b X Y pre post as as' s ih =>
        have e : Free.Rel
            (Layer.quoteWords ((pre ++ as ++ post).map Layer.inside) (S.argCod b))
            (Layer.quoteWords ((pre ++ as' ++ post).map Layer.inside) (S.argCod b)) := by
          rw [Layer.quoteWords_map _ (S.argDom b), Layer.quoteWords_map _ (S.argDom b)]
          exact quote_context (Diagram.typing_arg (pre := []) (post := []) h)
            (Diagram.typing_arg (pre := []) (post := []) h') ih
        show Free.Rel (.comp (Layer.quote _) (.id V)) (.comp (Layer.quote _) (.id V))
        refine .comp_congr (.trans (Layer.quote_whisker X _ Y) (.trans ?_
          (.symm (Layer.quote_whisker X _ Y)))) (.refl _)
        exact .tensor_congr (.refl _) (.tensor_congr (.tensor_congr (.bubble_congr b e) (.refl _))
          (.refl _))

  end Diagram

  /-! ### Evaluating a layer read back

  A word, read back as the tensor of its components, evaluates to the layer
  of its normal form, or to the identity when it has no box: a type at a time
  on the nose, and a box at a time by interchange. A bubble evaluates to the
  bubble around the evaluation of its reading, related to its arg: words,
  boxes and the words of the layers a bubble holds are evaluated together, by
  mutual recursion. -/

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
    theorem toDiagram_typing (l : Layer S (Ty S)) (hw : AllWF l.inside) :
        Cat.Arrow.Typing l.toDiagram l.dom l.cod := by
      by_cases h : l.boxes.isEmpty = true
      · rw [toDiagram_of_isEmpty h, ← dom_eq_cod_of_boxes_eq_nil (List.isEmpty_iff.1 h)]
        exact .id _
      · rw [toDiagram_of_not_isEmpty h]
        exact .cons (typing_normalise (fun e => h (List.isEmpty_iff.2 e)) hw) (.id _)

    omit [Free.Axioms S] in
    /-- The diagram of a layer is the layer. -/
    theorem toDiagram_of_valid {l : Layer S (Ty S)} (h : l.valid) :
        l.toDiagram = ⟨[l], l.dom, l.cod⟩ := by
      rw [toDiagram_of_not_isEmpty fun e => h.2.1 (List.isEmpty_iff.1 e), h.1]

    omit [Free.Axioms S] in
    /-- The diagram of a well formed word, typed by its own boundary. -/
    def toDiagramSelf (l : Layer S (Ty S)) (hw : AllWF l.inside) :
        Diagram.Hom S (Ty S) l.dom l.cod :=
      ⟨l.toDiagram, toDiagram_typing l hw⟩

    omit [Free.Axioms S] in
    /-- A type beside the diagram of a word is the diagram of the longer word. -/
    theorem id_tensor_toDiagram (X : Ty S) (cs : List (Component S (Ty S))) (hw : AllWF cs) :
        Diagram.tensor (Diagram.id X) (toDiagram ⟨cs⟩) = toDiagram ⟨.plumbing X :: cs⟩ := by
      have hb : boxes ⟨.plumbing X :: cs⟩ = boxes ⟨cs⟩ := by simp [boxes, Component.isBox]
      have hd : dom ⟨.plumbing X :: cs⟩ = X * dom ⟨cs⟩ := List.prod_cons
      have hc : cod ⟨.plumbing X :: cs⟩ = X * cod ⟨cs⟩ := List.prod_cons
      by_cases h : (boxes ⟨cs⟩).isEmpty = true
      · rw [toDiagram_of_isEmpty h, toDiagram_of_isEmpty (hb ▸ h), hd]
        exact Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (Cat.Arrow.Hom.id (dom ⟨cs⟩))
      · rw [toDiagram_of_not_isEmpty h, toDiagram_of_not_isEmpty (hb ▸ h), hd, hc]
        refine (Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (Cat.Arrow.Hom.box
          (⟨⟨normalise cs⟩, typing_normalise (fun e => h (List.isEmpty_iff.2 e)) hw⟩ :
            Layer.Hom S (Ty S) (dom ⟨cs⟩) (cod ⟨cs⟩)))).trans ?_
        show Cat.Arrow.mk [Layer.whisker X ⟨normalise cs⟩ 1] _ _ = _
        rw [whisker_left_normalise]
        rfl

    omit [Free.Axioms S] in
    /-- A well formed box alone, as a typed layer. -/
    def boxHom (b : Box S (Ty S)) (hb : b.WF) : Layer.Hom S (Ty S) b.dom b.cod :=
      ⟨⟨[.box b]⟩, typing_box' hb⟩

    /-- A box beside the diagram of a word is the diagram of the longer word,
    by interchange when the word has a box. -/
    theorem box_tensor_toDiagram (b : Box S (Ty S)) (hb : b.WF) (cs : List (Component S (Ty S)))
        (hw : AllWF cs) :
        Cat.Arrow.Rel (Diagram.tensor (Cat.Arrow.Hom.box (boxHom b hb)).val (toDiagram ⟨cs⟩))
          (toDiagram ⟨.box b :: cs⟩) := by
      have hd : dom ⟨.box b :: cs⟩ = b.dom * dom ⟨cs⟩ := List.prod_cons
      have hc : cod ⟨.box b :: cs⟩ = b.cod * cod ⟨cs⟩ := List.prod_cons
      have hbs : ¬(boxes ⟨.box b :: cs⟩).isEmpty = true := by simp [boxes, Component.isBox]
      rw [toDiagram_of_not_isEmpty hbs, hd, hc]
      by_cases h : (boxes ⟨cs⟩).isEmpty = true
      · have e := dom_eq_cod_of_boxes_eq_nil (List.isEmpty_iff.1 h)
        have hw' : Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩) = ⟨normalise (.box b :: cs)⟩ := by
          refine congrArg Layer.mk ?_
          show normalise (Component.ty 1 :: ([Component.box b] ++ [Component.ty (dom ⟨cs⟩)])) =
            normalise ([Component.box b] ++ cs)
          rw [Component.ty_one, normalise_cons_one]
          exact normalise_append_congr rfl
            (normalise_eq_of_boxes_eq_nil (List.isEmpty_iff.1 h)).symm
        rw [toDiagram_of_isEmpty h, show Diagram.tensor (Cat.Arrow.Hom.box (boxHom b hb)).val
          (Diagram.id (dom ⟨cs⟩)) = _ from Diagram.Hom.tensor_eq (Cat.Arrow.Hom.box (boxHom b hb))
            (Cat.Arrow.Hom.id (dom ⟨cs⟩)), ← e]
        refine .of_eq ?_
        show Cat.Arrow.mk [Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩)] _ _ = _
        rw [hw']
        rfl
      · have hm := typing_normalise (S := S) (cs := cs) (fun e => h (List.isEmpty_iff.2 e)) hw
        have ht : (⟨[.box b]⟩ : Layer S (Ty S)).tensor ⟨normalise cs⟩ =
            ⟨normalise (.box b :: cs)⟩ :=
          congrArg Layer.mk (normalise_append_normalise [.box b] cs)
        have r : Cat.Arrow.Rel
            (⟨[(⟨[.box b]⟩ : Layer S (Ty S)).tensor ⟨normalise cs⟩], b.dom * dom ⟨cs⟩,
              b.cod * cod ⟨cs⟩⟩ : Diagram S (Ty S))
            ⟨[Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩), Layer.whisker b.cod ⟨normalise cs⟩ 1],
              b.dom * dom ⟨cs⟩, b.cod * cod ⟨cs⟩⟩ :=
          Diagram.rel_tensor_left (boxHom b hb) ⟨⟨normalise cs⟩, hm⟩
        rw [ht] at r
        rw [toDiagram_of_not_isEmpty h,
          show Diagram.tensor (Cat.Arrow.Hom.box (boxHom b hb)).val
            ⟨[⟨normalise cs⟩], dom ⟨cs⟩, cod ⟨cs⟩⟩ = _ from
            Diagram.Hom.tensor_eq (Cat.Arrow.Hom.box (boxHom b hb)) (Cat.Arrow.Hom.box ⟨_, hm⟩)]
        exact r.symm

    omit [Free.Axioms S] in
    /-- The layers a bubble holds, as a typed diagram. -/
    theorem typing_words {ws : List (List (Component S (Ty S)))} {X Y : Ty S}
        (h : Chain ws X Y) : Cat.Arrow.Typing (⟨ws.map Layer.mk, X, Y⟩ : Diagram S (Ty S)) X Y :=
      Diagram.chain_iff.1 (by simpa [List.map_map, Function.comp_def] using h)

    mutual

      /-- A well formed word read back evaluates to its diagram, by recursion
      on the word: the tensor of diagrams is a congruence. -/
      theorem toDiagram_quote : (cs : List (Component S (Ty S))) → (hw : AllWF cs) →
          Cat.Arrow.Rel (Layer.quote ⟨cs⟩).toDiagram (toDiagram ⟨cs⟩)
        | [], _ => Cat.Arrow.Rel.refl _
        | .plumbing X :: cs, hw => by
          have ih : (quoteSelf ⟨cs⟩ hw.2).toDiagram ≈ toDiagramSelf ⟨cs⟩ hw.2 :=
            toDiagram_quote cs hw.2
          show Cat.Arrow.Rel (Diagram.tensor (Diagram.id X) (Layer.quote ⟨cs⟩).toDiagram) _
          rw [show Diagram.tensor (Diagram.id X) (Layer.quote ⟨cs⟩).toDiagram = _ from
            Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (quoteSelf ⟨cs⟩ hw.2).toDiagram]
          refine Cat.Arrow.Rel.trans (Diagram.Hom.tensor_congr (Setoid.refl _) ih) (.of_eq ?_)
          exact (Diagram.Hom.tensor_eq (Cat.Arrow.Hom.id X) (toDiagramSelf ⟨cs⟩ hw.2)).symm.trans
            (id_tensor_toDiagram X cs hw.2)
        | .box b :: cs, hw => by
          have ih : (quoteSelf ⟨cs⟩ hw.2).toDiagram ≈ toDiagramSelf ⟨cs⟩ hw.2 :=
            toDiagram_quote cs hw.2
          let q : Free.Hom S b.dom b.cod := ⟨b.quote, Box.typing_quote b hw.1⟩
          have ihb : q.toDiagram ≈ Cat.Arrow.Hom.box (boxHom b hw.1) :=
            Box.toDiagram_quote b hw.1
          show Cat.Arrow.Rel (Diagram.tensor b.quote.toDiagram (Layer.quote ⟨cs⟩).toDiagram) _
          rw [show Diagram.tensor b.quote.toDiagram (Layer.quote ⟨cs⟩).toDiagram = _ from
            Diagram.Hom.tensor_eq q.toDiagram (quoteSelf ⟨cs⟩ hw.2).toDiagram]
          refine Cat.Arrow.Rel.trans (Diagram.Hom.tensor_congr ihb ih) ?_
          rw [← Diagram.Hom.tensor_eq (Cat.Arrow.Hom.box (boxHom b hw.1)) (toDiagramSelf ⟨cs⟩ hw.2)]
          exact box_tensor_toDiagram b hw.1 cs hw.2

      /-- A well formed box read back evaluates to itself: a box on the
      nose, a bubble up to the evaluation of the reading of its arg. -/
      theorem Box.toDiagram_quote : (b : Box S (Ty S)) → (hb : b.WF) →
          Cat.Arrow.Rel b.quote.toDiagram (Cat.Arrow.Hom.box (boxHom b hb)).val
        | .box _, _ => Cat.Arrow.Rel.refl _
        | .bubble b ws, hb => by
          have ht := typing_quoteWords ws _ _ hb
          have r := Diagram.rel_bubble b (toDiagram_quoteWords ws _ _ hb)
            (Free.Hom.toDiagram ⟨_, ht⟩ : Diagram.Hom S (Ty S) _ _).property
          have e : (ws.map Layer.mk).map Layer.inside = ws := by
            simp [List.map_map, Function.comp_def]
          rw [Diagram.bubble, Diagram.bubble] at r
          dsimp only at r
          rw [Layer.bubble, Layer.bubble, e] at r
          exact r

      /-- The words of the layers of a diagram, read back, evaluate to it. -/
      theorem toDiagram_quoteWords : (ws : List (List (Component S (Ty S)))) → (X Y : Ty S) →
          (h : Chain ws X Y) →
          Cat.Arrow.Rel (Layer.quoteWords ws Y).toDiagram ⟨ws.map Layer.mk, X, Y⟩
        | [], X, Y, h => by
          obtain rfl : X = Y := h
          exact Cat.Arrow.Rel.refl _
        | cs :: ws, X, Y, h => by
          obtain ⟨hv, rfl, hws⟩ := h
          let q1 := quoteSelf ⟨cs⟩ hv.2.2
          let q2 : Free.Hom S (cod ⟨cs⟩) Y := ⟨_, typing_quoteWords ws _ Y hws⟩
          have r1 : q1.toDiagram ≈ toDiagramSelf ⟨cs⟩ hv.2.2 := toDiagram_quote cs hv.2.2
          have r2 : q2.toDiagram ≈ (⟨_, typing_words hws⟩ : Diagram.Hom S (Ty S) _ _) :=
            toDiagram_quoteWords ws _ Y hws
          have r : Cat.Arrow.Rel (q1.comp q2).toDiagram.val
              ((toDiagramSelf ⟨cs⟩ hv.2.2).comp ⟨_, typing_words hws⟩).val := by
            rw [Free.Hom.toDiagram_comp]
            exact ExtrinsicCategory.comp_congr r1 r2
          refine r.trans (.of_eq ?_)
          show Cat.Arrow.mk ((toDiagram ⟨cs⟩).inside ++ ws.map Layer.mk) (toDiagram ⟨cs⟩).dom Y = _
          rw [toDiagram_of_valid hv]
          rfl

    end

  end Layer

  /-- **A layer is the evaluation of its reading**: `Layer.toDiagram_quote`,
  its normal form being itself. -/
  theorem Layer.eval_quote {A B : Ty S} (l : Layer.Hom S (Ty S) A B) :
      ((evalFunctor S).map l.quote).val ≈ (Cat.Arrow.Hom.box l : Diagram.Hom S (Ty S) A B).val := by
    rw [Free.map_evalFunctor]
    have r : Cat.Arrow.Rel (Layer.quote l.val).toDiagram (Layer.toDiagram l.val) :=
      Layer.toDiagram_quote l.val.inside l.property.1.2.2
    rw [Layer.toDiagram_of_valid l.property.1, Layer.Hom.dom_eq l, Layer.Hom.cod_eq l] at r
    exact r

  /-- The identity on boxes respects the axioms of the level, which are steps
  of its diagrams, and so the interchange law when the level has it; and it
  sends related args to related bubbles. -/
  theorem evalFunctor_sound : (evalFunctor S).Sound where
    bubble_congr b _ _ h := Diagram.Hom.bubble_congr b h
    interchange hi _ _ _ _ _ _ f g h k := by
      refine Subtype.equiv_iff.2 ?_
      simp only [Functor.map_comp, Functor.map_tensor, Hom.cast_val, comp_cast_val]
      exact Diagram.Hom.tensor_comp hi _ _ _ _
    ax {_ _ t u} h := by
      refine Subtype.equiv_iff.2 ?_
      rw [Free.map_evalFunctor, Free.map_evalFunctor]
      exact Diagram.rel_ax h

end coherence

end DisCoLean.Monoidal
