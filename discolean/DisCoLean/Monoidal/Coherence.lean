import DisCoLean.Monoidal.Congruence
import DisCoLean.Monoidal.Functor

/-!
# Coherence: monoidal diagrams are the free monoidal category

`eval` is the functor from the free monoidal category to diagrams that sends a
box to itself, and `quote` reads a diagram back: a layer is the tensor of its
components and a diagram the composite of its layers. They are inverse up to
the relations, so `eval` presents an equivalence of categories, as `Cat.free`.

Each proof is an induction on a judgement:

* `Diagram.quote_congr`, on the relation of diagrams: an interchange read back
  is an instance of bifunctoriality;
* `quote_eval`, on the typing of a term: reading back sends the composition
  and the tensor of diagrams to those of terms, up to the axioms;
* `eval_quote`, on the typing of a diagram: a layer read back as a tensor of
  its components evaluates to itself, a box at a time by interchange.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature}

section coherence

  variable [DecidableEq S.Ob] [Free.Axioms S]

  /-- A box, as a typed diagram. -/
  def box (b : S.Box) : Hom (Diagram S (Ty S)) (S.dom b) (S.cod b) :=
    ⟨.box b, Diagram.Typing.box b⟩

  /-- The functor of DisCoPy that is the identity on boxes. -/
  def evalFunctor (S : Signature) [DecidableEq S.Ob] [Free.Axioms S] :
      Functor S (Diagram S (Ty S)) :=
    Functor.mk (MonoidHom.id _) box

  /-- `Functor.__call__` of the identity on boxes is `Free.toDiagram`, by
  induction on the typing of the term. -/
  theorem Free.apply_evalFunctor {t : Free S} {A B : Ty S} (h : t.Typing A B) :
      ((evalFunctor S).apply t h).val = t.toDiagram := by
    induction h with
    | id X => exact Functor.apply_id X _
    | box b => exact Functor.apply_box b _
    | @comp f g A B C hf hg ihf ihg =>
      rw [Functor.apply_comp hf hg]
      show Cat.Arrow.mk (((evalFunctor S).apply f hf).val.inside ++
        ((evalFunctor S).apply g hg).val.inside) ((evalFunctor S).apply f hf).val.dom
        ((evalFunctor S).apply g hg).val.cod = _
      rw [ihf, ihg]
      rfl
    | @tensor f g A B C D hf hg ihf ihg =>
      refine (Functor.apply_tensor hf hg _).trans ?_
      show Diagram.tensor ((evalFunctor S).apply f hf).val ((evalFunctor S).apply g hg).val = _
      rw [ihf, ihg]
      rfl

  theorem Free.map_evalFunctor {A B : Ty S} (t : Free.Hom S A B) :
      ((evalFunctor S).map t).val = t.val.toDiagram :=
    Free.apply_evalFunctor t.property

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

    /-- Reading a composite back gives the composite, up to associativity. -/
    theorem quote_append {ls ms : List (Layer S (Ty S))} {X Y Z : Ty S}
        (h : Cat.Arrow.Typing ⟨ls, X, Y⟩ X Y) (h' : Cat.Arrow.Typing ⟨ms, Y, Z⟩ Y Z) :
        Free.Rel (quote ⟨ls ++ ms, X, Z⟩) (.comp (quote ⟨ls, X, Y⟩) (quote ⟨ms, Y, Z⟩)) := by
      induction ls generalizing X with
      | nil =>
        cases h
        exact .symm (.id_comp (Typing.quote h'))
      | cons l ls ih =>
        cases h with
        | cons hl hls => exact .trans (.comp_congr (.refl _) (ih hls)) (.symm (.assoc _ _ _))

    theorem quote_comp {f g : Diagram S (Ty S)} {A B C : Ty S} (hf : Cat.Arrow.Typing f A B)
        (hg : Cat.Arrow.Typing g B C) :
        Free.Rel (quote ⟨f.inside ++ g.inside, A, C⟩) (.comp (quote f) (quote g)) := by
      have h := quote_append hf.self hg.self
      rwa [← hf.eq_mk, ← hg.eq_mk] at h

    /-- Reading a whiskered diagram back whiskers its term: by induction on
    the typing of the diagram, a layer at a time by `bifunctoriality`. -/
    theorem quote_whisker {f : Diagram S (Ty S)} {A B : Ty S} (h : Cat.Arrow.Typing f A B)
        (X Y : Ty S) :
        Free.Rel (quote ⟨f.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩)
          (.tensor (.id X) (.tensor (quote f) (.id Y))) := by
      induction h with
      | id A =>
        refine .symm (.trans (.tensor_congr (.refl _) (.tensor_id A Y)) ?_)
        exact .trans (.tensor_id X (A * Y)) (.of_eq (by rw [← mul_assoc]; rfl))
      | @cons l ls A M B hl hls ih =>
        have hQl := hl.2.quote
        have hQls := Typing.quote hls
        calc Free.Rel (quote ⟨(l :: ls).map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩)
              (.comp (.tensor (.id X) (.tensor l.quote (.id Y)))
                (.tensor (.id X) (.tensor (quote ⟨ls, M, B⟩) (.id Y)))) :=
            .comp_congr (Layer.quote_whisker X l Y) ih
          Free.Rel _ (.tensor (.comp (.id X) (.id X))
              (.comp (.tensor l.quote (.id Y)) (.tensor (quote ⟨ls, M, B⟩) (.id Y)))) :=
            .symm (.tensor_comp (.id X) (.id X) (.tensor hQl (.id Y)) (.tensor hQls (.id Y)))
          Free.Rel _ (.tensor (.id X)
              (.tensor (.comp l.quote (quote ⟨ls, M, B⟩)) (.comp (.id Y) (.id Y)))) :=
            .tensor_congr (.id_comp (.id X)) (.symm (.tensor_comp hQl hQls (.id Y) (.id Y)))
          Free.Rel _ (.tensor (.id X) (.tensor (quote ⟨l :: ls, A, B⟩) (.id Y))) :=
            .tensor_congr (.refl _) (.tensor_congr (.refl _) (.id_comp (.id Y)))

    theorem quote_whisker_right {f : Diagram S (Ty S)} {A B : Ty S}
        (h : Cat.Arrow.Typing f A B) (Y : Ty S) :
        Free.Rel (quote ⟨f.inside.map (Layer.whisker 1 · Y), A * Y, B * Y⟩)
          (.tensor (quote f) (.id Y)) := by
      have e := quote_whisker h 1 Y
      rw [one_mul, one_mul] at e
      exact .trans e (.one_tensor _)

    theorem quote_whisker_left (X : Ty S) {f : Diagram S (Ty S)} {A B : Ty S}
        (h : Cat.Arrow.Typing f A B) :
        Free.Rel (quote ⟨f.inside.map (Layer.whisker X · 1), X * A, X * B⟩)
          (.tensor (.id X) (quote f)) := by
      have e := quote_whisker h X 1
      rw [mul_one, mul_one] at e
      exact .trans e (.tensor_congr (.refl _) (.tensor_one _))

    /-- Reading a tensor back gives the tensor: `f ⊗ g` is `f ⊗ C` then
    `B ⊗ g`, by `bifunctoriality`. -/
    theorem quote_tensor {f g : Diagram S (Ty S)} {A B C D : Ty S} (hf : Cat.Arrow.Typing f A B)
        (hg : Cat.Arrow.Typing g C D) :
        Free.Rel (quote (tensor f g)) (.tensor (quote f) (quote g)) := by
      have hQf := Typing.quote hf
      have hQg := Typing.quote hg
      rw [tensor_eq hf hg]
      calc Free.Rel
            (quote ⟨f.inside.map (Layer.whisker 1 · C) ++ g.inside.map (Layer.whisker B · 1),
              A * C, B * D⟩)
            (.comp (quote ⟨f.inside.map (Layer.whisker 1 · C), A * C, B * C⟩)
              (quote ⟨g.inside.map (Layer.whisker B · 1), B * C, B * D⟩)) :=
          quote_append (typing_whisker_right hf.self C) (typing_whisker_left B hg.self)
        Free.Rel _ (.comp (.tensor (quote f) (.id C)) (.tensor (.id B) (quote g))) :=
          .comp_congr (quote_whisker_right hf C) (quote_whisker_left B hg)
        Free.Rel _ (.tensor (.comp (quote f) (.id B)) (.comp (.id C) (quote g))) :=
          .symm (.tensor_comp hQf (.id B) (.id C) hQg)
        Free.Rel _ (.tensor (quote f) (quote g)) :=
          .tensor_congr (.comp_id hQf) (.id_comp hQg)

  end Diagram

  /-- A term is related to the reading of its diagram, by induction on its
  typing. -/
  theorem quote_eval {t : Free S} {A B : Ty S} (h : t.Typing A B) :
      Free.Rel (Diagram.quote t.toDiagram) t := by
    induction h with
    | id X => exact .refl _
    | box b => exact .trans (.comp_congr (.tensor_one _) (.refl _)) (.comp_id (.box b))
    | @comp f g A B C hf hg ihf ihg =>
      rw [Free.toDiagram_comp hf hg]
      exact .trans (Diagram.quote_comp (Free.toDiagram_typing hf) (Free.toDiagram_typing hg))
        (.comp_congr ihf ihg)
    | @tensor f g A B C D hf hg ihf ihg =>
      exact .trans (Diagram.quote_tensor (Free.toDiagram_typing hf) (Free.toDiagram_typing hg))
        (.tensor_congr ihf ihg)

  /-! ### An axiom of the level, as diagrams

  An axiom relates the diagrams of its two sides, in any context, and the
  readings of those diagrams: the steps of the level are its axioms. -/

  namespace Diagram

    /-- An axiom holds of the diagrams of its two sides, whiskered. -/
    theorem rel_ax_whisker {A B : Ty S} {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u)
        (X Y : Ty S) :
        Cat.Arrow.Rel
          (⟨t.val.toDiagram.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩ :
            Diagram S (Ty S))
          ⟨u.val.toDiagram.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩ := by
      have hT := typing_whisker_inside (P := Ty S) (Free.toDiagram_typing t.property) X Y
      have hU := typing_whisker_inside (P := Ty S) (Free.toDiagram_typing u.property) X Y
      have e := Cat.Arrow.Rel.step (pre := []) (post := []) (X := X * A * Y) (Y := X * B * Y)
        (show Cat.Congruence.Step _ _ from Layer.Step.ax (P := Ty S) X Y h)
        (by rw [List.nil_append, List.append_nil]; exact hT)
        (by rw [List.nil_append, List.append_nil]; exact hU)
      simpa only [List.nil_append, List.append_nil] using e

    /-- An axiom holds of the diagrams of its two sides. -/
    theorem rel_ax {A B : Ty S} {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u) :
        Cat.Arrow.Rel (t.val.toDiagram : Diagram S (Ty S)) u.val.toDiagram := by
      have ht := Free.toDiagram_typing (P := Ty S) t.property
      have hu := Free.toDiagram_typing (P := Ty S) u.property
      have e := rel_ax_whisker h 1 1
      rwa [← whisker_eq ht, ← whisker_eq hu, whisker_one_one ht, whisker_one_one hu] at e

    /-- An axiom whiskered, read back, is the axiom between two identities. -/
    theorem quote_ax_whisker {A B : Ty S} {t u : Free.Hom S A B} (h : Free.Axioms.Ax t u)
        (X Y : Ty S) :
        Free.Rel
          (quote ⟨t.val.toDiagram.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩)
          (quote ⟨u.val.toDiagram.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩) :=
      calc Free.Rel
            (quote ⟨t.val.toDiagram.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩)
            (.tensor (.id X) (.tensor (quote t.val.toDiagram) (.id Y))) :=
          quote_whisker (Free.toDiagram_typing t.property) X Y
        Free.Rel _ (.tensor (.id X) (.tensor (quote u.val.toDiagram) (.id Y))) :=
          .tensor_congr (.refl _) (.tensor_congr
            (.trans (quote_eval t.property) (.trans (.ax h) (.symm (quote_eval u.property))))
            (.refl _))
        Free.Rel _
            (quote ⟨u.val.toDiagram.inside.map (Layer.whisker X · Y), X * A * Y, X * B * Y⟩) :=
          .symm (quote_whisker (Free.toDiagram_typing u.property) X Y)

    /-- Layers then layers read back as the composite of their readings. -/
    theorem quote_foldr {ls post : List (Layer S (Ty S))} {X Y Z : Ty S}
        (h : Cat.Arrow.Typing ⟨ls, X, Y⟩ X Y) (h' : Cat.Arrow.Typing ⟨post, Y, Z⟩ Y Z) :
        Free.Rel (ls.foldr (.comp ·.quote ·) (post.foldr (.comp ·.quote ·) (.id Z)))
          (.comp (quote ⟨ls, X, Y⟩) (quote ⟨post, Y, Z⟩)) := by
      have e := quote_append h h'
      rwa [show quote ⟨ls ++ post, X, Z⟩ =
        ls.foldr (.comp ·.quote ·) (post.foldr (.comp ·.quote ·) (.id Z)) from
        List.foldr_append ..] at e

    /-- Related diagrams read back as related terms: by induction on the
    relation, an interchange anywhere in a diagram being `bifunctoriality`
    and an axiom of the level itself. -/
    theorem quote_congr {f g : Diagram S (Ty S)} (h : Cat.Arrow.Rel f g) :
        Free.Rel (quote f) (quote g) := by
      induction h with
      | refl => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih ih' => exact .trans ih ih'
      | @step pre ls ls' post X Y s hl hr =>
        show Free.Rel ((pre ++ ls ++ post).foldr (.comp ·.quote ·) (.id Y))
          ((pre ++ ls' ++ post).foldr (.comp ·.quote ·) (.id Y))
        simp only [List.foldr_append]
        refine quote_foldr_congr pre ?_
        cases s with
        | interchange s => exact Layer.Interchange.quote s _
        | @ax A B t u X' Y' h =>
          have hT := typing_whisker_inside (P := Ty S) (Free.toDiagram_typing t.property) X' Y'
          have hU := typing_whisker_inside (P := Ty S) (Free.toDiagram_typing u.property) X' Y'
          by_cases hn : (t.val.toDiagram : Diagram S (Ty S)).inside = [] ∧
              (u.val.toDiagram : Diagram S (Ty S)).inside = []
          · rw [hn.1, hn.2]
            exact .refl _
          · have hpost : Cat.Arrow.Typing ⟨post, X' * B * Y', Y⟩ (X' * B * Y') Y := by
              by_cases h1 : (t.val.toDiagram : Diagram S (Ty S)).inside = []
              · exact typing_post (by simpa using fun h2 => hn ⟨h1, h2⟩) hU hr
              · exact typing_post (by simpa using h1) hT hl
            exact (quote_foldr hT hpost).trans <| .trans
              (.comp_congr (quote_ax_whisker h X' Y') (.refl _)) (quote_foldr hU hpost).symm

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
    /-- A type beside the diagram of a word is the diagram of the longer word. -/
    theorem id_tensor_toDiagram (X : Ty S) (cs : List (Component S (Ty S))) :
        Diagram.tensor (Diagram.id X) (toDiagram ⟨cs⟩) = toDiagram ⟨.plumbing X :: cs⟩ := by
      have hb : boxes ⟨.plumbing X :: cs⟩ = boxes ⟨cs⟩ := by simp [boxes, Component.isBox]
      have hd : dom ⟨.plumbing X :: cs⟩ = X * dom ⟨cs⟩ := List.prod_cons
      have hc : cod ⟨.plumbing X :: cs⟩ = X * cod ⟨cs⟩ := List.prod_cons
      by_cases h : (boxes ⟨cs⟩).isEmpty = true
      · rw [toDiagram_of_isEmpty h, toDiagram_of_isEmpty (hb ▸ h), hd,
          Diagram.tensor_eq (f := Diagram.id X) (g := Diagram.id _) (.id X) (.id _)]
        rfl
      · have ht : Cat.Arrow.Typing (⟨[⟨normalise cs⟩], dom ⟨cs⟩, cod ⟨cs⟩⟩ : Diagram S (Ty S))
            (dom ⟨cs⟩) (cod ⟨cs⟩) :=
          .cons (typing_normalise fun e => h (List.isEmpty_iff.2 e)) (.id _)
        rw [toDiagram_of_not_isEmpty h, toDiagram_of_not_isEmpty (hb ▸ h), hd, hc,
          Diagram.tensor_eq (f := Diagram.id X) (.id X) ht]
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
        rw [toDiagram_of_isEmpty h,
          Diagram.tensor_eq (g := Diagram.id _) (Diagram.Typing.box b) (.id _), ← e]
        refine .of_eq ?_
        show Cat.Arrow.mk [Layer.whisker 1 ⟨[.box b]⟩ (dom ⟨cs⟩)] _ _ = _
        rw [hw]
      · have hm := typing_normalise (S := S) (cs := cs) fun e => h (List.isEmpty_iff.2 e)
        have ht : (⟨[.box b]⟩ : Layer S (Ty S)).tensor ⟨normalise cs⟩ =
            ⟨normalise (.box b :: cs)⟩ :=
          congrArg Layer.mk (normalise_append_normalise [.box b] cs)
        have r := Diagram.rel_tensor_left (typing_box b) hm
        rw [ht] at r
        rw [toDiagram_of_not_isEmpty h, Diagram.tensor_eq (Diagram.Typing.box b) (.cons hm (.id _))]
        exact r.symm

    /-- A word read back evaluates to its diagram, by induction on the word. -/
    theorem toDiagram_quote (cs : List (Component S (Ty S))) :
        Cat.Arrow.Rel (Layer.quote ⟨cs⟩).toDiagram (toDiagram ⟨cs⟩) := by
      induction cs with
      | nil => exact .refl _
      | cons c cs ih =>
        have ht := Free.toDiagram_typing (P := Ty S) (typing_self ⟨cs⟩).quote
        cases c with
        | plumbing X =>
          show Cat.Arrow.Rel (Diagram.tensor (Diagram.id X) (Layer.quote ⟨cs⟩).toDiagram) _
          exact (Diagram.rel_tensor (.id X) (.id X) ht (toDiagram_typing ⟨cs⟩) (.refl _)
            ih).trans (.of_eq (id_tensor_toDiagram X cs))
        | box b =>
          show Cat.Arrow.Rel (Diagram.tensor (Diagram.box b) (Layer.quote ⟨cs⟩).toDiagram) _
          exact (Diagram.rel_tensor (Diagram.Typing.box b) (Diagram.Typing.box b) ht
            (toDiagram_typing ⟨cs⟩) (.refl _) ih).trans (box_tensor_toDiagram b cs)

  end Layer

  /-- A diagram is related to the diagram of its reading, by induction on its
  typing. -/
  theorem eval_quote {f : Diagram S (Ty S)} {A B : Ty S} (h : Cat.Arrow.Typing f A B) :
      Cat.Arrow.Rel (Diagram.quote f).toDiagram f := by
    induction h with
    | id X => exact .refl _
    | @cons l ls A M B hl hls ih =>
      have hl' := Free.toDiagram_typing (P := Ty S) hl.2.quote
      have hls' := Free.toDiagram_typing (P := Ty S) (Diagram.Typing.quote hls)
      have r : Cat.Arrow.Rel l.quote.toDiagram ⟨[l], A, M⟩ := by
        have r := Layer.toDiagram_quote l.inside
        rwa [Layer.toDiagram_of_valid hl.1, (Layer.typing_iff.1 hl.2).1,
          (Layer.typing_iff.1 hl.2).2] at r
      have hl'' : Cat.Arrow.Typing (⟨[l], A, M⟩ : Diagram S (Ty S)) A M := .cons hl (.id M)
      have r' := (Cat.Arrow.Rel.comp_right (f := ⟨_, hl'⟩) (f' := ⟨_, hl''⟩) r ⟨_, hls'⟩).trans
        (Cat.Arrow.Rel.comp_left ⟨_, hl''⟩ (g := ⟨_, hls'⟩) (g' := ⟨_, hls⟩) ih)
      rw [hl'.dom_eq, hls'.cod_eq] at r'
      have e : (Diagram.quote ⟨l :: ls, A, B⟩).toDiagram = (⟨l.quote.toDiagram.inside ++
          (Diagram.quote ⟨ls, M, B⟩).toDiagram.inside, A, B⟩ : Diagram S (Ty S)) :=
        Free.toDiagram_comp hl.2.quote (Diagram.Typing.quote hls)
      rw [e]
      exact r'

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
    quote f := ⟨Diagram.quote f.val, Diagram.Typing.quote f.property⟩
    quote_congr h := Diagram.quote_congr h
    quote_map f := by
      show Free.Rel (Diagram.quote ((evalFunctor S).map f).val) f.val
      rw [Free.map_evalFunctor]
      exact quote_eval f.property
    map_quote g := by
      show Cat.Arrow.Rel ((evalFunctor S).apply (Diagram.quote g.val) _).val g.val
      rw [Free.apply_evalFunctor]
      exact eval_quote g.property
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
