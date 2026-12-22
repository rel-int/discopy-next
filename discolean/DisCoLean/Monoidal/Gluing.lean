import DisCoLean.Monoidal.Congruence

/-!
# Gluing: the plumbing of a level, presented by its structural boxes

`Diagram S P` absorbs the plumbing `P` of a level into its layers, as
`symmetric.Diagram` does its permutations, while the free category of the
level is `Free S'` on the signature `S'` of `Signature.extend`, with a box for
each structural generator, e.g. `Swap`. A `Gluing` presents `P` by these
generators: `eval` sends a generator to its plumbing and `word` writes
plumbing as a diagram of generators, e.g. a permutation as adjacent swaps.

`Gluing.absorb` sends a typed diagram on `S'` to one on `P`: a structural
box becomes its plumbing, a type the plumbing of its identity, and each
layer is normalised. `Gluing.expand` sends one back: a layer is the tensor
of its components, a box kept and a plumbing replaced by its word. Neither
composite is the identity on the nose: a word of several generators absorbs
to as many layers of plumbing, and a layer of several boxes expands to as
many layers. They are inverse up to the congruence of each side, which is
what the gluing still owes: consecutive layers of plumbing merge into their
composition by `Layer.Merge`, and reading a plumbing component back as a word
needs the axioms of the level, e.g. the naturality of `Swap`, which is
`Layer.Slide` on the plumbing side.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P]

/-- The signature of a level with its structural generators as boxes:
`symmetric.Signature.toMonoidal`, for `Swap`. -/
@[reducible] def Signature.extend (S : Signature) (Structural : Type)
    (dom cod : Structural → Ty S) : Signature :=
  { Ob := S.Ob, Box := S.Box ⊕ Structural, dom := Sum.elim S.dom dom, cod := Sum.elim S.cod cod }

instance {Structural : Type} {dom cod : Structural → Ty S} [h : DecidableEq S.Ob] :
    DecidableEq (S.extend Structural dom cod).Ob := h

/-- A presentation of the plumbing `P` by structural generators: each one
evaluates to plumbing other than a type, as a swap does, and plumbing is
written as a word of generators between its domain and its codomain. -/
structure Gluing (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq S.Ob]
    [IsEmpty S.Bubble] where
  Structural : Type
  dom : Structural → Ty S
  cod : Structural → Ty S
  eval : Structural → P
  dom_eval (s : Structural) : Plumbing.dom (S := S) (eval s) = dom s
  cod_eval (s : Structural) : Plumbing.cod (S := S) (eval s) = cod s
  /-- A generator is not a type: `Layer.boxes` lists it. -/
  eval_ne_id (s : Structural) : eval s ≠ Plumbing.id (S := S) (dom s)
  word (p : P) : List (Layer (S.extend Structural dom cod) (Ty (S.extend Structural dom cod)))
  word_typing (p : P) : Cat.Arrow.Typing
    (⟨word p, Plumbing.dom (S := S) p, Plumbing.cod (S := S) p⟩ :
      Diagram (S.extend Structural dom cod) (Ty (S.extend Structural dom cod)))
    (Plumbing.dom (S := S) p) (Plumbing.cod (S := S) p)

namespace Gluing

  variable [DecidableEq S.Ob] [IsEmpty S.Bubble] [DecidableEq P] (G : Gluing S P)

  /-- The signature of the level: its boxes and its generators. -/
  @[reducible] def signature : Signature := S.extend G.Structural G.dom G.cod

  /-- A component of a layer on `signature`, as one on `P`: a type is the
  plumbing of its identity, a box itself and a generator its plumbing. -/
  def absorbComponent : Layer.Component G.signature (Ty G.signature) → Layer.Component S P
    | .plumbing X => .ty X
    | .box (.box (.inl b)) => .box (.box b)
    | .box (.box (.inr s)) => .plumbing (G.eval s)
    | .box (.bubble b _) => b.elim

  omit [DecidableEq P] in
  theorem dom_absorbComponent (c : Layer.Component G.signature (Ty G.signature)) :
      (G.absorbComponent c).dom = c.dom := by
    rcases c with X | ((b | s) | ⟨b, _⟩)
    · exact Plumbing.dom_id (S := S) (P := P) X
    · rfl
    · exact G.dom_eval s
    · exact b.elim

  omit [DecidableEq P] in
  theorem cod_absorbComponent (c : Layer.Component G.signature (Ty G.signature)) :
      (G.absorbComponent c).cod = c.cod := by
    rcases c with X | ((b | s) | ⟨b, _⟩)
    · exact Plumbing.cod_id (S := S) (P := P) X
    · rfl
    · exact G.cod_eval s
    · exact b.elim

  omit [DecidableEq P] in
  /-- A box absorbs to a box: a generator is not a type. -/
  theorem isBox_absorbComponent {c : Layer.Component G.signature (Ty G.signature)}
      (h : c.isBox) : (G.absorbComponent c).isBox := by
    rcases c with X | ((b | s) | ⟨b, _⟩)
    · exact (h rfl).elim
    · trivial
    · show G.eval s ≠ Plumbing.id (S := S) (Plumbing.dom (S := S) (G.eval s))
      rw [G.dom_eval]
      exact G.eval_ne_id s
    · exact b.elim

  /-- A layer on `signature`, absorbed: its components, normalised. -/
  def absorbLayer (l : Layer G.signature (Ty G.signature)) : Layer S P :=
    ⟨Layer.normalise (l.inside.map G.absorbComponent)⟩

  omit [DecidableEq P] in
  theorem dom_map_absorbComponent (cs : List (Layer.Component G.signature (Ty G.signature))) :
      Layer.dom (⟨cs.map G.absorbComponent⟩ : Layer S P) = Layer.dom ⟨cs⟩ := by
    rw [Layer.dom, Layer.dom, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun c _ => G.dom_absorbComponent c)

  omit [DecidableEq P] in
  theorem cod_map_absorbComponent (cs : List (Layer.Component G.signature (Ty G.signature))) :
      Layer.cod (⟨cs.map G.absorbComponent⟩ : Layer S P) = Layer.cod ⟨cs⟩ := by
    rw [Layer.cod, Layer.cod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun c _ => G.cod_absorbComponent c)

  /-- A layer absorbs to a layer of the same type. -/
  theorem typing_absorbLayer {l : Layer G.signature (Ty G.signature)} {X Y : Ty S}
      (h : ExtrinsicQuiver.Typing l X Y) : ExtrinsicQuiver.Typing (G.absorbLayer l) X Y := by
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 h.2
    have hb : Layer.boxes (⟨l.inside.map G.absorbComponent⟩ : Layer S P) ≠ [] := by
      obtain ⟨c, hc, hcb⟩ := Layer.boxes_ne_nil_iff.1 h.1.2.1
      exact Layer.boxes_ne_nil_iff.2
        ⟨G.absorbComponent c, List.mem_map.2 ⟨c, hc, rfl⟩, G.isBox_absorbComponent hcb⟩
    have hw : Layer.AllWF (l.inside.map G.absorbComponent) := Layer.allWF_iff.2 fun c hc => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
      rcases c with X | ((b | s) | ⟨b, _⟩)
      · simp [absorbComponent, Layer.Component.ty, Layer.Component.WF]
      · simp [absorbComponent, Layer.Component.WF, Layer.Box.WF]
      · simp [absorbComponent, Layer.Component.WF]
      · exact b.elim
    have ht := Layer.typing_normalise hb hw
    rwa [G.dom_map_absorbComponent, G.cod_map_absorbComponent] at ht

  /-- A typed diagram on `signature`, as one on `P`: a map of typed layers. -/
  def absorb {A B : Ty S} (f : Diagram.Hom G.signature (Ty G.signature) A B) :
      Diagram.Hom S P A B :=
    Cat.Arrow.Hom.map (fun X => X) G.absorbLayer (fun h => G.typing_absorbLayer h) f

  @[simp] theorem absorb_val {A B : Ty S} (f : Diagram.Hom G.signature (Ty G.signature) A B) :
      (G.absorb f).val = ⟨f.val.inside.map G.absorbLayer, A, B⟩ := rfl

  /-- A component on `P` as a typed diagram on `signature`: a box stays and
  plumbing is its word. -/
  def expandComponent : (c : Layer.Component S P) →
      Diagram.Hom G.signature (Ty G.signature) c.dom c.cod
    | .plumbing p => ⟨⟨G.word p, _, _⟩, G.word_typing p⟩
    | .box (.box b) => Diagram.Hom.box (S := G.signature) (.inl b)
    | .box (.bubble b _) => isEmptyElim b

  /-- A word of components as a typed diagram: the tensor of its components. -/
  def expandWord : (cs : List (Layer.Component S P)) → Diagram.Hom G.signature (Ty G.signature)
      (cs.map Layer.Component.dom).prod (cs.map Layer.Component.cod).prod
    | [] => Cat.Arrow.Hom.id 1
    | c :: cs => (G.expandComponent c).tensor (expandWord cs)

  omit [DecidableEq P] in
  /-- A layer expands to a diagram of the same type. -/
  theorem typing_expandWord (l : Layer S P) : Cat.Arrow.Typing
      (⟨(G.expandWord l.inside).val.inside, l.dom, l.cod⟩ :
        Diagram G.signature (Ty G.signature)) l.dom l.cod :=
    (G.expandWord l.inside).property.self

  /-- A diagram on `P` as one on `signature`: each layer expanded, in turn. -/
  def expandArrow (f : Diagram S P) : Diagram G.signature (Ty G.signature) :=
    ⟨f.inside.flatMap fun l => (G.expandWord l.inside).val.inside, f.dom, f.cod⟩

  theorem typing_expandArrow {f : Diagram S P} {X Y : Ty S} (h : Cat.Arrow.Typing f X Y) :
      Cat.Arrow.Typing (G.expandArrow f) X Y := by
    induction h with
    | id X => exact .id X
    | @cons l ls X Y Z hl _ ih =>
      obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hl.2
      simp only [expandArrow, List.flatMap_cons]
      exact Cat.Arrow.Typing.append (G.typing_expandWord l) ih

  /-- A typed diagram on `P`, as one on `signature`. -/
  def expand {A B : Ty S} (f : Diagram.Hom S P A B) :
      Diagram.Hom G.signature (Ty G.signature) A B :=
    ⟨G.expandArrow f.val, G.typing_expandArrow f.property⟩

  @[simp] theorem expand_val {A B : Ty S} (f : Diagram.Hom S P A B) :
      (G.expand f).val = G.expandArrow f.val := rfl

end Gluing

/-- The plumbing of `monoidal` is its types, with no generator: a type is the
empty word. -/
def Gluing.ty (S : Signature) [DecidableEq S.Ob] [IsEmpty S.Bubble] : Gluing S (Ty S) where
  Structural := Empty
  dom := Empty.elim
  cod := Empty.elim
  eval := Empty.elim
  dom_eval s := s.elim
  cod_eval s := s.elim
  eval_ne_id s := s.elim
  word _ := []
  word_typing X := .id X

end DisCoLean.Monoidal
