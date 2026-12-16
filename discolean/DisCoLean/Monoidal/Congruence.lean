import DisCoLean.Monoidal.Diagram
import DisCoLean.Cat.Congruence
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Monoidal

/-!
# Diagrams up to interchange

A level compares its diagrams up to local steps on consecutive layers, see
`Cat.Congruence`. A layer `l ⊗ m` is `l` then `m`: the diagrams of every
level are premonoidal by construction, the tensor of two diagrams being the
first whiskered then the second. A monoidal level adds the interchange law,
as `monoidal.InterchangeEquation`: `l ⊗ m` is also `m` then `l`. A level
below adds its own steps and inherits the instances of this file: the laws
of `abc.PremonoidalCategory` and `abc.MonoidalCategory` are proved once, from
these two steps alone, for every level.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

/-- A layer split into its two parts, as directed generators on layers: the
left part first, and the right part first when the level has the interchange
law `I`. -/
inductive Layer.Interchange (I : Prop) : List (Layer S P) → List (Layer S P) → Type
  | left (l m : Layer S P) : Interchange I [l.tensor m] [l.whisker 1 m.dom, m.whisker l.cod 1]
  | right (_ : I) (l m : Layer S P) :
      Interchange I [l.tensor m] [m.whisker l.dom 1, l.whisker 1 m.cod]

/-- An interchange whiskered is an interchange, of the left layer whiskered
on the left and the right one on the right. -/
def Layer.Interchange.whisker {I : Prop} {ls ls' : List (Layer S P)} (h : Interchange I ls ls')
    (X Y : Ty S) :
    Interchange I (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | left l m =>
    have e := Interchange.left (I := I) (l.whisker X 1) (m.whisker 1 Y)
    rw [← Layer.whisker_tensor] at e
    simpa [Layer.whisker_whisker, Layer.dom_whisker, Layer.cod_whisker, mul_assoc] using e
  | right hi l m =>
    have e := Interchange.right hi (l.whisker X 1) (m.whisker 1 Y)
    rw [← Layer.whisker_tensor] at e
    simpa [Layer.whisker_whisker, Layer.dom_whisker, Layer.cod_whisker, mul_assoc] using e

/-- Plumbing as layers: one, or none when it is a type, as `Diagram.whisker`
drops a layer with no box left. -/
def Layer.ofPlumbing (p : P) : List (Layer S P) :=
  if p = Plumbing.id (S := S) (Plumbing.dom (S := S) p) then [] else [⟨[.plumbing p]⟩]

/-- A type is no layer. -/
@[simp] theorem Layer.ofPlumbing_ty [DecidableEq S.Ob] (X : Ty S) :
    ofPlumbing (S := S) (P := Ty S) X = [] := by
  simp [ofPlumbing]

/-- A layer of plumbing whiskered is a layer of plumbing. -/
theorem Layer.whisker_plumbing (X : Ty S) (p : P) (Y : Ty S) :
    Layer.whisker X ⟨[.plumbing p]⟩ Y =
      ⟨normalise [.plumbing (Plumbing.id X * p * Plumbing.id Y)]⟩ := by
  show Layer.mk (normalise [.plumbing (Plumbing.id X), .plumbing p, .plumbing (Plumbing.id Y)]) = _
  rw [normalise_cons_mul, normalise_cons_mul]

theorem Layer.map_whisker_ofPlumbing (X : Ty S) (p : P) (Y : Ty S) :
    (ofPlumbing p).map (Layer.whisker X · Y) = ofPlumbing ((Plumbing.id X : P) * p * Plumbing.id Y) := by
  unfold ofPlumbing
  by_cases hp : p = Plumbing.id (S := S) (Plumbing.dom (S := S) p)
  · have e : (Plumbing.id X : P) * p * Plumbing.id Y =
        (Plumbing.id (X * Plumbing.dom (S := S) p * Y) : P) := by
      conv_lhs => rw [hp]
      rw [← map_mul (Plumbing.id (S := S) (P := P)), ← map_mul (Plumbing.id (S := S) (P := P))]
    have e' : Plumbing.id (S := S) (Plumbing.dom (S := S) ((Plumbing.id X : P) * p * Plumbing.id Y)) =
        (Plumbing.id (X * Plumbing.dom (S := S) p * Y) : P) := by
      simp only [map_mul, Plumbing.dom_id (P := P)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (e.trans e'.symm)),
      List.map_nil]
  · have hne : (Plumbing.id X : P) * p * Plumbing.id Y ≠
        Plumbing.id (S := S) (Plumbing.dom (S := S) ((Plumbing.id X : P) * p * Plumbing.id Y)) :=
      fun e => hp (Plumbing.eq_id_of_mul_eq_id (Plumbing.eq_id_of_mul_eq_id e).1).2
    have h1 : (Plumbing.id X : P) * p * Plumbing.id Y ≠ 1 := fun e => hne (by rw [e, map_one, map_one])
    simp only [hp, hne, ↓reduceIte, List.map_cons, List.map_nil, whisker_plumbing]
    simp [normalise, h1, push]

/-- Two consecutive layers of plumbing merge into their composition, the
step `Permutation >> Permutation` normalises by: the composition of the
plumbing of a level is what its diagrams forget. -/
inductive Layer.Merge : List (Layer S P) → List (Layer S P) → Type
  | merge (p q : P) (h : Plumbing.cod (S := S) p = Plumbing.dom (S := S) q) :
      Merge (ofPlumbing p ++ ofPlumbing q) (ofPlumbing (Plumbing.comp p q h))

/-- A merge whiskered is a merge, of the plumbing whiskered. -/
def Layer.Merge.whisker {ls ls' : List (Layer S P)} (h : Merge ls ls') (X Y : Ty S) :
    Merge (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | merge p q h =>
    have e := Merge.merge (S := S) ((Plumbing.id X : P) * p * Plumbing.id Y)
      ((Plumbing.id X : P) * q * Plumbing.id Y)
      (by rw [map_mul, map_mul, map_mul, map_mul, Plumbing.cod_id (P := P),
        Plumbing.cod_id (P := P), Plumbing.dom_id (P := P), Plumbing.dom_id (P := P), h])
    rw [Plumbing.comp_whisker X Y h] at e
    rw [List.map_append, map_whisker_ofPlumbing, map_whisker_ofPlumbing, map_whisker_ofPlumbing]
    exact e

/-- A box slides through the plumbing under it when that plumbing carries the
codomain of the box as a block: `symmetric.Slide`, the naturality of the
plumbing, `Plumbing.Natural`. -/
inductive Layer.Slide [Plumbing.Natural S P] : List (Layer S P) → List (Layer S P) → Type
  | slide (b : S.Box) {X Y X' Y' : Ty S} {q p : P}
      (h : Plumbing.Natural.Slide X Y X' Y' (S.dom b) (S.cod b) q p) :
      Slide (Layer.whisker X ⟨[.box b]⟩ Y :: ofPlumbing q)
        (ofPlumbing p ++ [Layer.whisker X' ⟨[.box b]⟩ Y'])

/-- A slide whiskered is a slide, through the plumbing whiskered. -/
def Layer.Slide.whisker [Plumbing.Natural S P] {ls ls' : List (Layer S P)} (h : Slide ls ls')
    (W V : Ty S) : Slide (ls.map (Layer.whisker W · V)) (ls'.map (Layer.whisker W · V)) := by
  cases h with
  | slide b h =>
    have e := Slide.slide b (Plumbing.Natural.slide_whisker W V h)
    rw [List.map_cons, List.map_append, map_whisker_ofPlumbing, map_whisker_ofPlumbing,
      List.map_cons, List.map_nil, whisker_whisker, whisker_whisker]
    exact e

/-- The steps a level compares its diagrams up to, the splits of a layer
among them: the axioms its plumbing does not absorb. A step holds in any
context, below and above by `Cat.Arrow.Rel`, on both sides by `whisker`, and
inside a bubble by `bubble`. -/
class Congruence (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [DecidableEq P] extends
    Cat.Congruence (Layer S P) where
  /-- Whether the level has the interchange law: every level from `monoidal`
  on, not `premonoidal`. -/
  Interchange : Prop
  split {ls ls' : List (Layer S P)} : Layer.Interchange Interchange ls ls' → Generator ls ls'
  /-- A generator whiskered is a generator. -/
  whisker {ls ls' : List (Layer S P)} (X Y : Ty S) : Generator ls ls' →
    Generator (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y))
  /-- A generator inside a bubble, between the layers before and after it,
  is a generator. -/
  bubble (b : S.Bubble) (pre post : List (Layer S P)) {ls ls' : List (Layer S P)} :
    Generator ls ls' →
      Generator [Layer.bubble b (pre ++ ls ++ post)] [Layer.bubble b (pre ++ ls' ++ post)]

/-- The steps of a level whose plumbing absorbs none of its axioms: the
splits of a layer, and each axiom evaluated and whiskered. -/
inductive Layer.Step [Free.Axioms S] : List (Layer S P) → List (Layer S P) → Type
  | interchange {ls ls' : List (Layer S P)} :
      Interchange (Free.Axioms.Interchange S) ls ls' → Step ls ls'
  | ax {A B : Ty S} {t u : Free.Hom S A B} (X Y : Ty S) : Free.Axioms.Ax t u →
      Step (t.val.toDiagram.inside.map (Layer.whisker X · Y))
        (u.val.toDiagram.inside.map (Layer.whisker X · Y))
  | bubble (b : S.Bubble) (X Y : Ty S) (pre post : List (Layer S P)) {ls ls' : List (Layer S P)} :
      Step ls ls' → Step [(Layer.bubble b (pre ++ ls ++ post)).whisker X Y]
        [(Layer.bubble b (pre ++ ls' ++ post)).whisker X Y]

def Layer.Step.whisker [Free.Axioms S] {ls ls' : List (Layer S P)} (h : Step ls ls')
    (X Y : Ty S) : Step (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | interchange h => exact .interchange (h.whisker X Y)
  | ax X' Y' h =>
    have e : ∀ ms : List (Layer S P), (ms.map (Layer.whisker X' · Y')).map (Layer.whisker X · Y) =
        ms.map (Layer.whisker (X * X') · (Y' * Y)) := fun ms => by
      simp [List.map_map, Function.comp_def, Layer.whisker_whisker]
    rw [e, e]
    exact .ax _ _ h
  | bubble b X' Y' pre post s =>
    simpa [Layer.whisker_whisker] using Step.bubble b (X * X') (Y' * Y) pre post s

/-- A level compares its diagrams up to the splits of a layer and its
axioms: up to the splits alone for `monoidal`, which has none. -/
@[reducible] def Congruence.ofAxioms (S : Signature) (P : Type) [Monoid P] [Plumbing S P]
    [DecidableEq P] [Free.Axioms S] : Congruence S P where
  Generator := Layer.Step
  Interchange := Free.Axioms.Interchange S
  split := .interchange
  whisker X Y h := h.whisker X Y
  bubble b pre post {_ _} s := by
    simpa [Layer.bubble_whisker_one_one] using Layer.Step.bubble b 1 1 pre post s

instance [DecidableEq S.Ob] [Free.Axioms S] : Congruence S (Ty S) := .ofAxioms S (Ty S)

/-- The diagrams of a level with the interchange law have it. -/
instance [DecidableEq S.Ob] [Free.Axioms S] [h : Free.Interchange S] :
    Fact (Congruence.Interchange S (Ty S)) := h

/-- Whiskering preserves an oriented step and its direction. -/
def Congruence.whiskerStep [Congruence S P] {ls ls' : List (Layer S P)}
    (X Y : Ty S) : Cat.Congruence.Step ls ls' →
      Cat.Congruence.Step (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y))
  | .forward s => .forward (Congruence.whisker X Y s)
  | .backward s => .backward (Congruence.whisker X Y s)

/-- A step inside a bubble is a step, in either direction. -/
def Congruence.bubbleStep [Congruence S P] (b : S.Bubble) (pre post : List (Layer S P))
    {ls ls' : List (Layer S P)} : Cat.Congruence.Step ls ls' →
      Cat.Congruence.Step [Layer.bubble b (pre ++ ls ++ post)] [Layer.bubble b (pre ++ ls' ++ post)]
  | .forward s => .forward (Congruence.bubble b pre post s)
  | .backward s => .backward (Congruence.bubble b pre post s)

namespace Diagram

  variable [Congruence S P] {A B C D A' B' C' : Ty S}

  /-! ### Bubbles

  Related diagrams have related bubbles: a step inside a bubble is a step. -/

  /-- A bubble around related diagrams, on raw diagrams: by induction on the
  relation, every diagram it goes through typed as the arg of the bubble. -/
  theorem rel_bubble (b : S.Bubble) {f g : Diagram S P} (h : Cat.Arrow.Rel f g)
      (hf : Cat.Arrow.Typing f (S.argDom b) (S.argCod b)) :
      Cat.Arrow.Rel (Diagram.bubble b f) (Diagram.bubble b g) := by
    refine Cat.Arrow.InContext.eqvGen_map (Diagram.bubble b) (fun h hf => ?_) h hf
    obtain ⟨s, hl, hr⟩ := h
    obtain rfl := hf.dom_eq
    obtain rfl := hf.cod_eq
    exact Cat.Arrow.Rel.step (pre := []) (post := []) (Congruence.bubbleStep b _ _ s)
      (Hom.bubble b ⟨_, hl⟩).property (Hom.bubble b ⟨_, hr⟩).property

  /-- A bubble around a typed diagram, whiskered, as a diagram of one layer. -/
  theorem typing_bubble (b : S.Bubble) (X Y : Ty S) {as : List (Layer S P)}
      (h : Cat.Arrow.Typing (⟨as, S.argDom b, S.argCod b⟩ : Diagram S P) (S.argDom b) (S.argCod b)) :
      Cat.Arrow.Typing (⟨[(Layer.bubble b as).whisker X Y], X * S.bubbleDom b * Y,
        X * S.bubbleCod b * Y⟩ : Diagram S P) (X * S.bubbleDom b * Y) (X * S.bubbleCod b * Y) :=
    .cons (Layer.typing_whisker (Layer.typing_box' (b := .bubble b (as.map Layer.inside))
      (by simpa [Layer.Box.WF] using Diagram.chain_iff.2 h)) X Y) (.id _)

  /-- The arg of a bubble, whiskered in a typed diagram, is typed by the
  signature. -/
  theorem typing_arg {b : S.Bubble} {X Y A B : Ty S} {pre post as : List (Layer S P)}
      (h : Cat.Arrow.Typing (⟨pre ++ [(Layer.bubble b as).whisker X Y] ++ post, A, B⟩ :
        Diagram S P) A B) :
      Cat.Arrow.Typing (⟨as, S.argDom b, S.argCod b⟩ : Diagram S P) (S.argDom b) (S.argCod b) := by
    obtain ⟨_, _, hl⟩ := h.forall_mem ((Layer.bubble b as).whisker X Y) (by simp)
    exact Diagram.chain_iff.1 (Layer.allWF_of_normalise hl.1.2.2).2.1

  /-- Related diagrams have related bubbles. -/
  theorem Hom.bubble_congr (b : S.Bubble) {f g : Hom S P (S.argDom b) (S.argCod b)} (h : f ≈ g) :
      Hom.bubble b f ≈ Hom.bubble b g :=
    rel_bubble b h f.property

  /-! ### Bifunctoriality

  Two diagrams side by side go in either order: by the interchange law for
  two layers, then by induction on each diagram. -/

  /-- The tensor of two layers is the left one then the right one. -/
  theorem rel_tensor_left (l : Layer.Hom S P A B) (m : Layer.Hom S P C D) :
      Cat.Arrow.Hom.box (l.tensor m) ≈
        (Cat.Arrow.Hom.box (l.whisker_right C)).comp (Cat.Arrow.Hom.box (m.whisker_left B)) := by
    obtain ⟨l, hl⟩ := l
    obtain ⟨m, hm⟩ := m
    have ht := (Cat.Arrow.Hom.box (Layer.Hom.tensor ⟨l, hl⟩ ⟨m, hm⟩)).property
    have h := ((Cat.Arrow.Hom.box (Layer.Hom.whisker_right ⟨l, hl⟩ C)).comp
      (Cat.Arrow.Hom.box (Layer.Hom.whisker_left B ⟨m, hm⟩))).property
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hl.2
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hm.2
    exact Cat.Arrow.Rel.step (pre := []) (post := [])
      (.forward (Congruence.split (.left l m))) ht h

  variable (hi : Congruence.Interchange S P)
  include hi

  /-- The tensor of two layers is the right one then the left one, at a
  level with the interchange law. -/
  theorem rel_tensor_right (l : Layer.Hom S P A B) (m : Layer.Hom S P C D) :
      Cat.Arrow.Hom.box (l.tensor m) ≈
        (Cat.Arrow.Hom.box (m.whisker_left A)).comp (Cat.Arrow.Hom.box (l.whisker_right D)) := by
    obtain ⟨l, hl⟩ := l
    obtain ⟨m, hm⟩ := m
    have ht := (Cat.Arrow.Hom.box (Layer.Hom.tensor ⟨l, hl⟩ ⟨m, hm⟩)).property
    have h := ((Cat.Arrow.Hom.box (Layer.Hom.whisker_left A ⟨m, hm⟩)).comp
      (Cat.Arrow.Hom.box (Layer.Hom.whisker_right ⟨l, hl⟩ D))).property
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hl.2
    obtain ⟨rfl, rfl⟩ := Layer.typing_iff.1 hm.2
    exact Cat.Arrow.Rel.step (pre := []) (post := [])
      (.forward (Congruence.split (.right hi l m))) ht h

  /-- Two layers side by side go in either order: the interchange law, twice. -/
  theorem rel_interchange (l : Layer.Hom S P A B) (m : Layer.Hom S P C D) :
      (Cat.Arrow.Hom.box (l.whisker_right C)).comp (Cat.Arrow.Hom.box (m.whisker_left B)) ≈
        (Cat.Arrow.Hom.box (m.whisker_left A)).comp (Cat.Arrow.Hom.box (l.whisker_right D)) :=
    Setoid.trans (Setoid.symm (rel_tensor_left l m)) (rel_tensor_right hi l m)

  /-- A layer goes past a diagram beside it, by induction on the diagram. -/
  theorem rel_exchange_layer (l : Layer.Hom S P A B) (g : Hom S P C D) :
      (Cat.Arrow.Hom.box (l.whisker_right C)).comp (g.whisker_left B) ≈
        (g.whisker_left A).comp (Cat.Arrow.Hom.box (l.whisker_right D)) := by
    induction g using Cat.Arrow.Hom.induction with
    | id X =>
      exact equiv_of_eq (by
        rw [Hom.whisker_left_id, Hom.whisker_left_id, Cat.Arrow.Hom.comp_id,
          Cat.Arrow.Hom.id_comp])
    | @cons C N D m g ih =>
      have e : (Cat.Arrow.Hom.box (l.whisker_right C)).comp
            (Hom.whisker_left B (Cat.Arrow.Hom.cons m g)) =
          ((Cat.Arrow.Hom.box (l.whisker_right C)).comp
            (Cat.Arrow.Hom.box (Layer.Hom.whisker_left B m))).comp (Hom.whisker_left B g) :=
        Cat.Arrow.Hom.ext rfl
      have e' : (Hom.whisker_left A (Cat.Arrow.Hom.cons m g)).comp
            (Cat.Arrow.Hom.box (l.whisker_right D)) =
          (Cat.Arrow.Hom.box (Layer.Hom.whisker_left A m)).comp
            ((Hom.whisker_left A g).comp (Cat.Arrow.Hom.box (l.whisker_right D))) :=
        Cat.Arrow.Hom.ext rfl
      rw [e, e']
      refine Setoid.trans (Cat.Arrow.Hom.comp_congr_left (rel_interchange hi l m) _) ?_
      rw [Cat.Arrow.Hom.comp_assoc]
      exact Cat.Arrow.Hom.comp_congr_right _ ih

  /-- A diagram goes past a diagram beside it, by induction on the first. -/
  theorem rel_exchange (f : Hom S P A B) (g : Hom S P C D) :
      (f.whisker_right C).comp (g.whisker_left B) ≈
        (g.whisker_left A).comp (f.whisker_right D) := by
    induction f using Cat.Arrow.Hom.induction with
    | id X =>
      exact equiv_of_eq (by
        rw [Hom.whisker_right_id, Hom.whisker_right_id, Cat.Arrow.Hom.id_comp,
          Cat.Arrow.Hom.comp_id])
    | @cons A M B l f ih =>
      have e : (Hom.whisker_right (Cat.Arrow.Hom.cons l f) C).comp (g.whisker_left B) =
          (Cat.Arrow.Hom.box (Layer.Hom.whisker_right l C)).comp
            ((Hom.whisker_right f C).comp (g.whisker_left B)) :=
        Cat.Arrow.Hom.ext rfl
      have e' : (g.whisker_left A).comp (Hom.whisker_right (Cat.Arrow.Hom.cons l f) D) =
          ((g.whisker_left A).comp (Cat.Arrow.Hom.box (Layer.Hom.whisker_right l D))).comp
            (Hom.whisker_right f D) :=
        Cat.Arrow.Hom.ext (by simp)
      rw [e, e']
      refine Setoid.trans (Cat.Arrow.Hom.comp_congr_right _ ih) ?_
      rw [← Cat.Arrow.Hom.comp_assoc]
      exact Cat.Arrow.Hom.comp_congr_left (rel_exchange_layer hi l g) _

  omit hi

  namespace Hom

    /-- Whiskering on the right is a congruence: a step whiskered is a step. -/
    theorem whisker_right_congr {f f' : Hom S P A B} (h : f ≈ f') (Y : Ty S) :
        f.whisker_right Y ≈ f'.whisker_right Y :=
      Cat.Arrow.Rel.map (· * Y) (Layer.whisker 1 · Y) (fun hl => Layer.typing_whisker_right hl Y)
        (Congruence.whiskerStep 1 Y) h

    /-- Whiskering on the left is a congruence. -/
    theorem whisker_left_congr (X : Ty S) {f f' : Hom S P A B} (h : f ≈ f') :
        f.whisker_left X ≈ f'.whisker_left X :=
      Cat.Arrow.Rel.map (X * ·) (Layer.whisker X · 1) (fun hl => Layer.typing_whisker_left X hl)
        (Congruence.whiskerStep X 1) h

    /-- The tensor is a congruence, as whiskering and composition are. -/
    theorem tensor_congr {f f' : Hom S P A B} {g g' : Hom S P C D} (h : f ≈ f') (h' : g ≈ g') :
        f.tensor g ≈ f'.tensor g' :=
      Setoid.trans (Cat.Arrow.Hom.comp_congr_left (whisker_right_congr h C) _)
        (Cat.Arrow.Hom.comp_congr_right _ (whisker_left_congr B h'))

    /-- The axiom `bifunctoriality`, i.e. the interchange law, at a level
    that has it: the two diagrams in the middle go past each other. -/
    theorem tensor_comp (hi : Congruence.Interchange S P) (f : Hom S P A B) (g : Hom S P B C) (h : Hom S P A' B')
        (k : Hom S P B' C') :
        Hom.tensor (f.comp g) (h.comp k) ≈ (f.tensor h).comp (g.tensor k) := by
      have e : Hom.tensor (f.comp g) (h.comp k) = (f.whisker_right A').comp
          (((g.whisker_right A').comp (h.whisker_left C)).comp (k.whisker_left C)) :=
        Cat.Arrow.Hom.ext (by simp)
      have e' : (f.tensor h).comp (g.tensor k) = (f.whisker_right A').comp
          (((h.whisker_left B).comp (g.whisker_right B')).comp (k.whisker_left C)) :=
        Cat.Arrow.Hom.ext (by simp)
      rw [e, e']
      exact Cat.Arrow.Hom.comp_congr_right _
        (Cat.Arrow.Hom.comp_congr_left (rel_exchange hi g h) _)

  end Hom

  /-- The laws of `abc.PremonoidalCategory` up to the steps of the level.
  Those of `abc.Category` are `Cat.Arrow.category`, and the others hold on the
  nose. -/
  instance premonoidal : ExtrinsicPremonoidalCategory (Ty S) (Diagram S P) where
    toExtrinsicCategory := Cat.Arrow.category
    tensor := Hom.tensor
    tensor_congr := Hom.tensor_congr
    tensor_id A B := equiv_of_eq (Hom.tensor_id A B)
    left_whiskering X _ _ _ f g := equiv_of_eq (Hom.left_whiskering X f g)
    right_whiskering f g X := equiv_of_eq (Hom.right_whiskering f g X)
    tensor_whiskering f g := equiv_of_eq (Hom.tensor_whiskering f g)
    tensor_assoc f g h := Cat.Arrow.Rel.of_eq (Hom.tensor_assoc f g h)
    one_tensor f := Cat.Arrow.Rel.of_eq (Hom.one_tensor f)
    tensor_one f := Cat.Arrow.Rel.of_eq (Hom.tensor_one f)

  /-- The laws of `abc.MonoidalCategory`, at a level with the interchange law. -/
  instance category [Fact (Congruence.Interchange S P)] :
      ExtrinsicMonoidalCategory (Ty S) (Diagram S P) where
    toExtrinsicPremonoidalCategory := premonoidal
    tensor_comp := Hom.tensor_comp Fact.out

  @[simp] theorem tensor_def (f : Hom S P A B) (g : Hom S P C D) :
      ExtrinsicPremonoidalCategory.tensor f g = f.tensor g := rfl

end Diagram

end DisCoLean.Monoidal
