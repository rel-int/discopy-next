import DisCoLean.Monoidal.Diagram
import DisCoLean.Cat.Congruence
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Monoidal

/-!
# Diagrams up to interchange

A level compares its diagrams up to local steps on consecutive layers, see
`Cat.Congruence`. `monoidal` has one, the interchange law, as
`monoidal.InterchangeEquation`: a layer `l ⊗ m` is `l` then `m`, and `m` then
`l`. A level whose plumbing is more than types has two more, which hold of
types on the nose: two layers of plumbing merge into their composition,
`Layer.Merge`, and a box slides through the plumbing under it, `Layer.Slide`,
as `symmetric.Slide`. A level below adds its own axioms and inherits the
instance of this file: the laws of `abc.MonoidalCategory` are proved once,
from the interchange step alone, for every level.
-/

namespace DisCoLean.Monoidal

open CategoryTheory Extrinsic

variable {S : Signature} {P : Type} [Monoid P] [Plumbing S P] [DecidableEq P]

/-- The interchange law, as directed generators on layers. -/
inductive Layer.Interchange : List (Layer S P) → List (Layer S P) → Type
  | left (l m : Layer S P) : Interchange [l.tensor m] [l.whisker 1 m.dom, m.whisker l.cod 1]
  | right (l m : Layer S P) : Interchange [l.tensor m] [m.whisker l.dom 1, l.whisker 1 m.cod]

/-- An interchange whiskered is an interchange, of the left layer whiskered
on the left and the right one on the right. -/
def Layer.Interchange.whisker {ls ls' : List (Layer S P)} (h : Interchange ls ls')
    (X Y : Ty S) :
    Interchange (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | left l m =>
    have e := Interchange.left (l.whisker X 1) (m.whisker 1 Y)
    rw [← Layer.whisker_tensor] at e
    simpa [Layer.whisker_whisker, Layer.dom_whisker, Layer.cod_whisker, mul_assoc] using e
  | right l m =>
    have e := Interchange.right (l.whisker X 1) (m.whisker 1 Y)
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

/-- The steps a level compares its diagrams up to: the interchange law, the
merge of two layers of plumbing, the slide of a box through plumbing, and the
axioms its plumbing does not absorb. A step holds in any context, below and
above by `Cat.Arrow.Rel` and on both sides by `whisker`. -/
class Congruence (S : Signature) (P : Type) [Monoid P] [Plumbing S P] [Plumbing.Natural S P]
    [DecidableEq P] extends Cat.Congruence (Layer S P) where
  interchange {ls ls' : List (Layer S P)} : Layer.Interchange ls ls' → Generator ls ls'
  merge {ls ls' : List (Layer S P)} : Layer.Merge ls ls' → Generator ls ls'
  slide {ls ls' : List (Layer S P)} : Layer.Slide ls ls' → Generator ls ls'
  /-- A generator whiskered is a generator. -/
  whisker {ls ls' : List (Layer S P)} (X Y : Ty S) : Generator ls ls' →
    Generator (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y))

/-- The steps of a level whose plumbing absorbs none of its axioms: the
interchange law, the merge, the slide, and each axiom evaluated and whiskered. -/
inductive Layer.Step [Plumbing.Natural S P] [Free.Axioms S] :
    List (Layer S P) → List (Layer S P) → Type
  | interchange {ls ls' : List (Layer S P)} : Interchange ls ls' → Step ls ls'
  | merge {ls ls' : List (Layer S P)} : Merge ls ls' → Step ls ls'
  | slide {ls ls' : List (Layer S P)} : Slide ls ls' → Step ls ls'
  | ax {A B : Ty S} {t u : Free.Hom S A B} (X Y : Ty S) : Free.Axioms.Ax t u →
      Step (t.val.toDiagram.inside.map (Layer.whisker X · Y))
        (u.val.toDiagram.inside.map (Layer.whisker X · Y))

def Layer.Step.whisker [Plumbing.Natural S P] [Free.Axioms S] {ls ls' : List (Layer S P)}
    (h : Step ls ls') (X Y : Ty S) :
    Step (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y)) := by
  cases h with
  | interchange h => exact .interchange (h.whisker X Y)
  | merge h => exact .merge (h.whisker X Y)
  | slide h => exact .slide (h.whisker X Y)
  | ax X' Y' h =>
    have e : ∀ ms : List (Layer S P), (ms.map (Layer.whisker X' · Y')).map (Layer.whisker X · Y) =
        ms.map (Layer.whisker (X * X') · (Y' * Y)) := fun ms => by
      simp [List.map_map, Function.comp_def, Layer.whisker_whisker]
    rw [e, e]
    exact .ax _ _ h

/-- A level compares its diagrams up to interchange and its axioms: up to
interchange alone for `monoidal`, which has none. -/
@[reducible] def Congruence.ofAxioms (S : Signature) (P : Type) [Monoid P] [Plumbing S P]
    [Plumbing.Natural S P] [DecidableEq P] [Free.Axioms S] : Congruence S P where
  Generator := Layer.Step
  interchange := .interchange
  merge := .merge
  slide := .slide
  whisker X Y h := h.whisker X Y

instance [DecidableEq S.Ob] [Free.Axioms S] : Congruence S (Ty S) := .ofAxioms S (Ty S)

/-- Whiskering preserves an oriented step and its direction. -/
def Congruence.whiskerStep [Plumbing.Natural S P] [Congruence S P] {ls ls' : List (Layer S P)}
    (X Y : Ty S) : Cat.Congruence.Step ls ls' →
      Cat.Congruence.Step (ls.map (Layer.whisker X · Y)) (ls'.map (Layer.whisker X · Y))
  | .forward s => .forward (Congruence.whisker X Y s)
  | .backward s => .backward (Congruence.whisker X Y s)

namespace Diagram

  variable [Plumbing.Natural S P] [Congruence S P] {A B C D A' B' C' : Ty S}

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
      (.forward (Congruence.interchange (.left l m))) ht h

  /-- The tensor of two layers is the right one then the left one. -/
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
      (.forward (Congruence.interchange (.right l m))) ht h

  /-- Two layers side by side go in either order: the interchange law, twice. -/
  theorem rel_interchange (l : Layer.Hom S P A B) (m : Layer.Hom S P C D) :
      (Cat.Arrow.Hom.box (l.whisker_right C)).comp (Cat.Arrow.Hom.box (m.whisker_left B)) ≈
        (Cat.Arrow.Hom.box (m.whisker_left A)).comp (Cat.Arrow.Hom.box (l.whisker_right D)) :=
    Setoid.trans (Setoid.symm (rel_tensor_left l m)) (rel_tensor_right l m)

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
      refine Setoid.trans (Cat.Arrow.Hom.comp_congr_left (rel_interchange l m) _) ?_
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
      exact Cat.Arrow.Hom.comp_congr_left (rel_exchange_layer l g) _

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

    /-- The axiom `bifunctoriality`, i.e. the interchange law: the two
    diagrams in the middle go past each other. -/
    theorem tensor_comp (f : Hom S P A B) (g : Hom S P B C) (h : Hom S P A' B')
        (k : Hom S P B' C') :
        Hom.tensor (f.comp g) (h.comp k) ≈ (f.tensor h).comp (g.tensor k) := by
      have e : Hom.tensor (f.comp g) (h.comp k) = (f.whisker_right A').comp
          (((g.whisker_right A').comp (h.whisker_left C)).comp (k.whisker_left C)) :=
        Cat.Arrow.Hom.ext (by simp)
      have e' : (f.tensor h).comp (g.tensor k) = (f.whisker_right A').comp
          (((h.whisker_left B).comp (g.whisker_right B')).comp (k.whisker_left C)) :=
        Cat.Arrow.Hom.ext (by simp)
      rw [e, e']
      exact Cat.Arrow.Hom.comp_congr_right _ (Cat.Arrow.Hom.comp_congr_left (rel_exchange g h) _)

  end Hom

  /-- The laws of `abc.MonoidalCategory` up to the steps of the level. Those of
  `abc.Category` are `Cat.Arrow.category`; `tensor_comp` is the interchange
  law, and the others hold on the nose. -/
  instance category : ExtrinsicMonoidalCategory (Ty S) (Diagram S P) where
    toExtrinsicCategory := Cat.Arrow.category
    tensor := Hom.tensor
    tensor_congr := Hom.tensor_congr
    tensor_id A B := equiv_of_eq (Hom.tensor_id A B)
    tensor_comp := Hom.tensor_comp
    tensor_assoc f g h := Cat.Arrow.Rel.of_eq (Hom.tensor_assoc f g h)
    one_tensor f := Cat.Arrow.Rel.of_eq (Hom.one_tensor f)
    tensor_one f := Cat.Arrow.Rel.of_eq (Hom.tensor_one f)

  @[simp] theorem tensor_def (f : Hom S P A B) (g : Hom S P C D) :
      ExtrinsicMonoidalCategory.tensor f g = f.tensor g := rfl

end Diagram

end DisCoLean.Monoidal
