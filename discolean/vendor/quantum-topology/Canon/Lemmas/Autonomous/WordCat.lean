import Canon.Lemmas.Autonomous.WordCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The word presentation of a strict autonomous category

Given labels with a duality bijection and boxes whose inputs and outputs are lists of labels,
the objects of the word category are lists of labels and its morphisms are words of slabs
(one generator, a box, a cup or a cap, between passive strands), modulo the interchange of two
slabs with disjoint supports and the two zig-zag relations.  The tensor product is concatenation.
The category is rigid: the right dual of a list is the reversed list of dual labels.

This is the combinatorial side of the Joyal-Street theorem on planar diagrams of autonomous
categories: a sweep of a planar diagram reads off such a word.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

variable {S : Sig.{u}}

/-- A word of slabs is a path from `X` to `Y`. -/
def IsPath : List S.Label → List (Slab S) → List S.Label → Prop
  | X, [], Y => X = Y
  | X, s :: w, Y => X = s.src ∧ IsPath s.tgt w Y

/-- Paths compose: a path from `X` to `Y` followed by a path from `Y` to `Z` is a path from `X` to
`Z`. -/
theorem IsPath.append {X Y Z : List S.Label} {w w' : List (Slab S)}
    (h : IsPath X w Y) (h' : IsPath Y w' Z) : IsPath X (w ++ w') Z := by
  induction w generalizing X with
  | nil => cases h; exact h'
  | cons s w ih => exact ⟨h.1, ih h.2⟩

/-- Adding passive strands on the left of a slab. -/
def Slab.addLeft (Z : List S.Label) (s : Slab S) : Slab S := ⟨Z ++ s.left, s.gen, s.right⟩

/-- Adding passive strands on the right of a slab. -/
def Slab.addRight (Z : List S.Label) (s : Slab S) : Slab S := ⟨s.left, s.gen, s.right ++ Z⟩

/-- Passive strands added on the left of a slab are added on the left of its source. -/
@[simp] theorem Slab.addLeft_src (Z : List S.Label) (s : Slab S) :
    (s.addLeft Z).src = Z ++ s.src := by simp [Slab.addLeft, Slab.src]
/-- Passive strands added on the left of a slab are added on the left of its target. -/
@[simp] theorem Slab.addLeft_tgt (Z : List S.Label) (s : Slab S) :
    (s.addLeft Z).tgt = Z ++ s.tgt := by simp [Slab.addLeft, Slab.tgt]
/-- Passive strands added on the right of a slab are added on the right of its source. -/
@[simp] theorem Slab.addRight_src (Z : List S.Label) (s : Slab S) :
    (s.addRight Z).src = s.src ++ Z := by simp [Slab.addRight, Slab.src]
/-- Passive strands added on the right of a slab are added on the right of its target. -/
@[simp] theorem Slab.addRight_tgt (Z : List S.Label) (s : Slab S) :
    (s.addRight Z).tgt = s.tgt ++ Z := by simp [Slab.addRight, Slab.tgt]

/-- Adding no strands on the left changes nothing. -/
@[simp] theorem Slab.addLeft_nil : (Slab.addLeft ([] : List S.Label)) = id := by
  funext s; cases s; rfl
/-- Adding no strands on the right changes nothing. -/
@[simp] theorem Slab.addRight_nil : (Slab.addRight ([] : List S.Label)) = id := by
  funext s; cases s; simp [Slab.addRight]
/-- Adding strands on the left twice adds the concatenation of the two lists. -/
@[simp] theorem Slab.addLeft_comp_addLeft (Z Z' : List S.Label) :
    Slab.addLeft Z ∘ Slab.addLeft Z' = Slab.addLeft (Z ++ Z') := by
  funext s; simp [Slab.addLeft]
/-- Adding strands on the right twice adds the concatenation of the two lists. -/
@[simp] theorem Slab.addRight_comp_addRight (Z Z' : List S.Label) :
    Slab.addRight Z ∘ Slab.addRight Z' = Slab.addRight (Z' ++ Z) := by
  funext s; simp [Slab.addRight]
/-- Adding strands on the left and adding strands on the right commute. -/
@[simp] theorem Slab.addRight_comp_addLeft (Z Z' : List S.Label) :
    Slab.addRight Z ∘ Slab.addLeft Z' = Slab.addLeft Z' ∘ Slab.addRight Z := rfl

/-- A path stays a path when passive strands are added on the left of all its slabs. -/
theorem IsPath.addLeft (Z : List S.Label) {X Y : List S.Label} {w : List (Slab S)}
    (h : IsPath X w Y) : IsPath (Z ++ X) (w.map (Slab.addLeft Z)) (Z ++ Y) := by
  induction w generalizing X with
  | nil => cases h; rfl
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    exact ⟨by simp, by simpa using ih h2⟩

/-- A path stays a path when passive strands are added on the right of all its slabs. -/
theorem IsPath.addRight (Z : List S.Label) {X Y : List S.Label} {w : List (Slab S)}
    (h : IsPath X w Y) : IsPath (X ++ Z) (w.map (Slab.addRight Z)) (Y ++ Z) := by
  induction w generalizing X with
  | nil => cases h; rfl
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    exact ⟨by simp, by simpa using ih h2⟩

/-- The basic relations: interchange of two slabs with disjoint supports and the two zig-zags. -/
inductive Basic : List (Slab S) → List (Slab S) → Prop
  | interchange (l m r : List S.Label) (g g' : Gen S) :
      Basic [⟨l, g, m ++ (g'.dom ++ r)⟩, ⟨l ++ (g.cod ++ m), g', r⟩]
        [⟨l ++ (g.dom ++ m), g', r⟩, ⟨l, g, m ++ (g'.cod ++ r)⟩]
  | zig (l r : List S.Label) (x : S.Label) :
      Basic [⟨l, .cup x, x :: r⟩, ⟨l ++ [x], .cap x, r⟩] []
  | zag (l r : List S.Label) (x : S.Label) :
      Basic [⟨l ++ [S.dual x], .cup x, r⟩, ⟨l, .cap x, S.dual x :: r⟩] []

/-- One rewriting step inside a word. -/
inductive Step : List (Slab S) → List (Slab S) → Prop
  | mk (p q : List (Slab S)) {u v : List (Slab S)} (h : Basic u v) :
      Step (p ++ (u ++ q)) (p ++ (v ++ q))

/-- A rewriting step may be performed behind a fixed prefix. -/
theorem Step.append_left (p : List (Slab S)) {w w' : List (Slab S)} (h : Step w w') :
    Step (p ++ w) (p ++ w') := by
  obtain ⟨p', q, h⟩ := h
  simpa [List.append_assoc] using Step.mk (p ++ p') q h

/-- A rewriting step may be performed in front of a fixed suffix. -/
theorem Step.append_right (q : List (Slab S)) {w w' : List (Slab S)} (h : Step w w') :
    Step (w ++ q) (w' ++ q) := by
  obtain ⟨p, q', h⟩ := h
  simpa [List.append_assoc] using Step.mk p (q' ++ q) h

/-- The basic relations are stable under adding passive strands on the left. -/
theorem Basic.addLeft (Z : List S.Label) {u v : List (Slab S)} (h : Basic u v) :
    Basic (u.map (Slab.addLeft Z)) (v.map (Slab.addLeft Z)) := by
  cases h with
  | interchange l m r g g' =>
    simpa [Slab.addLeft, List.append_assoc] using Basic.interchange (Z ++ l) m r g g'
  | zig l r x => simpa [Slab.addLeft, List.append_assoc] using Basic.zig (Z ++ l) r x
  | zag l r x => simpa [Slab.addLeft, List.append_assoc] using Basic.zag (Z ++ l) r x

/-- The basic relations are stable under adding passive strands on the right. -/
theorem Basic.addRight (Z : List S.Label) {u v : List (Slab S)} (h : Basic u v) :
    Basic (u.map (Slab.addRight Z)) (v.map (Slab.addRight Z)) := by
  cases h with
  | interchange l m r g g' =>
    simpa [Slab.addRight, List.append_assoc] using Basic.interchange l m (r ++ Z) g g'
  | zig l r x => simpa [Slab.addRight, List.append_assoc] using Basic.zig l (r ++ Z) x
  | zag l r x => simpa [Slab.addRight, List.append_assoc] using Basic.zag l (r ++ Z) x

/-- A rewriting step stays one when passive strands are added on the left of all slabs. -/
theorem Step.addLeft (Z : List S.Label) {w w' : List (Slab S)} (h : Step w w') :
    Step (w.map (Slab.addLeft Z)) (w'.map (Slab.addLeft Z)) := by
  obtain ⟨p, q, h⟩ := h
  simpa using Step.mk (p.map (Slab.addLeft Z)) (q.map (Slab.addLeft Z)) (h.addLeft Z)

/-- A rewriting step stays one when passive strands are added on the right of all slabs. -/
theorem Step.addRight (Z : List S.Label) {w w' : List (Slab S)} (h : Step w w') :
    Step (w.map (Slab.addRight Z)) (w'.map (Slab.addRight Z)) := by
  obtain ⟨p, q, h⟩ := h
  simpa using Step.mk (p.map (Slab.addRight Z)) (q.map (Slab.addRight Z)) (h.addRight Z)

/-- The objects of the word category: lists of labels. -/
def Obj (S : Sig.{u}) : Type u := List S.Label

/-- The object of the word category with a given list of labels. -/
def Obj.mk (l : List S.Label) : Obj S := l

/-- The underlying list of labels of an object. -/
def Obj.as (X : Obj S) : List S.Label := X

/-- The list of labels of the object made from a list is that list. -/
@[simp] theorem Obj.as_mk (l : List S.Label) : (Obj.mk l : Obj S).as = l := rfl

/-- Every object is the object made from its list of labels. -/
@[simp] theorem Obj.mk_as (X : Obj S) : Obj.mk X.as = X := rfl

/-- Objects with the same list of labels are equal. -/
@[ext] theorem Obj.ext {X Y : Obj S} (h : X.as = Y.as) : X = Y := h

/-- A typed word: a word of slabs which is a path from `X` to `Y`. -/
structure Word (X Y : Obj S) : Type u where
  /-- the slabs -/
  slabs : List (Slab S)
  /-- they form a path -/
  isPath : IsPath X.as slabs Y.as

/-- The rewriting relation on typed words. -/
def Word.Rel {X Y : Obj S} (f g : Word X Y) : Prop := Step f.slabs g.slabs

/-- Morphisms of the word category: typed words modulo the relations. -/
def Hom (X Y : Obj S) : Type u := Quot (Word.Rel (X := X) (Y := Y))

/-- The empty word between equal objects. -/
def Word.ofEq {X Y : Obj S} (h : X.as = Y.as) : Word X Y := ⟨[], h⟩

/-- Concatenation of typed words. -/
def Word.comp {X Y Z : Obj S} (f : Word X Y) (g : Word Y Z) : Word X Z :=
  ⟨f.slabs ++ g.slabs, f.isPath.append g.isPath⟩

/-- Passive strands on the left. -/
def Word.whiskerLeft (Z : Obj S) {X Y : Obj S} (f : Word X Y) :
    Word (Obj.mk (Z.as ++ X.as)) (Obj.mk (Z.as ++ Y.as)) :=
  ⟨f.slabs.map (Slab.addLeft Z.as), f.isPath.addLeft Z.as⟩

/-- Passive strands on the right. -/
def Word.whiskerRight {X Y : Obj S} (f : Word X Y) (Z : Obj S) :
    Word (Obj.mk (X.as ++ Z.as)) (Obj.mk (Y.as ++ Z.as)) :=
  ⟨f.slabs.map (Slab.addRight Z.as), f.isPath.addRight Z.as⟩

/-- The word category: its morphisms are the classes of typed words, composed by concatenation. -/
instance : Category.{u} (Obj S) where
  Hom := Hom
  id X := Quot.mk _ (Word.ofEq rfl)
  comp := Quot.map₂ Word.comp
    (fun _ _ _ h => Step.append_left _ h) (fun _ _ _ h => Step.append_right _ h)
  id_comp := by
    rintro X Y ⟨f⟩
    rfl
  comp_id := by
    rintro X Y ⟨f⟩
    exact congrArg (Quot.mk _) (by cases f; simp [Word.comp, Word.ofEq])
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact congrArg (Quot.mk _) (by simp [Word.comp])

/-- The class of a typed word. -/
def homMk {X Y : Obj S} (f : Word X Y) : X ⟶ Y := Quot.mk _ f

/-- Words related by one rewriting step have the same class. -/
theorem homMk_sound {X Y : Obj S} {f g : Word X Y} (h : Step f.slabs g.slabs) :
    homMk f = homMk g := Quot.sound h

/-- Typed words with the same slabs have the same class. -/
theorem homMk_congr {X Y : Obj S} {f g : Word X Y} (h : f.slabs = g.slabs) :
    homMk f = homMk g := by
  cases f; cases g; cases h; rfl

/-- The composite of the classes of two words is the class of their concatenation. -/
theorem homMk_comp {X Y Z : Obj S} (f : Word X Y) (g : Word Y Z) :
    homMk f ≫ homMk g = homMk (f.comp g) := rfl

/-- The identity of an object is the class of the empty word. -/
theorem id_eq (X : Obj S) : 𝟙 X = homMk (Word.ofEq rfl) := rfl

/-- Every morphism of the word category is the class of a typed word. -/
theorem hom_induction {X Y : Obj S} {motive : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (h : ∀ w : Word X Y, motive (homMk w)) : motive f := Quot.inductionOn f h

/-- A concatenation of two words is a path exactly when the two words are paths through a common
middle list. -/
theorem isPath_append_iff {X Z : List S.Label} {w w' : List (Slab S)} :
    IsPath X (w ++ w') Z ↔ ∃ Y, IsPath X w Y ∧ IsPath Y w' Z := by
  induction w generalizing X with
  | nil =>
    constructor
    · intro h; exact ⟨X, rfl, h⟩
    · rintro ⟨Y, rfl, h⟩; exact h
  | cons s w ih =>
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨Y, h3, h4⟩ := ih.1 h2
      exact ⟨Y, ⟨h1, h3⟩, h4⟩
    · rintro ⟨Y, ⟨h1, h3⟩, h4⟩
      exact ⟨h1, ih.2 ⟨Y, h3, h4⟩⟩

/-- If the left side of a basic relation is a path between two lists, so is its right side. -/
theorem Basic.isPath {u v : List (Slab S)} (h : Basic u v) {X Y : List S.Label}
    (hu : IsPath X u Y) : IsPath X v Y := by
  cases h with
  | interchange l m r g g' =>
    obtain ⟨rfl, -, rfl⟩ := hu
    refine ⟨?_, ?_, ?_⟩ <;> simp [IsPath, Slab.src, Slab.tgt, List.append_assoc]
  | zig l r x =>
    obtain ⟨rfl, -, rfl⟩ := hu
    simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, List.append_assoc]
  | zag l r x =>
    obtain ⟨rfl, -, rfl⟩ := hu
    simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, List.append_assoc]

/-- A rewriting step turns a path between two lists into a path between the same lists. -/
theorem Step.isPath {w w' : List (Slab S)} (h : Step w w') {X Y : List S.Label}
    (hw : IsPath X w Y) : IsPath X w' Y := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨M, h1, h2⟩ := isPath_append_iff.1 hw
  obtain ⟨M', h3, h4⟩ := isPath_append_iff.1 h2
  exact isPath_append_iff.2 ⟨M, h1, isPath_append_iff.2 ⟨M', h.isPath h3, h4⟩⟩

/-- Several rewriting steps. -/
abbrev Steps : List (Slab S) → List (Slab S) → Prop := Relation.ReflTransGen Step

/-- A chain of rewriting steps turns a path between two lists into a path between the same lists. -/
theorem Steps.isPath {w w' : List (Slab S)} (h : Steps w w') {X Y : List S.Label}
    (hw : IsPath X w Y) : IsPath X w' Y := by
  induction h with
  | refl => exact hw
  | tail _ h ih => exact h.isPath ih

/-- A map of words that preserves single rewriting steps preserves chains of them. -/
theorem Steps.map {f : List (Slab S) → List (Slab S)}
    (hf : ∀ a b, Step a b → Step (f a) (f b)) {a b : List (Slab S)} (h : Steps a b) :
    Steps (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hf _ _ h)

/-- A chain of rewriting steps may be performed behind a fixed prefix. -/
theorem Steps.append_left (p : List (Slab S)) {w w' : List (Slab S)} (h : Steps w w') :
    Steps (p ++ w) (p ++ w') := h.map fun _ _ h => h.append_left p

/-- A chain of rewriting steps may be performed in front of a fixed suffix. -/
theorem Steps.append_right (q : List (Slab S)) {w w' : List (Slab S)} (h : Steps w w') :
    Steps (w ++ q) (w' ++ q) := h.map fun _ _ h => h.append_right q

/-- Words related by a chain of rewriting steps have the same class. -/
theorem homMk_eq_of_steps {w w' : List (Slab S)} (h : Steps w w')
    {X Y : Obj S} (hw : IsPath X.as w Y.as) (hw' : IsPath X.as w' Y.as) :
    homMk (⟨w, hw⟩ : Word X Y) = homMk ⟨w', hw'⟩ := by
  induction h with
  | refl => rfl
  | tail h1 h2 ih => exact (ih (Steps.isPath h1 hw)).trans (homMk_sound h2)

/-- Moving one slab past a word acting on the strands after it. -/
theorem exchange_slab (s : Slab S) {X' Y' : List S.Label} {w' : List (Slab S)}
    (h' : IsPath X' w' Y') :
    Steps (s.addRight X' :: w'.map (Slab.addLeft s.tgt))
      (w'.map (Slab.addLeft s.src) ++ [s.addRight Y']) := by
  induction w' generalizing X' with
  | nil => cases h'; exact Relation.ReflTransGen.refl
  | cons s' w' ih =>
    obtain ⟨rfl, h2⟩ := h'
    have h1 : Step (s.addRight s'.src :: (s'.addLeft s.tgt :: w'.map (Slab.addLeft s.tgt)))
        (s'.addLeft s.src :: (s.addRight s'.tgt :: w'.map (Slab.addLeft s.tgt))) := by
      have := Step.mk [] (w'.map (Slab.addLeft s.tgt))
        (Basic.interchange s.left (s.right ++ s'.left) s'.right s.gen s'.gen)
      simpa [Slab.addLeft, Slab.addRight, Slab.src, Slab.tgt, List.append_assoc] using this
    refine Relation.ReflTransGen.head h1 ?_
    simpa using (ih h2).append_left [s'.addLeft s.src]

/-- Whisker exchange on the level of words. -/
theorem exchange_words {X Y X' Y' : List S.Label} {w w' : List (Slab S)}
    (h : IsPath X w Y) (h' : IsPath X' w' Y') :
    Steps (w.map (Slab.addRight X') ++ w'.map (Slab.addLeft Y))
      (w'.map (Slab.addLeft X) ++ w.map (Slab.addRight Y')) := by
  induction w generalizing X with
  | nil => cases h; simpa using Relation.ReflTransGen.refl
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    have h4 : Steps
        (s.addRight X' :: (w.map (Slab.addRight X') ++ w'.map (Slab.addLeft Y)))
        (s.addRight X' :: (w'.map (Slab.addLeft s.tgt) ++ w.map (Slab.addRight Y'))) :=
      (ih h2).append_left [s.addRight X']
    have h5 : Steps
        ((s.addRight X' :: w'.map (Slab.addLeft s.tgt)) ++ w.map (Slab.addRight Y'))
        ((w'.map (Slab.addLeft s.src) ++ [s.addRight Y']) ++ w.map (Slab.addRight Y')) :=
      (exchange_slab s h').append_right _
    simpa using h4.trans (by simpa using h5)

/-- Tensor product of objects: concatenation. -/
def Obj.tensor (X Y : Obj S) : Obj S := Obj.mk (X.as ++ Y.as)

/-- Left whiskering of morphisms. -/
def whiskerLeftHom (Z : Obj S) {X Y : Obj S} (f : X ⟶ Y) : Z.tensor X ⟶ Z.tensor Y :=
  Quot.map (Word.whiskerLeft Z) (fun _ _ h => Step.addLeft Z.as h) f

/-- Right whiskering of morphisms. -/
def whiskerRightHom {X Y : Obj S} (f : X ⟶ Y) (Z : Obj S) : X.tensor Z ⟶ Y.tensor Z :=
  Quot.map (fun w => Word.whiskerRight w Z) (fun _ _ h => Step.addRight Z.as h) f

/-- Whisker exchange in the word category: morphisms that act on disjoint blocks of strands commute.
-/
theorem whisker_exchange_hom {X Y X' Y' : Obj S} (f : X ⟶ Y) (g : X' ⟶ Y') :
    whiskerRightHom f X' ≫ whiskerLeftHom Y g = whiskerLeftHom X g ≫ whiskerRightHom f Y' := by
  induction f using hom_induction with | _ w =>
  induction g using hom_induction with | _ w' =>
  exact homMk_eq_of_steps (exchange_words w.isPath w'.isPath) _ _

/-- The word category is monoidal: the tensor product is concatenation of lists, and the associator
and the unitors are classes of empty words. -/
instance : MonoidalCategory (Obj S) where
  tensorObj := Obj.tensor
  tensorUnit := Obj.mk []
  whiskerLeft Z _ _ f := whiskerLeftHom Z f
  whiskerRight f Z := whiskerRightHom f Z
  tensorHom {X₁ Y₁ X₂ Y₂} f g := whiskerRightHom f X₂ ≫ whiskerLeftHom Y₁ g
  associator X Y Z :=
    { hom := homMk (Word.ofEq (List.append_assoc _ _ _))
      inv := homMk (Word.ofEq (List.append_assoc _ _ _).symm)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  leftUnitor X :=
    { hom := homMk (Word.ofEq (List.nil_append _))
      inv := homMk (Word.ofEq (List.nil_append _).symm)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rightUnitor X :=
    { hom := homMk (Word.ofEq (List.append_nil _))
      inv := homMk (Word.ofEq (List.append_nil _).symm)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    have h := whisker_exchange_hom g₁ f₂
    induction f₁ using hom_induction with | _ w₁ =>
    induction f₂ using hom_induction with | _ w₂ =>
    induction g₁ using hom_induction with | _ v₁ =>
    induction g₂ using hom_induction with | _ v₂ =>
    calc (whiskerRightHom (homMk w₁) X₂ ≫ whiskerLeftHom Y₁ (homMk w₂)) ≫
          whiskerRightHom (homMk v₁) Y₂ ≫ whiskerLeftHom Z₁ (homMk v₂)
        = whiskerRightHom (homMk w₁) X₂ ≫ (whiskerLeftHom Y₁ (homMk w₂) ≫
          whiskerRightHom (homMk v₁) Y₂) ≫ whiskerLeftHom Z₁ (homMk v₂) := by
          simp only [Category.assoc]
      _ = whiskerRightHom (homMk w₁) X₂ ≫ (whiskerRightHom (homMk v₁) X₂ ≫
          whiskerLeftHom Z₁ (homMk w₂)) ≫ whiskerLeftHom Z₁ (homMk v₂) := by rw [h]
      _ = _ := homMk_congr (by simp [Word.comp, Word.whiskerLeft, Word.whiskerRight])
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    induction f₁ using hom_induction with | _ w₁ =>
    induction f₂ using hom_induction with | _ w₂ =>
    induction f₃ using hom_induction with | _ w₃ =>
    exact homMk_congr (by
      simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, Obj.tensor])
  leftUnitor_naturality {X Y} f := by
    induction f using hom_induction with | _ w =>
    exact homMk_congr (by
      simp [Word.comp, Word.whiskerLeft, Word.ofEq])
  rightUnitor_naturality {X Y} f := by
    induction f using hom_induction with | _ w =>
    exact homMk_congr (by
      simp [Word.comp, Word.whiskerRight, Word.ofEq])
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The list of labels of a tensor product is the concatenation of the two lists. -/
theorem tensor_as (X Y : Obj S) : (X ⊗ Y).as = X.as ++ Y.as := rfl

/-- The unit object is the empty list. -/
theorem unit_as : (𝟙_ (Obj S)).as = [] := rfl

/-- Left whiskering of the class of a word, in the monoidal structure, is the class of the word with
passive strands added on the left. -/
theorem whiskerLeft_mk (Z : Obj S) {X Y : Obj S} (w : Word X Y) :
    Z ◁ homMk w = homMk (w.whiskerLeft Z) := rfl

/-- The one-slab word of a generator, between objects with the right lists of labels. -/
def Word.gen (g : Gen S) {X Y : Obj S} (hX : X.as = g.dom) (hY : g.cod = Y.as) : Word X Y :=
  ⟨[⟨[], g, []⟩], by simp [IsPath, Slab.src, Slab.tgt, hX, hY]⟩

/-- The morphism of a generator. -/
def genHom (g : Gen S) : (Obj.mk g.dom : Obj S) ⟶ Obj.mk g.cod := homMk (Word.gen g rfl rfl)

/-- The exact pairing of a label with a label which is its dual. -/
@[instance_reducible]
def exactPairingOfEq (x y : S.Label) (h : S.dual x = y) :
    ExactPairing (Obj.mk [x] : Obj S) (Obj.mk [y]) where
  coevaluation' := homMk (Word.gen (.cup x) rfl (by subst h; rfl))
  evaluation' := homMk (Word.gen (.cap x) (by subst h; rfl) rfl)
  coevaluation_evaluation' := by
    subst h
    refine homMk_sound ?_
    simpa [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.gen, Word.ofEq, Slab.addLeft,
      Slab.addRight, tensor_as] using Step.mk [] [] (Basic.zag [] [] x)
  evaluation_coevaluation' := by
    subst h
    refine homMk_sound ?_
    simpa [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.gen, Word.ofEq, Slab.addLeft,
      Slab.addRight, tensor_as] using Step.mk [] [] (Basic.zig [] [] x)

/-- Right duals of all objects, by recursion on the list. -/
@[instance_reducible]
def hasRightDualOfList : (l : List S.Label) → HasRightDual (Obj.mk l : Obj S)
  | [] => (inferInstance : HasRightDual (𝟙_ (Obj S)))
  | x :: l =>
    @hasRightDualTensor (Obj S) _ _ (Obj.mk [x]) (Obj.mk l)
      (@HasRightDual.mk _ _ _ _ (Obj.mk [S.dual x]) (exactPairingOfEq x _ rfl))
      (hasRightDualOfList l)

/-- Left duals of all objects, by recursion on the list. -/
@[instance_reducible]
def hasLeftDualOfList : (l : List S.Label) → HasLeftDual (Obj.mk l : Obj S)
  | [] => (inferInstance : HasLeftDual (𝟙_ (Obj S)))
  | x :: l =>
    @hasLeftDualTensor (Obj S) _ _ (Obj.mk [x]) (Obj.mk l)
      (@HasLeftDual.mk _ _ _ _ (Obj.mk [S.dual.symm x])
        (exactPairingOfEq _ x (S.dual.apply_symm_apply x)))
      (hasLeftDualOfList l)

/-- The word category is rigid: every list of labels has a right dual and a left dual. -/
instance : RigidCategory (Obj S) where
  rightDual X := hasRightDualOfList X.as
  leftDual X := hasLeftDualOfList X.as

end Autonomous.WordCat
