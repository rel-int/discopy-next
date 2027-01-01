import Canon.Lemmas.Autonomous.WordCat
import Canon.Lemmas.Autonomous.ListTensor

/-!
# Evaluation of words in a monoidal category

A valuation of the generating data of a word category in a monoidal category `D` sends labels to
objects, with an exact pairing for each label and its dual, and boxes to morphisms between the
list tensor products.  It extends to a monoidal functor from the word category to `D`.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

variable {S : Sig.{w}} {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A valuation of the generating data in a monoidal category: objects for the labels, an exact
pairing of each label with its dual, and morphisms for the boxes. -/
structure Valuation (S : Sig.{w}) (D : Type u) [Category.{v} D] [MonoidalCategory D] where
  /-- the object of a label -/
  obj : S.Label → D
  /-- the exact pairing of a label with its dual -/
  pairing : ∀ x, ExactPairing (obj x) (obj (S.dual x))
  /-- the morphism of a box -/
  box : ∀ g : S.Box, listObj obj (S.dom g) ⟶ listObj obj (S.cod g)

variable (V : Valuation S D)

/-- The morphism of a generator. -/
def Valuation.gen : (g : Gen S) → (listObj V.obj g.dom ⟶ listObj V.obj g.cod)
  | .box g => V.box g
  | .cup x => (V.pairing x).coevaluation' ≫ V.obj x ◁ (ρ_ _).inv
  | .cap x => V.obj (S.dual x) ◁ (ρ_ _).hom ≫ (V.pairing x).evaluation'

/-- A morphism between list tensor products, with passive strands on both sides. -/
def slabMap (o : S.Label → D) : (l : List S.Label) → {a b : List S.Label} →
    (listObj o a ⟶ listObj o b) → (r : List S.Label) →
    (listObj o (l ++ (a ++ r)) ⟶ listObj o (l ++ (b ++ r)))
  | [], a, b, f, r => (appIso o a r).hom ≫ f ▷ listObj o r ≫ (appIso o b r).inv
  | x :: l, _, _, f, r => o x ◁ slabMap o l f r

/-- The morphism of a slab. -/
def Valuation.slab (s : Slab S) : listObj V.obj s.src ⟶ listObj V.obj s.tgt :=
  slabMap V.obj s.left (V.gen s.gen) s.right

/-- The morphism of a path of slabs. -/
def Valuation.path : (w : List (Slab S)) → {X Y : List S.Label} → IsPath X w Y →
    (listObj V.obj X ⟶ listObj V.obj Y)
  | [], _, _, h => (castIso V.obj h).hom
  | s :: w, _, _, h => (castIso V.obj h.1).hom ≫ V.slab s ≫ Valuation.path w h.2

/-- The morphism of a path does not depend on the proofs that it is a path. -/
theorem Valuation.path_congr {w w' : List (Slab S)} (hw : w = w') {X Y : List S.Label}
    (h : IsPath X w Y) (h' : IsPath X w' Y) : V.path w h = V.path w' h' := by
  subst hw; rfl

/-- The morphism of a concatenation of paths is the composite. -/
theorem Valuation.path_append {w w' : List (Slab S)} {X Y Z : List S.Label}
    (h : IsPath X w Y) (h' : IsPath Y w' Z) (h'' : IsPath X (w ++ w') Z) :
    V.path (w ++ w') h'' = V.path w h ≫ V.path w' h' := by
  induction w generalizing X with
  | nil =>
    cases h
    simp [Valuation.path]
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    simp only [List.cons_append, Valuation.path, Category.assoc]
    rw [ih h2]

/-- One passive strand on the left of a path is left whiskering. -/
theorem Valuation.path_addLeft_single (x : S.Label) {w : List (Slab S)} {X Y : List S.Label}
    (h : IsPath X w Y) (h' : IsPath (x :: X) (w.map (Slab.addLeft [x])) (x :: Y)) :
    V.path (w.map (Slab.addLeft [x])) h' = V.obj x ◁ V.path w h := by
  induction w generalizing X with
  | nil =>
    cases h
    simp [Valuation.path]
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    have h3 : IsPath (x :: s.tgt) (w.map (Slab.addLeft [x])) (x :: Y) := h'.2
    have e : V.path ((s :: w).map (Slab.addLeft [x])) h' =
        𝟙 _ ≫ V.obj x ◁ V.slab s ≫ V.path (w.map (Slab.addLeft [x])) h3 := rfl
    rw [e, ih h2 h3]
    simp [Valuation.path]

/-- Passive strands on the left of a path are left whiskering, up to `appIso`. -/
theorem Valuation.path_addLeft (Z : List S.Label) {w : List (Slab S)} {X Y : List S.Label}
    (h : IsPath X w Y) (h' : IsPath (Z ++ X) (w.map (Slab.addLeft Z)) (Z ++ Y)) :
    V.path (w.map (Slab.addLeft Z)) h' =
      (appIso V.obj Z X).hom ≫ listObj V.obj Z ◁ V.path w h ≫ (appIso V.obj Z Y).inv := by
  induction Z with
  | nil =>
    have e : V.path (w.map (Slab.addLeft [])) h' = V.path w h :=
      V.path_congr (by simp) _ _
    rw [e]
    change V.path w h = (λ_ _).inv ≫ 𝟙_ D ◁ V.path w h ≫ (λ_ _).hom
    simp
  | cons z Z ih =>
    have h1 : IsPath (Z ++ X) (w.map (Slab.addLeft Z)) (Z ++ Y) := h.addLeft Z
    have h2 : IsPath (z :: (Z ++ X)) ((w.map (Slab.addLeft Z)).map (Slab.addLeft [z]))
        (z :: (Z ++ Y)) := h1.addLeft [z]
    have e : V.path (w.map (Slab.addLeft (z :: Z))) h' =
        V.path ((w.map (Slab.addLeft Z)).map (Slab.addLeft [z])) h2 :=
      V.path_congr (by simp) _ _
    rw [e, V.path_addLeft_single z h1 h2, ih h1]
    change V.obj z ◁ ((appIso V.obj Z X).hom ≫ listObj V.obj Z ◁ V.path w h ≫
        (appIso V.obj Z Y).inv) =
      (V.obj z ◁ (appIso V.obj Z X).hom ≫ (α_ _ _ _).inv) ≫
        (V.obj z ⊗ listObj V.obj Z) ◁ V.path w h ≫
          (α_ _ _ _).hom ≫ V.obj z ◁ (appIso V.obj Z Y).inv
    monoidal

/-- Transport of the source of a path along an equality of lists. -/
theorem Valuation.path_cast_left {w : List (Slab S)} {X X' Y : List S.Label} (e : X' = X)
    (h : IsPath X w Y) (h' : IsPath X' w Y) :
    (castIso V.obj e).hom ≫ V.path w h = V.path w h' := by
  subst e; simp

/-- The slab map without passive strands on the left. -/
theorem slabMap_nil (o : S.Label → D) {a b : List S.Label} (f : listObj o a ⟶ listObj o b)
    (r : List S.Label) :
    slabMap o [] f r = (appIso o a r).hom ≫ f ▷ listObj o r ≫ (appIso o b r).inv := rfl

/-- The slab map with a first passive strand on the left. -/
theorem slabMap_cons (o : S.Label → D) (x : S.Label) (l : List S.Label) {a b : List S.Label}
    (f : listObj o a ⟶ listObj o b) (r : List S.Label) :
    slabMap o (x :: l) f r = o x ◁ slabMap o l f r := rfl

/-- Passive strands on the right of a slab map are right whiskering, up to `appIso`. -/
theorem slabMap_append_right (o : S.Label → D) (l : List S.Label) {a b : List S.Label}
    (f : listObj o a ⟶ listObj o b) (r Z : List S.Label)
    (e1 : l ++ (a ++ (r ++ Z)) = (l ++ (a ++ r)) ++ Z)
    (e2 : (l ++ (b ++ r)) ++ Z = l ++ (b ++ (r ++ Z))) :
    slabMap o l f (r ++ Z) = (castIso o e1).hom ≫ (appIso o (l ++ (a ++ r)) Z).hom ≫
      slabMap o l f r ▷ listObj o Z ≫ (appIso o (l ++ (b ++ r)) Z).inv ≫ (castIso o e2).hom := by
  induction l with
  | nil =>
    have core : (α_ (listObj o a) (listObj o r) (listObj o Z)).hom ≫
        listObj o a ◁ (appIso o r Z).inv ≫ f ▷ listObj o (r ++ Z) ≫
          listObj o b ◁ (appIso o r Z).hom ≫ (α_ (listObj o b) (listObj o r) (listObj o Z)).inv =
        (f ▷ listObj o r) ▷ listObj o Z := by
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp
    rw [slabMap_nil, slabMap_nil, appIso_eq o a r Z, appIso_eq o b r Z]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      comp_whiskerRight, castIso_inv]
    rw [reassoc_of% core]
    rfl
  | cons x l ih =>
    have e1' : l ++ (a ++ (r ++ Z)) = (l ++ (a ++ r)) ++ Z := List.tail_eq_of_cons_eq e1
    have e2' : (l ++ (b ++ r)) ++ Z = l ++ (b ++ (r ++ Z)) := List.tail_eq_of_cons_eq e2
    have h1 : (castIso o e1).hom = o x ◁ (castIso o e1').hom := castIso_cons' o x e1
    have h2 : (castIso o e2).hom = o x ◁ (castIso o e2').hom := castIso_cons' o x e2
    rw [slabMap_cons, ih e1' e2', h1, h2]
    change o x ◁ ((castIso o e1').hom ≫ (appIso o (l ++ (a ++ r)) Z).hom ≫
        slabMap o l f r ▷ listObj o Z ≫ (appIso o (l ++ (b ++ r)) Z).inv ≫ (castIso o e2').hom) =
      o x ◁ (castIso o e1').hom ≫ (o x ◁ (appIso o (l ++ (a ++ r)) Z).hom ≫ (α_ _ _ _).inv) ≫
        (o x ◁ slabMap o l f r) ▷ listObj o Z ≫
          ((α_ _ _ _).hom ≫ o x ◁ (appIso o (l ++ (b ++ r)) Z).inv) ≫ o x ◁ (castIso o e2').hom
    monoidal

/-- Passive strands on the right of a slab are right whiskering, up to `appIso`. -/
theorem Valuation.slab_addRight (s : Slab S) (Z : List S.Label)
    (e1 : (s.addRight Z).src = s.src ++ Z) (e2 : s.tgt ++ Z = (s.addRight Z).tgt) :
    V.slab (s.addRight Z) = (castIso V.obj e1).hom ≫ (appIso V.obj s.src Z).hom ≫
      V.slab s ▷ listObj V.obj Z ≫ (appIso V.obj s.tgt Z).inv ≫ (castIso V.obj e2).hom :=
  slabMap_append_right V.obj s.left (V.gen s.gen) s.right Z e1 e2

/-- Passive strands on the right of a path are right whiskering, up to `appIso`. -/
theorem Valuation.path_addRight (Z : List S.Label) {w : List (Slab S)} {X Y : List S.Label}
    (h : IsPath X w Y) (h' : IsPath (X ++ Z) (w.map (Slab.addRight Z)) (Y ++ Z)) :
    V.path (w.map (Slab.addRight Z)) h' =
      (appIso V.obj X Z).hom ≫ V.path w h ▷ listObj V.obj Z ≫ (appIso V.obj Y Z).inv := by
  induction w generalizing X with
  | nil =>
    cases h
    simp [Valuation.path]
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    have h3 : IsPath (s.tgt ++ Z) (w.map (Slab.addRight Z)) (Y ++ Z) := h2.addRight Z
    have e : V.path ((s :: w).map (Slab.addRight Z)) h' =
        (castIso V.obj h'.1).hom ≫ V.slab (s.addRight Z) ≫
          V.path (w.map (Slab.addRight Z)) h'.2 := rfl
    rw [e, V.slab_addRight s Z h'.1.symm (Slab.addRight_tgt Z s).symm]
    simp only [Category.assoc]
    rw [V.path_cast_left (Slab.addRight_tgt Z s).symm h'.2 h3, ih h2 h3]
    simp [Valuation.path]

/-- The first zig-zag identity, with the unit objects of list tensor products. -/
theorem zig_aux (X Y : D) [ExactPairing X Y] :
    ((λ_ (X ⊗ 𝟙_ D)).inv ≫ (η_ X Y ≫ X ◁ (ρ_ Y).inv) ▷ (X ⊗ 𝟙_ D) ≫
      (α_ X (Y ⊗ 𝟙_ D) (X ⊗ 𝟙_ D)).hom ≫
        X ◁ ((α_ Y (𝟙_ D) (X ⊗ 𝟙_ D)).hom ≫ Y ◁ (λ_ (X ⊗ 𝟙_ D)).hom)) ≫
      X ◁ ((Y ◁ (X ◁ (λ_ (𝟙_ D)).inv ≫ (α_ X (𝟙_ D) (𝟙_ D)).inv) ≫
        (α_ Y (X ⊗ 𝟙_ D) (𝟙_ D)).inv) ≫ (Y ◁ (ρ_ X).hom ≫ ε_ X Y) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom) =
    𝟙 (X ⊗ 𝟙_ D) := by
  calc _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y) ▷ 𝟙_ D ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- The second zig-zag identity, with the unit objects of list tensor products. -/
theorem zag_aux (X Y : D) [ExactPairing X Y] :
    (Y ◁ ((λ_ (𝟙_ D)).inv ≫ (η_ X Y ≫ X ◁ (ρ_ Y).inv) ▷ 𝟙_ D ≫
      (α_ X (Y ⊗ 𝟙_ D) (𝟙_ D)).hom ≫ X ◁ ((α_ Y (𝟙_ D) (𝟙_ D)).hom ≫ Y ◁ (λ_ (𝟙_ D)).hom))) ≫
      ((Y ◁ (X ◁ (λ_ (Y ⊗ 𝟙_ D)).inv ≫ (α_ X (𝟙_ D) (Y ⊗ 𝟙_ D)).inv) ≫
        (α_ Y (X ⊗ 𝟙_ D) (Y ⊗ 𝟙_ D)).inv) ≫ (Y ◁ (ρ_ X).hom ≫ ε_ X Y) ▷ (Y ⊗ 𝟙_ D) ≫
          (λ_ (Y ⊗ 𝟙_ D)).hom) =
    𝟙 (Y ⊗ 𝟙_ D) := by
  calc _ = 𝟙 _ ⊗≫ (Y ◁ η_ X Y ≫ (α_ _ _ _).inv ≫ ε_ X Y ▷ Y) ▷ 𝟙_ D ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- The word of the first zig-zag evaluates to the identity. -/
theorem Valuation.path_zig_base (x : S.Label)
    (h : IsPath [x] [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] [x]) :
    V.path [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] h = 𝟙 _ := by
  let _ := V.pairing x
  have e : V.path [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] h =
      𝟙 _ ≫ ((appIso V.obj [] [x]).hom ≫ (V.gen (.cup x)) ▷ listObj V.obj [x] ≫
        (appIso V.obj [x, S.dual x] [x]).inv) ≫ 𝟙 _ ≫
        V.obj x ◁ ((appIso V.obj [S.dual x, x] []).hom ≫ (V.gen (.cap x)) ▷ listObj V.obj [] ≫
          (appIso V.obj [] []).inv) ≫ 𝟙 _ := rfl
  rw [e]
  simp only [appIso_nil_hom, appIso_nil_inv, appIso_cons_hom, appIso_cons_inv, Valuation.gen,
    Category.id_comp]
  refine Eq.trans ?_ (zig_aux (V.obj x) (V.obj (S.dual x)))
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The word of the second zig-zag evaluates to the identity. -/
theorem Valuation.path_zag_base (x : S.Label)
    (h : IsPath [S.dual x] [⟨[S.dual x], .cup x, []⟩, ⟨[], .cap x, [S.dual x]⟩] [S.dual x]) :
    V.path [⟨[S.dual x], .cup x, []⟩, ⟨[], .cap x, [S.dual x]⟩] h = 𝟙 _ := by
  let _ := V.pairing x
  have e : V.path [⟨[S.dual x], .cup x, []⟩, ⟨[], .cap x, [S.dual x]⟩] h =
      𝟙 _ ≫ (V.obj (S.dual x) ◁ ((appIso V.obj [] []).hom ≫ (V.gen (.cup x)) ▷ listObj V.obj [] ≫
        (appIso V.obj [x, S.dual x] []).inv)) ≫ 𝟙 _ ≫
        ((appIso V.obj [S.dual x, x] [S.dual x]).hom ≫
          (V.gen (.cap x)) ▷ listObj V.obj [S.dual x] ≫
          (appIso V.obj [] [S.dual x]).inv) ≫ 𝟙 _ := rfl
  rw [e]
  simp only [appIso_nil_hom, appIso_nil_inv, appIso_cons_hom, appIso_cons_inv, Valuation.gen,
    Category.id_comp]
  refine Eq.trans ?_ (zag_aux (V.obj x) (V.obj (S.dual x)))
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- Transport of a path along equalities of the word and of both endpoints. -/
theorem Valuation.path_cast {w w' : List (Slab S)} (hw : w' = w) {X X' Y Y' : List S.Label}
    (eX : X' = X) (eY : Y = Y') (h : IsPath X w Y) (h' : IsPath X' w' Y') :
    V.path w' h' = (castIso V.obj eX).hom ≫ V.path w h ≫ (castIso V.obj eY).hom := by
  subst hw eX eY
  simp

/-- Two paths acting on disjoint sets of strands commute. -/
theorem Valuation.path_exchange {X Y X' Y' : List S.Label} {w w' : List (Slab S)}
    (h : IsPath X w Y) (h' : IsPath X' w' Y')
    (h1 : IsPath (X ++ X') (w.map (Slab.addRight X') ++ w'.map (Slab.addLeft Y)) (Y ++ Y'))
    (h2 : IsPath (X ++ X') (w'.map (Slab.addLeft X) ++ w.map (Slab.addRight Y')) (Y ++ Y')) :
    V.path _ h1 = V.path _ h2 := by
  rw [V.path_append (h.addRight X') (h'.addLeft Y) h1,
    V.path_append (h'.addLeft X) (h.addRight Y') h2, V.path_addRight X' h, V.path_addLeft Y h',
    V.path_addLeft X h', V.path_addRight Y' h]
  simp [whisker_exchange_assoc]

/-- The basic relations hold after evaluation. -/
theorem Valuation.path_basic {a b : List (Slab S)} (hb : Basic a b) {X Y : List S.Label}
    (ha : IsPath X a Y) (hb' : IsPath X b Y) : V.path a ha = V.path b hb' := by
  cases hb with
  | interchange l m r g g' =>
    have hw : IsPath (l ++ (g.dom ++ m)) [⟨l, g, m⟩] (l ++ (g.cod ++ m)) := ⟨rfl, rfl⟩
    have hw' : IsPath (g'.dom ++ r) [⟨[], g', r⟩] (g'.cod ++ r) := ⟨rfl, rfl⟩
    have h1 := (hw.addRight (g'.dom ++ r)).append (hw'.addLeft (l ++ (g.cod ++ m)))
    have h2 := (hw'.addLeft (l ++ (g.dom ++ m))).append (hw.addRight (g'.cod ++ r))
    have eX : X = (l ++ (g.dom ++ m)) ++ (g'.dom ++ r) := by
      rw [ha.1]; simp [Slab.src]
    have eY : (l ++ (g.cod ++ m)) ++ (g'.cod ++ r) = Y := by
      rw [← hb'.2.2]; simp [Slab.tgt]
    rw [V.path_cast (by simp [Slab.addLeft, Slab.addRight]) eX eY h1 ha,
      V.path_cast (by simp [Slab.addLeft, Slab.addRight]) eX eY h2 hb',
      V.path_exchange hw hw' h1 h2]
  | zig l r x =>
    have h0 : IsPath [x] [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] [x] := ⟨rfl, rfl, rfl⟩
    have h1 := (h0.addRight r).addLeft l
    have eX : X = l ++ ([x] ++ r) := by
      rw [ha.1]; simp [Slab.src, Gen.dom]
    have eY : l ++ ([x] ++ r) = Y := eX.symm.trans hb'
    rw [V.path_cast (by simp [Slab.addLeft, Slab.addRight]) eX eY h1 ha,
      V.path_addLeft l (h0.addRight r) h1, V.path_addRight r h0 (h0.addRight r),
      V.path_zig_base x h0]
    simp only [Valuation.path, id_whiskerRight, Category.id_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id]
    exact castIso_hom_trans V.obj eX eY
  | zag l r x =>
    have h0 : IsPath [S.dual x] [⟨[S.dual x], .cup x, []⟩, ⟨[], .cap x, [S.dual x]⟩]
        [S.dual x] := ⟨rfl, rfl, rfl⟩
    have h1 := (h0.addRight r).addLeft l
    have eX : X = l ++ ([S.dual x] ++ r) := by
      rw [ha.1]; simp [Slab.src, Gen.dom]
    have eY : l ++ ([S.dual x] ++ r) = Y := eX.symm.trans hb'
    rw [V.path_cast (by simp [Slab.addLeft, Slab.addRight]) eX eY h1 ha,
      V.path_addLeft l (h0.addRight r) h1, V.path_addRight r h0 (h0.addRight r),
      V.path_zag_base x h0]
    simp only [Valuation.path, id_whiskerRight, Category.id_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id]
    exact castIso_hom_trans V.obj eX eY

/-- A rewriting step does not change the value of a path. -/
theorem Valuation.path_step {a b : List (Slab S)} (hs : Step a b) {X Y : List S.Label}
    (ha : IsPath X a Y) (hb : IsPath X b Y) : V.path a ha = V.path b hb := by
  obtain ⟨p, q, hab⟩ := hs
  obtain ⟨M, h1, h2⟩ := isPath_append_iff.1 ha
  obtain ⟨M', h3, h4⟩ := isPath_append_iff.1 h2
  have h3' := hab.isPath h3
  rw [V.path_append h1 h2, V.path_append h3 h4, V.path_append h1 (h3'.append h4),
    V.path_append h3' h4, V.path_basic hab h3 h3']

/-- The value of a morphism of the word category. -/
def Valuation.homMap {X Y : Obj S} (f : X ⟶ Y) : listObj V.obj X.as ⟶ listObj V.obj Y.as :=
  Quot.lift (fun w : Word X Y => V.path w.slabs w.isPath)
    (fun a b h => V.path_step h a.isPath b.isPath) f

/-- The evaluation functor from the word category. -/
def Valuation.functor : Obj S ⥤ D where
  obj X := listObj V.obj X.as
  map f := V.homMap f
  map_id X := by
    change V.path [] _ = 𝟙 _
    simp [Valuation.path]
  map_comp f g := by
    induction f using hom_induction with | _ a =>
    induction g using hom_induction with | _ b =>
    exact V.path_append a.isPath b.isPath _

/-- The object of a list of labels under the evaluation functor. -/
theorem Valuation.functor_obj (X : Obj S) : V.functor.obj X = listObj V.obj X.as := rfl

/-- The evaluation functor on the class of a word. -/
theorem Valuation.functor_map_mk {X Y : Obj S} (a : Word X Y) :
    V.functor.map (homMk a) = V.path a.slabs a.isPath := rfl

/-- The evaluation functor on right whiskerings. -/
theorem Valuation.functor_map_whiskerRight {X Y : Obj S} (f : X ⟶ Y) (Z : Obj S) :
    V.functor.map (f ▷ Z) = (appIso V.obj X.as Z.as).hom ≫
      V.functor.map f ▷ listObj V.obj Z.as ≫ (appIso V.obj Y.as Z.as).inv := by
  induction f using hom_induction with | _ a =>
  exact V.path_addRight Z.as a.isPath _

/-- The evaluation functor on left whiskerings. -/
theorem Valuation.functor_map_whiskerLeft (Z : Obj S) {X Y : Obj S} (f : X ⟶ Y) :
    V.functor.map (Z ◁ f) = (appIso V.obj Z.as X.as).hom ≫
      listObj V.obj Z.as ◁ V.functor.map f ≫ (appIso V.obj Z.as Y.as).inv := by
  induction f using hom_induction with | _ a =>
  exact V.path_addLeft Z.as a.isPath _

/-- The evaluation functor sends the morphism of a generator to its value. -/
theorem Valuation.functor_map_genHom (g : Gen S) : V.functor.map (genHom g) = V.gen g := by
  have e : V.functor.map (genHom g) = (castIso V.obj (List.append_nil g.dom).symm).hom ≫
      ((appIso V.obj g.dom []).hom ≫ V.gen g ▷ 𝟙_ D ≫ (appIso V.obj g.cod []).inv) ≫
        (castIso V.obj (List.append_nil g.cod)).hom := rfl
  rw [e, Category.assoc, Category.assoc, appIso_nil_right_inv, appIso_nil_right]
  simp
  rfl

/-- The monoidal structure of the evaluation functor: the comparison isomorphisms are the
canonical isomorphisms of list tensor products. -/
def Valuation.coreMonoidal : V.functor.CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := (appIso V.obj X.as Y.as).symm
  μIso_hom_natural_left {X Y} f X' := by
    rw [V.functor_map_whiskerRight]
    exact (Iso.inv_hom_id_assoc (appIso V.obj X.as X'.as) _).symm
  μIso_hom_natural_right {X Y} X' f := by
    rw [V.functor_map_whiskerLeft]
    exact (Iso.inv_hom_id_assoc (appIso V.obj X'.as X.as) _).symm
  associativity X Y Z := by
    have H := appIso_assoc V.obj X.as Y.as Z.as
    change (appIso V.obj X.as Y.as).inv ▷ listObj V.obj Z.as ≫
        (appIso V.obj (X.as ++ Y.as) Z.as).inv ≫
          (castIso V.obj (List.append_assoc X.as Y.as Z.as)).hom =
      (α_ (listObj V.obj X.as) (listObj V.obj Y.as) (listObj V.obj Z.as)).hom ≫
        listObj V.obj X.as ◁ (appIso V.obj Y.as Z.as).inv ≫
          (appIso V.obj X.as (Y.as ++ Z.as)).inv
    rw [← cancel_epi ((appIso V.obj (X.as ++ Y.as) Z.as).hom ≫
      (appIso V.obj X.as Y.as).hom ▷ listObj V.obj Z.as)]
    simp only [Category.assoc]
    rw [reassoc_of% H]
    simp [← comp_whiskerRight_assoc]
  left_unitality X := by
    change (λ_ (listObj V.obj X.as)).hom = 𝟙 _ ▷ listObj V.obj X.as ≫
      (λ_ (listObj V.obj X.as)).hom ≫ 𝟙 _
    simp
  right_unitality X := by
    have h2 := appIso_nil_right_inv V.obj X.as
    refine h2.symm.trans ?_
    exact (Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _).symm)

/-- The evaluation functor is monoidal. -/
instance : V.functor.Monoidal := V.coreMonoidal.toMonoidal

end Autonomous.WordCat
