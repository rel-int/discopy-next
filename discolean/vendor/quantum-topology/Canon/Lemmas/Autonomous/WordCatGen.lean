/-
Generation of the word category by its generators, and monoidal natural transformations between
monoidal functors on it.
-/
import Canon.Autonomous.Signature
import Canon.Lemmas.Autonomous.WordCat
import Canon.Lemmas.CategoryTheory.ExactPairingHom

/-!
# Monoidal natural transformations on the word category

Every morphism of the word category is a composite of generators (boxes, cups, caps) whiskered
by passive strands.  Hence a family of morphisms `F.obj X ⟶ G.obj X` between two monoidal
functors on the word category which is compatible with the unit and tensor comparisons is a
monoidal natural transformation as soon as it is natural at the generators, and two monoidal
natural transformations which agree on the one-strand objects are equal.

A family of isomorphisms on the one-strand objects extends to all objects through the
comparisons of the two functors (`extendIso`); the extension is natural at the cups and caps
exactly when the isomorphisms at a strand and at its dual match the image pairings.  A monoidal
family which is natural at the caps is natural at the evaluation of every object with its chosen
left and right duals.

This is the uniqueness half of the universal property of the word category.

A relation between lists of strands which is reflexive, transitive and holds between the source
and the target of every slab holds between the source and the target of every morphism
(`rel_of_hom`): without boxes the parity of the number of strands is the same at both ends of
a morphism, and a total weight of the strands which no generator increases is not increased by
any morphism.

The file ends with the generating data of the word category of an autonomous signature
(`Signature.wordSig`): the strands are the object variables with a winding number.
-/

universe u v₂ u₂

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

variable {S : Sig.{u}}

/-- The morphism of a one-slab word is its generator, whiskered by the passive strands. -/
theorem homMk_slab (s : Slab S) (h : IsPath s.src [s] s.tgt) :
    (homMk ⟨[s], h⟩ : (Obj.mk s.src : Obj S) ⟶ (Obj.mk s.tgt)) =
      (Obj.mk s.left : Obj S) ◁ (genHom s.gen ▷ (Obj.mk s.right : Obj S)) := by
  obtain ⟨l, g, r⟩ := s
  exact homMk_congr (by
    simp [Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft, Slab.addRight])

/-- Every morphism of the word category is a composite of generators whiskered by passive
strands: a property of morphisms which holds for identities and whiskered generators and is
stable under composition holds for all morphisms. -/
theorem hom_induction_gen {motive : ∀ {X Y : Obj S}, (X ⟶ Y) → Prop}
    (id : ∀ X : Obj S, motive (𝟙 X))
    (slab : ∀ (l : List S.Label) (g : Gen S) (r : List S.Label),
      motive ((Obj.mk l : Obj S) ◁ (genHom g ▷ (Obj.mk r : Obj S))))
    (comp : ∀ {X Y Z : Obj S} (f : X ⟶ Y) (g : Y ⟶ Z), motive f → motive g → motive (f ≫ g))
    {X Y : Obj S} (f : X ⟶ Y) : motive f := by
  induction f using hom_induction with | _ w =>
  obtain ⟨slabs, hp⟩ := w
  induction slabs generalizing X with
  | nil =>
    obtain rfl : X = Y := Obj.ext hp
    exact id X
  | cons s w ih =>
    obtain rfl : X = (Obj.mk s.src) := Obj.ext hp.1
    have hs : IsPath s.src [s] s.tgt := by simp [IsPath]
    have e : (homMk ⟨s :: w, hp⟩ : (Obj.mk s.src : Obj S) ⟶ Y) =
        (Obj.mk s.left : Obj S) ◁ (genHom s.gen ▷ (Obj.mk s.right : Obj S)) ≫
          (homMk ⟨w, hp.2⟩ : (Obj.mk s.tgt : Obj S) ⟶ Y) := by
      rw [← homMk_slab s hs]
      rfl
    rw [e]
    exact comp _ _ (slab _ _ _) (ih hp.2)

/-- A relation between lists of strands which is reflexive, transitive and holds between the
source and the target of every slab holds between the ends of every path. -/
theorem rel_of_isPath (R : List S.Label → List S.Label → Prop) (hrefl : ∀ l, R l l)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hslab : ∀ (l : List S.Label) (g : Gen S) (r : List S.Label),
      R (l ++ (g.dom ++ r)) (l ++ (g.cod ++ r)))
    {X Y : List S.Label} {w : List (Slab S)} (h : IsPath X w Y) : R X Y := by
  induction w generalizing X with
  | nil =>
    obtain rfl : X = Y := h
    exact hrefl X
  | cons s w ih =>
    obtain ⟨rfl, h2⟩ := h
    exact htrans _ _ _ (hslab s.left s.gen s.right) (ih h2)

/-- A relation between lists of strands which is reflexive, transitive and holds between the
source and the target of every slab holds between the source and the target of every morphism
of the word category. -/
theorem rel_of_hom (R : List S.Label → List S.Label → Prop) (hrefl : ∀ l, R l l)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hslab : ∀ (l : List S.Label) (g : Gen S) (r : List S.Label),
      R (l ++ (g.dom ++ r)) (l ++ (g.cod ++ r)))
    {X Y : Obj S} (f : X ⟶ Y) : R X.as Y.as := by
  induction f using hom_induction with | _ w =>
  exact rel_of_isPath R hrefl htrans hslab w.isPath

/-- Without boxes, the numbers of strands at the two ends of a morphism of the word category
have the same parity. -/
theorem length_mod_two_of_hom [IsEmpty S.Box] {X Y : Obj S} (f : X ⟶ Y) :
    X.as.length % 2 = Y.as.length % 2 := by
  refine rel_of_hom (fun a b => a.length % 2 = b.length % 2) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun l g r => ?_) f
  cases g with
  | box b => exact isEmptyElim b
  | cup x =>
    simp only [Gen.dom, Gen.cod, List.length_append, List.length_cons, List.length_nil]
    omega
  | cap x =>
    simp only [Gen.dom, Gen.cod, List.length_append, List.length_cons, List.length_nil]
    omega

/-- The total weight of a list of strands, for a weight function on the strands. -/
def weight (wt : S.Label → ℤ) : List S.Label → ℤ
  | [] => 0
  | x :: l => wt x + weight wt l

/-- The total weight of a concatenation is the sum of the total weights. -/
theorem weight_append (wt : S.Label → ℤ) (l m : List S.Label) :
    weight wt (l ++ m) = weight wt l + weight wt m := by
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    change wt x + weight wt (l ++ m) = wt x + weight wt l + weight wt m
    rw [ih, Int.add_assoc]

/-- If the weights of a strand and of its dual add up to zero and no box increases the total
weight, then no morphism of the word category increases the total weight. -/
theorem weight_le_of_hom (wt : S.Label → ℤ) (hdual : ∀ x, wt x + wt (S.dual x) = 0)
    (hbox : ∀ b : S.Box, weight wt (S.cod b) ≤ weight wt (S.dom b)) {X Y : Obj S} (f : X ⟶ Y) :
    weight wt Y.as ≤ weight wt X.as := by
  refine rel_of_hom (fun a b => weight wt b ≤ weight wt a) (fun _ => Int.le_refl _)
    (fun _ _ _ h1 h2 => Int.le_trans h2 h1) (fun l g r => ?_) f
  rw [weight_append, weight_append, weight_append, weight_append]
  have h : weight wt g.cod ≤ weight wt g.dom := by
    cases g with
    | box b => exact hbox b
    | cup x =>
      change wt x + (wt (S.dual x) + 0) ≤ 0
      have := hdual x
      omega
    | cap x =>
      change (0 : ℤ) ≤ wt (S.dual x) + (wt x + 0)
      have := hdual x
      omega
  omega

section Family

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F G : Obj S ⥤ D}
  [F.Monoidal] [G.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A monoidal family between two monoidal functors on the word category which is natural at
every generator is natural at every morphism. -/
theorem natural_of_genHom {a : ∀ X, F.obj X ⟶ G.obj X} (ha : IsMonoidalFamily a)
    (hgen : ∀ g : Gen S,
      F.map (genHom g) ≫ a (Obj.mk g.cod) = a (Obj.mk g.dom) ≫ G.map (genHom g))
    {X Y : Obj S} (f : X ⟶ Y) : F.map f ≫ a Y = a X ≫ G.map f := by
  induction f using hom_induction_gen with
  | id X => simp
  | slab l g r =>
    exact ha.natural_whiskerLeft (ha.natural_whiskerRight (hgen g) (Obj.mk r)) (Obj.mk l)
  | comp f g hf hg => exact Functor.family_natural_comp a hf hg

variable (F G)

/-- The extension to all objects of the word category of a family of isomorphisms
`F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x])` on the one-strand objects, by recursion on the list of
strands, through the unit and tensor comparisons of the two monoidal functors. -/
def extendIso (φ : ∀ x : S.Label, F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x])) :
    ∀ l : List S.Label, F.obj (Obj.mk l) ≅ G.obj (Obj.mk l)
  | [] => (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G
  | [x] => φ x
  | x :: y :: l =>
    (Functor.Monoidal.μIso F (Obj.mk [x]) (Obj.mk (y :: l))).symm ≪≫
      (φ x ⊗ᵢ extendIso φ (y :: l)) ≪≫ Functor.Monoidal.μIso G (Obj.mk [x]) (Obj.mk (y :: l))

variable {F G} (φ : ∀ x : S.Label, F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x]))

/-- The extension is compatible with the tensor comparisons when the first object has one
strand. -/
theorem extendIso_cons (x : S.Label) (l : List S.Label) :
    μ F (Obj.mk [x]) (Obj.mk l) ≫ (extendIso F G φ (x :: l)).hom =
      ((φ x).hom ⊗ₘ (extendIso F G φ l).hom) ≫ μ G (Obj.mk [x]) (Obj.mk l) := by
  cases l with
  | nil =>
    refine Functor.Monoidal.family_tensor_unit_right
      (fun X : Obj S => (extendIso F G φ X.as).hom) ?_ (Obj.mk [x]) ?_
    · change ε F ≫ η F ≫ ε G = ε G
      simp
    · change F.map (𝟙 (Obj.mk [x] : Obj S)) ≫ (φ x).hom =
        (φ x).hom ≫ G.map (𝟙 (Obj.mk [x] : Obj S))
      simp
  | cons y l =>
    change μ F (Obj.mk [x]) (Obj.mk (y :: l)) ≫ δ F (Obj.mk [x]) (Obj.mk (y :: l)) ≫
      ((φ x).hom ⊗ₘ (extendIso F G φ (y :: l)).hom) ≫
        μ G (Obj.mk [x]) (Obj.mk (y :: l)) = _
    simp

/-- The extension of a family of isomorphisms on the one-strand objects is a monoidal family. -/
theorem extendIso_isMonoidalFamily :
    IsMonoidalFamily (F := F) (G := G) (fun X : Obj S => (extendIso F G φ X.as).hom) where
  unit := by
    change ε F ≫ η F ≫ ε G = ε G
    simp
  tensor := by
    intro (l : List S.Label) Y
    induction l with
    | nil =>
      refine Functor.Monoidal.family_tensor_unit_left
        (fun X : Obj S => (extendIso F G φ X.as).hom) ?_ Y ?_
      · change ε F ≫ η F ≫ ε G = ε G
        simp
      · change F.map (𝟙 Y) ≫ (extendIso F G φ Y.as).hom =
          (extendIso F G φ Y.as).hom ≫ G.map (𝟙 Y)
        simp
    | cons x l ih =>
      refine Functor.Monoidal.family_tensor_assoc
        (fun X : Obj S => (extendIso F G φ X.as).hom) (Obj.mk [x]) (Obj.mk l) Y
        (extendIso_cons φ x l) ih (extendIso_cons φ x (l ++ Y.as)) ?_
      change F.map (𝟙 (Obj.mk (x :: (l ++ Y.as)) : Obj S)) ≫
          (extendIso F G φ (x :: (l ++ Y.as))).hom =
        (extendIso F G φ (x :: (l ++ Y.as))).hom ≫
          G.map (𝟙 (Obj.mk (x :: (l ++ Y.as)) : Obj S))
      simp

/-- The monoidal natural isomorphism between two monoidal functors on the word category which
extends a family of isomorphisms on the one-strand objects, when the extended family is natural
at every generator. -/
def natIsoOfGen (hgen : ∀ g : Gen S, F.map (genHom g) ≫ (extendIso F G φ g.cod).hom =
    (extendIso F G φ g.dom).hom ≫ G.map (genHom g)) : F ≅ G :=
  NatIso.ofComponents (fun X => extendIso F G φ X.as)
    (fun f => natural_of_genHom (extendIso_isMonoidalFamily φ) hgen f)

/-- The natural isomorphism `natIsoOfGen` is monoidal. -/
theorem natIsoOfGen_isMonoidal (hgen : ∀ g : Gen S,
    F.map (genHom g) ≫ (extendIso F G φ g.cod).hom =
      (extendIso F G φ g.dom).hom ≫ G.map (genHom g)) :
    NatTrans.IsMonoidal (natIsoOfGen φ hgen).hom :=
  ⟨(extendIso_isMonoidalFamily φ).unit, (extendIso_isMonoidalFamily φ).tensor⟩

/-- Two monoidal natural transformations between monoidal functors on the word category which
agree on the one-strand objects are equal. -/
theorem natTrans_ext_of_singleton (α β : F ⟶ G) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : ∀ x : S.Label, α.app (Obj.mk [x]) = β.app (Obj.mk [x])) : α = β := by
  ext X
  suffices h' : ∀ l : List S.Label, α.app (Obj.mk l) = β.app (Obj.mk l) from h' X
  intro l
  induction l with
  | nil =>
    change α.app (𝟙_ (Obj S)) = β.app (𝟙_ (Obj S))
    rw [(NatTrans.IsMonoidal.isMonoidalFamily α).app_unit,
      (NatTrans.IsMonoidal.isMonoidalFamily β).app_unit]
  | cons x l ih =>
    change α.app ((Obj.mk [x] : Obj S) ⊗ (Obj.mk l)) = β.app ((Obj.mk [x] : Obj S) ⊗ (Obj.mk l))
    rw [(NatTrans.IsMonoidal.isMonoidalFamily α).app_tensor,
      (NatTrans.IsMonoidal.isMonoidalFamily β).app_tensor, h x, ih]

/-- Two monoidal natural transformations between monoidal functors on the word category agree at
a strand exactly when they agree at the dual strand. -/
theorem app_dual_eq_iff (α β : F ⟶ G) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (x : S.Label) :
    α.app (Obj.mk [S.dual x]) = β.app (Obj.mk [S.dual x]) ↔
      α.app (Obj.mk [x]) = β.app (Obj.mk [x]) :=
  let _ := exactPairingOfEq x (S.dual x) rfl
  ⟨NatTrans.IsMonoidal.app_eq_of_exactPairing_right α β (Obj.mk [x]) (Obj.mk [S.dual x]),
    NatTrans.IsMonoidal.app_eq_of_exactPairing_left α β (Obj.mk [x]) (Obj.mk [S.dual x])⟩

/-- The extended family is natural at a cup exactly when the given isomorphisms at a strand and
at its dual carry the coevaluation of the image pairing under `F` to that of the image pairing
under `G`. -/
theorem extendIso_natural_cup_iff (x : S.Label) :
    F.map (genHom (.cup x)) ≫ (extendIso F G φ [x, S.dual x]).hom =
        (extendIso F G φ []).hom ≫ G.map (genHom (.cup x)) ↔
      (ε F ≫ F.map (genHom (.cup x)) ≫ δ F (Obj.mk [x]) (Obj.mk [S.dual x])) ≫
          ((φ x).hom ⊗ₘ (φ (S.dual x)).hom) =
        ε G ≫ G.map (genHom (.cup x)) ≫ δ G (Obj.mk [x]) (Obj.mk [S.dual x]) :=
  let _ := exactPairingOfEq x (S.dual x) rfl
  (extendIso_isMonoidalFamily φ).natural_coevaluation_iff (Obj.mk [x]) (Obj.mk [S.dual x])

/-- The extended family is natural at a cap exactly when the given isomorphisms at a strand and
at its dual carry the evaluation of the image pairing under `G` to that of the image pairing
under `F`. -/
theorem extendIso_natural_cap_iff (x : S.Label) :
    F.map (genHom (.cap x)) ≫ (extendIso F G φ []).hom =
        (extendIso F G φ [S.dual x, x]).hom ≫ G.map (genHom (.cap x)) ↔
      ((φ (S.dual x)).hom ⊗ₘ (φ x).hom) ≫ μ G (Obj.mk [S.dual x]) (Obj.mk [x]) ≫
          G.map (genHom (.cap x)) ≫ η G =
        μ F (Obj.mk [S.dual x]) (Obj.mk [x]) ≫ F.map (genHom (.cap x)) ≫ η F :=
  let _ := exactPairingOfEq x (S.dual x) rfl
  (extendIso_isMonoidalFamily φ).natural_evaluation_iff (Obj.mk [x]) (Obj.mk [S.dual x])

section Duals

variable {a : ∀ X, F.obj X ⟶ G.obj X} (ha : IsMonoidalFamily a)
  (hcap : ∀ x : S.Label,
    F.map (genHom (.cap x)) ≫ a (Obj.mk []) = a (Obj.mk [S.dual x, x]) ≫ G.map (genHom (.cap x)))

omit [MonoidalCategory D] [F.Monoidal] [G.Monoidal] in
include hcap in
/-- A family which is natural at the caps is natural at the evaluation of the pairing of a
strand with any strand equal to its dual. -/
theorem natural_evaluation_of_eq (x y : S.Label) (h : S.dual x = y) :
    F.map (exactPairingOfEq x y h).evaluation' ≫ a (Obj.mk []) =
      a (Obj.mk [y, x]) ≫ G.map (exactPairingOfEq x y h).evaluation' := by
  subst h
  exact hcap x

include ha hcap in
/-- A monoidal family which is natural at the caps is natural at the evaluation of every
object with its chosen right dual. -/
theorem natural_evaluation_rightDual (X : Obj S) :
    F.map (ε_ X Xᘁ) ≫ a (𝟙_ (Obj S)) = a (Xᘁ ⊗ X) ≫ G.map (ε_ X Xᘁ) := by
  revert X
  intro (l : List S.Label)
  induction l with
  | nil => exact ha.natural_unit_evaluation
  | cons x l ih =>
    exact @IsMonoidalFamily.natural_tensor_evaluation _ _ _ _ _ _ _ _ _ _ a ha
      (Obj.mk [x]) (Obj.mk l) (Obj.mk [S.dual x]) (Obj.mk l : Obj S)ᘁ (exactPairingOfEq x _ rfl)
      inferInstance
      (hcap x) ih

include ha hcap in
/-- A monoidal family which is natural at the caps is natural at the evaluation of every
object with its chosen left dual. -/
theorem natural_evaluation_leftDual (X : Obj S) :
    F.map (ε_ (ᘁX) X) ≫ a (𝟙_ (Obj S)) = a (X ⊗ (ᘁX)) ≫ G.map (ε_ (ᘁX) X) := by
  revert X
  intro (l : List S.Label)
  induction l with
  | nil => exact ha.natural_unit_evaluation
  | cons x l ih =>
    exact @IsMonoidalFamily.natural_tensor_evaluation _ _ _ _ _ _ _ _ _ _ a ha
      (ᘁ(Obj.mk l : Obj S)) (Obj.mk [S.dual.symm x]) (Obj.mk l) (Obj.mk [x]) inferInstance
      (exactPairingOfEq _ x (S.dual.apply_symm_apply x)) ih
      (natural_evaluation_of_eq hcap _ x (S.dual.apply_symm_apply x))

end Duals

end Family

end Autonomous.WordCat

namespace Autonomous

open WordCat

/-- The generating data of the word category of an autonomous signature: the strands are the
object variables with a winding number, the dual of a strand has the next winding number, and
the boxes are the morphism variables, between the wires of their domain and codomain terms. -/
def Signature.wordSig (S : Signature.{u}) : Sig.{u} where
  Label := S.Obj × ℤ
  dual :=
    { toFun := fun w => (w.1, w.2 + 1)
      invFun := fun w => (w.1, w.2 - 1)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  Box := S.Mor
  dom f := (S.dom f).wires
  cod f := (S.cod f).wires

end Autonomous
