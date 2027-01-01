/-
The word category of an autonomous signature is free over it.
-/
import Canon.Lemmas.Autonomous.WordCatGen
import Canon.Lemmas.Autonomous.WordEval
import Canon.Lemmas.Autonomous.Comparison

/-!
# The word category of an autonomous signature is free

The strands of the word category of an autonomous signature are the object variables with a
winding number, and the dual of a strand has the next winding number.  With the variables sent
to their strands of winding number `0` and the morphism variables to their boxes, the word
category is a free autonomous category over the signature (`isFree_wordInterp`):

* existence: a strong monoidal functor is the evaluation functor of the valuation sending a
  strand to the iterated dual of the object of its variable;
* uniqueness: the comparison isomorphisms at the variables extend in exactly one way to the
  strands of all winding numbers through the pairings, then to all objects through the tensor
  comparisons, and the extended family is natural at every generator.
-/

universe u u₂ v₂

open CategoryTheory MonoidalCategory

namespace Autonomous

namespace WordCat

variable {S : Sig.{u}}

/-- The chosen right dual of a list of strands is the reversed list of the dual strands. -/
theorem rightDual_as (X : Obj S) : (Xᘁ).as = (X.as.map S.dual).reverse := by
  suffices h : ∀ l : List S.Label, ((Obj.mk l : Obj S)ᘁ).as = (l.map S.dual).reverse from h X
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((Obj.mk l : Obj S)ᘁ).as ++ [S.dual x] = _
    rw [ih]
    simp

/-- The chosen left dual of a list of strands is the reversed list of the strands whose duals
are the given ones. -/
theorem leftDual_as (X : Obj S) : ((ᘁX : Obj S)).as = (X.as.map S.dual.symm).reverse := by
  suffices h : ∀ l : List S.Label,
      ((ᘁ(Obj.mk l : Obj S) : Obj S)).as = (l.map S.dual.symm).reverse from h X
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((ᘁ(Obj.mk l : Obj S) : Obj S)).as ++ [S.dual.symm x] = _
    rw [ih]
    simp

section Valuation

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (V : Valuation S D)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The evaluation functor on the one-slab word of a generator between objects with the right
lists of labels. -/
theorem Valuation.functor_map_gen (g : Gen S) {X Y : Obj S} (hX : X.as = g.dom)
    (hY : g.cod = Y.as) :
    V.functor.map (homMk (Word.gen g hX hY)) =
      (castIso V.obj hX).hom ≫ V.gen g ≫ (castIso V.obj hY).hom := by
  obtain rfl : X = Obj.mk g.dom := Obj.ext hX
  obtain rfl : Obj.mk g.cod = Y := Obj.ext hY
  refine (V.functor_map_genHom g).trans ?_
  change V.gen g = 𝟙 _ ≫ V.gen g ≫ 𝟙 _
  simp

end Valuation

section Strand

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F G : Obj S ⥤ D}
  [F.Monoidal] [G.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- An isomorphism between the values of two monoidal functors at a strand induces one between
their values at the dual strand, through the images of the pairing of the two strands. -/
def dualStrandIso (x : S.Label) (c : F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x])) :
    F.obj (Obj.mk [S.dual x]) ≅ G.obj (Obj.mk [S.dual x]) :=
  @ExactPairing.rightMateIso D _ _ (F.obj (Obj.mk [x])) (F.obj (Obj.mk [S.dual x]))
    (G.obj (Obj.mk [x])) (G.obj (Obj.mk [S.dual x]))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ G _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl)) c

/-- An isomorphism between the values of two monoidal functors at the dual of a strand induces
one between their values at the strand, through the images of the pairing of the two strands. -/
def predStrandIso (x : S.Label) (c : F.obj (Obj.mk [S.dual x]) ≅ G.obj (Obj.mk [S.dual x])) :
    F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x]) :=
  @ExactPairing.mateIso D _ _ (F.obj (Obj.mk [x])) (F.obj (Obj.mk [S.dual x]))
    (G.obj (Obj.mk [x])) (G.obj (Obj.mk [S.dual x]))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ G _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl)) c

/-- An isomorphism at a strand and the induced isomorphism at the dual strand match the images
of the cup. -/
theorem dualStrandIso_cup (x : S.Label) (c : F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x])) :
    (ε F ≫ F.map (genHom (.cup x)) ≫ δ F (Obj.mk [x]) (Obj.mk [S.dual x])) ≫
        (c.hom ⊗ₘ (dualStrandIso x c).hom) =
      ε G ≫ G.map (genHom (.cup x)) ≫ δ G (Obj.mk [x]) (Obj.mk [S.dual x]) :=
  @ExactPairing.coevaluation_comp_rightMateIso D _ _ (F.obj (Obj.mk [x]))
    (F.obj (Obj.mk [S.dual x])) (G.obj (Obj.mk [x])) (G.obj (Obj.mk [S.dual x]))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ G _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl)) c

/-- An isomorphism at a strand and the induced isomorphism at the dual strand match the images
of the cap. -/
theorem dualStrandIso_cap (x : S.Label) (c : F.obj (Obj.mk [x]) ≅ G.obj (Obj.mk [x])) :
    ((dualStrandIso x c).hom ⊗ₘ c.hom) ≫ μ G (Obj.mk [S.dual x]) (Obj.mk [x]) ≫
        G.map (genHom (.cap x)) ≫ η G =
      μ F (Obj.mk [S.dual x]) (Obj.mk [x]) ≫ F.map (genHom (.cap x)) ≫ η F :=
  @ExactPairing.rightMateIso_comp_evaluation D _ _ (F.obj (Obj.mk [x]))
    (F.obj (Obj.mk [S.dual x])) (G.obj (Obj.mk [x])) (G.obj (Obj.mk [S.dual x]))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ G _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl)) c

/-- An isomorphism at the dual of a strand and the induced isomorphism at the strand match the
images of the cup. -/
theorem predStrandIso_cup (x : S.Label)
    (c : F.obj (Obj.mk [S.dual x]) ≅ G.obj (Obj.mk [S.dual x])) :
    (ε F ≫ F.map (genHom (.cup x)) ≫ δ F (Obj.mk [x]) (Obj.mk [S.dual x])) ≫
        ((predStrandIso x c).hom ⊗ₘ c.hom) =
      ε G ≫ G.map (genHom (.cup x)) ≫ δ G (Obj.mk [x]) (Obj.mk [S.dual x]) :=
  @ExactPairing.coevaluation_comp_mateIso D _ _ (F.obj (Obj.mk [x]))
    (F.obj (Obj.mk [S.dual x])) (G.obj (Obj.mk [x])) (G.obj (Obj.mk [S.dual x]))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ G _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl)) c

/-- An isomorphism at the dual of a strand and the induced isomorphism at the strand match the
images of the cap. -/
theorem predStrandIso_cap (x : S.Label)
    (c : F.obj (Obj.mk [S.dual x]) ≅ G.obj (Obj.mk [S.dual x])) :
    (c.hom ⊗ₘ (predStrandIso x c).hom) ≫ μ G (Obj.mk [S.dual x]) (Obj.mk [x]) ≫
        G.map (genHom (.cap x)) ≫ η G =
      μ F (Obj.mk [S.dual x]) (Obj.mk [x]) ≫ F.map (genHom (.cap x)) ≫ η F :=
  @ExactPairing.mateIso_comp_evaluation D _ _ (F.obj (Obj.mk [x]))
    (F.obj (Obj.mk [S.dual x])) (G.obj (Obj.mk [x])) (G.obj (Obj.mk [S.dual x]))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl))
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ G _ (Obj.mk [x]) (Obj.mk [S.dual x])
      (exactPairingOfEq x _ rfl)) c

omit [MonoidalCategory D] [F.Monoidal] [G.Monoidal] in
/-- A family which is natural at the one-slab word of a generator, between objects with the
right lists of labels, is natural at the morphism of the generator. -/
theorem natural_genHom_of_gen {a : ∀ X, F.obj X ⟶ G.obj X} (g : Gen S) {X Y : Obj S}
    (hX : X.as = g.dom) (hY : g.cod = Y.as)
    (h : F.map (homMk (Word.gen g hX hY)) ≫ a Y = a X ≫ G.map (homMk (Word.gen g hX hY))) :
    F.map (genHom g) ≫ a (Obj.mk g.cod) = a (Obj.mk g.dom) ≫ G.map (genHom g) := by
  obtain rfl : X = Obj.mk g.dom := Obj.ext hX
  obtain rfl : Obj.mk g.cod = Y := Obj.ext hY
  exact h

end Strand

end WordCat

open WordCat

variable (S : Signature.{u})

/-- In the word category of an autonomous signature, with every variable sent to its strand of
winding number `0`, the value of an object term is its list of wires. -/
theorem eval_wordObj (t : ObjTerm S.Obj) :
    t.eval (fun a => (Obj.mk [(a, 0)] : Obj S.wordSig)) = Obj.mk t.wires := by
  induction t with
  | var a => rfl
  | unit => rfl
  | tensor s t ihs iht =>
    change s.eval _ ⊗ t.eval _ = _
    rw [ihs, iht]
    rfl
  | leftDual t ih =>
    change (ᘁ(t.eval _) : Obj S.wordSig) = _
    rw [ih]
    refine Obj.ext ((leftDual_as _).trans ?_)
    simp only [ObjTerm.wires, List.map_reverse]
    rfl
  | rightDual t ih =>
    change (t.eval _)ᘁ = _
    rw [ih]
    refine Obj.ext ((rightDual_as _).trans ?_)
    simp only [ObjTerm.wires, List.map_reverse]
    rfl

/-- The interpretation of an autonomous signature in its word category: a variable is its
strand of winding number `0`, and a morphism variable is its box. -/
def wordInterp : Interpretation S (Obj S.wordSig) where
  obj a := Obj.mk [(a, 0)]
  hom f := homMk (Word.gen (Gen.box f : Gen S.wordSig) (eval_wordObj S (S.dom f))
    (eval_wordObj S (S.cod f)).symm)

section Existence

variable {S} {α : Type u} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The iterated right dual of an object. -/
def rightDualIter (Y : D) : ℕ → D
  | 0 => Y
  | n + 1 => (rightDualIter Y n)ᘁ

/-- The iterated left dual of an object. -/
def leftDualIter (Y : D) : ℕ → D
  | 0 => Y
  | n + 1 => (ᘁ(leftDualIter Y n) : D)

/-- The iterated dual of an object, indexed by the integers: the `n`-fold right dual for
`n ≥ 0` and the `-n`-fold left dual for `n < 0`. -/
def dualPow (Y : D) : ℤ → D
  | Int.ofNat n => rightDualIter Y n
  | Int.negSucc n => leftDualIter Y (n + 1)

/-- Each iterated dual is exactly paired with the next one. -/
@[instance_reducible]
def dualPowPairing (Y : D) : ∀ n : ℤ, ExactPairing (dualPow Y n) (dualPow Y (n + 1))
  | Int.ofNat n => inferInstanceAs (ExactPairing (rightDualIter Y n) ((rightDualIter Y n)ᘁ))
  | Int.negSucc 0 => inferInstanceAs (ExactPairing (ᘁY : D) Y)
  | Int.negSucc (n + 1) =>
    inferInstanceAs (ExactPairing (ᘁ(leftDualIter Y (n + 1)) : D) (leftDualIter Y (n + 1)))

/-- The object of a strand: the iterated dual, by the winding number, of the object of its
variable. -/
def strandObj (o : α → D) (w : α × ℤ) : D := dualPow (o w.1) w.2

/-- The valuation of the word signature given by objects for the variables, iterated duals for
the strands, and given morphisms for the boxes. -/
def wordValuation (o : S.Obj → D)
    (b : ∀ f : S.Mor,
      listObj (strandObj o) (S.dom f).wires ⟶ listObj (strandObj o) (S.cod f).wires) :
    Valuation S.wordSig D where
  obj := strandObj o
  pairing w := dualPowPairing (o w.1) w.2
  box := b

/-- The value of the evaluation functor at the strand of winding number `0` of a variable is
the object of the variable. -/
def wordVarIso (o : S.Obj → D)
    (b : ∀ f : S.Mor,
      listObj (strandObj o) (S.dom f).wires ⟶ listObj (strandObj o) (S.cod f).wires)
    (a : S.Obj) : (wordValuation o b).functor.obj (Obj.mk [(a, 0)]) ≅ o a :=
  ρ_ (o a)

/-- The comparison isomorphisms of the evaluation functor on the object terms do not depend on
the morphisms chosen for the boxes. -/
theorem compIso_wordValuation_hom (o : S.Obj → D)
    (b b' : ∀ f : S.Mor,
      listObj (strandObj o) (S.dom f).wires ⟶ listObj (strandObj o) (S.cod f).wires)
    (t : ObjTerm S.Obj) :
    (compIso (wordValuation o b).functor (wordVarIso o b) t).hom =
      (compIso (wordValuation o b').functor (wordVarIso o b') t).hom := by
  have ha : IsMonoidalFamily (F := (wordValuation o b').functor)
      (G := (wordValuation o b).functor) (fun X => 𝟙 (listObj (strandObj o) X.as)) :=
    { unit := by
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        simp
      tensor := fun X Y => by
        change (appIso (strandObj o) X.as Y.as).inv ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ (appIso (strandObj o) X.as Y.as).inv
        simp }
  have hcap : ∀ x : S.wordSig.Label,
      (wordValuation o b').functor.map (genHom (.cap x)) ≫ 𝟙 _ =
        𝟙 _ ≫ (wordValuation o b).functor.map (genHom (.cap x)) := fun x =>
    (Category.comp_id _).trans ((((wordValuation o b').functor_map_genHom (.cap x)).trans
      ((wordValuation o b).functor_map_genHom (.cap x)).symm).trans (Category.id_comp _).symm)
  have h := compIso_comp_of_family ha (natural_evaluation_rightDual ha hcap)
    (natural_evaluation_leftDual ha hcap) (wordVarIso o b') (wordVarIso o b)
    (fun x => Category.id_comp _) t
  exact (Category.id_comp _).symm.trans h

/-- The comparison of the list tensor product of the wires of an object term with the value of
the term, through the evaluation functor of the word category. -/
def wordTermIso (o : S.Obj → D)
    (b : ∀ f : S.Mor,
      listObj (strandObj o) (S.dom f).wires ⟶ listObj (strandObj o) (S.cod f).wires)
    (t : ObjTerm S.Obj) : listObj (strandObj o) t.wires ≅ t.eval o :=
  (castIso (strandObj o) (eval_wordObj S t)).symm ≪≫
    compIso (wordValuation o b).functor (wordVarIso o b) t

/-- The morphisms of the boxes obtained from an interpretation by conjugation with given
isomorphisms between the list tensor products of wires and the values of the terms. -/
def wordBox (j : Interpretation S D)
    (κ : ∀ t : ObjTerm S.Obj, listObj (strandObj j.obj) t.wires ≅ t.eval j.obj) (f : S.Mor) :
    listObj (strandObj j.obj) (S.dom f).wires ⟶ listObj (strandObj j.obj) (S.cod f).wires :=
  (κ (S.dom f)).hom ≫ j.hom f ≫ (κ (S.cod f)).inv

/-- A cancellation of isomorphisms used for the value of a box under the evaluation functor. -/
theorem wordBox_aux {E : Type u₂} [Category.{v₂} E] {A A' B B' P Q : E} (c₁ : A' ≅ A)
    (c₂ : B' ≅ B) (p₀ p : A' ≅ P) (q₀ q : B' ≅ Q) (hp : p₀.hom = p.hom) (hq : q₀.hom = q.hom)
    (m : P ⟶ Q) :
    (c₁.hom ≫ ((c₁.symm ≪≫ p₀).hom ≫ m ≫ (c₂.symm ≪≫ q₀).inv) ≫ c₂.inv) ≫ q.hom =
      p.hom ≫ m := by
  obtain rfl : p₀ = p := Iso.ext hp
  obtain rfl : q₀ = q := Iso.ext hq
  simp

/-- The signature with the same object variables and no morphism variable. -/
def Signature.objOnly (S : Signature.{u}) : Signature.{u} where
  Obj := S.Obj
  Mor := PEmpty
  dom := PEmpty.elim
  cod := PEmpty.elim

variable (S) in
/-- Every interpretation of an autonomous signature in a rigid monoidal category is the image of
the interpretation in the word category under a strong monoidal functor. -/
theorem exists_isComparison_wordInterp (j : Interpretation S D) :
    ∃ (F : Obj S.wordSig ⥤ D) (_ : F.Monoidal)
      (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval (wordInterp S).obj) ≅ t.eval j.obj),
      (wordInterp S).IsComparison F j φ := by
  let b₀ := wordBox j (wordTermIso (S := S.objOnly) j.obj (fun f => f.elim))
  let b₁ := wordBox j (wordTermIso j.obj b₀)
  refine ⟨(wordValuation j.obj b₁).functor, inferInstance,
    compIso _ (wordVarIso j.obj b₁),
    ((wordInterp S).isComparison_iff _ j _).mpr ⟨fun t => rfl, fun f => ?_⟩⟩
  have hmap : (wordValuation j.obj b₁).functor.map ((wordInterp S).hom f) =
      (castIso (strandObj j.obj) (eval_wordObj S (S.dom f))).hom ≫ b₁ f ≫
        (castIso (strandObj j.obj) (eval_wordObj S (S.cod f)).symm).hom :=
    Valuation.functor_map_gen (wordValuation j.obj b₁) (Gen.box f : Gen S.wordSig) _ _
  exact (congrArg (· ≫ (compIso (wordValuation j.obj b₁).functor (wordVarIso j.obj b₁)
      (S.cod f)).hom) hmap).trans
    (wordBox_aux (castIso (strandObj j.obj) (eval_wordObj S (S.dom f)))
      (castIso (strandObj j.obj) (eval_wordObj S (S.cod f)))
      (compIso (wordValuation j.obj b₀).functor (wordVarIso j.obj b₀) (S.dom f))
      (compIso (wordValuation j.obj b₁).functor (wordVarIso j.obj b₁) (S.dom f))
      (compIso (wordValuation j.obj b₀).functor (wordVarIso j.obj b₀) (S.cod f))
      (compIso (wordValuation j.obj b₁).functor (wordVarIso j.obj b₁) (S.cod f))
      (compIso_wordValuation_hom j.obj b₀ b₁ _) (compIso_wordValuation_hom j.obj b₀ b₁ _)
      (j.hom f))

end Existence

section Uniqueness

variable {S} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F G : Obj S.wordSig ⥤ D} [F.Monoidal] [G.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The isomorphisms at the strands of non-negative winding number induced by isomorphisms at
the strands of winding number `0`: each one is carried to the next through the pairings. -/
def strandIsoNat (χ₀ : ∀ a : S.Obj, F.obj (Obj.mk [(a, 0)]) ≅ G.obj (Obj.mk [(a, 0)]))
    (a : S.Obj) :
    ∀ n : ℕ, F.obj (Obj.mk [(a, Int.ofNat n)]) ≅ G.obj (Obj.mk [(a, Int.ofNat n)])
  | 0 => χ₀ a
  | n + 1 => dualStrandIso (S := S.wordSig) (a, Int.ofNat n) (strandIsoNat χ₀ a n)

/-- The isomorphisms at the strands of negative winding number induced by isomorphisms at the
strands of winding number `0`: each one is carried to the previous one through the pairings. -/
def strandIsoNegSucc (χ₀ : ∀ a : S.Obj, F.obj (Obj.mk [(a, 0)]) ≅ G.obj (Obj.mk [(a, 0)]))
    (a : S.Obj) :
    ∀ n : ℕ, F.obj (Obj.mk [(a, Int.negSucc n)]) ≅ G.obj (Obj.mk [(a, Int.negSucc n)])
  | 0 => predStrandIso (S := S.wordSig) (a, Int.negSucc 0) (χ₀ a)
  | n + 1 => predStrandIso (S := S.wordSig) (a, Int.negSucc (n + 1)) (strandIsoNegSucc χ₀ a n)

/-- The isomorphisms at all strands induced by isomorphisms at the strands of winding number
`0`, through the pairings of consecutive strands. -/
def strandIso (χ₀ : ∀ a : S.Obj, F.obj (Obj.mk [(a, 0)]) ≅ G.obj (Obj.mk [(a, 0)])) :
    ∀ w : S.wordSig.Label, F.obj (Obj.mk [w]) ≅ G.obj (Obj.mk [w])
  | (a, Int.ofNat n) => strandIsoNat χ₀ a n
  | (a, Int.negSucc n) => strandIsoNegSucc χ₀ a n

/-- The induced isomorphisms at a strand and at its dual match the images of the cup. -/
theorem strandIso_cup (χ₀ : ∀ a : S.Obj, F.obj (Obj.mk [(a, 0)]) ≅ G.obj (Obj.mk [(a, 0)]))
    (x : S.wordSig.Label) :
    (ε F ≫ F.map (genHom (.cup x)) ≫ δ F (Obj.mk [x]) (Obj.mk [S.wordSig.dual x])) ≫
        ((strandIso χ₀ x).hom ⊗ₘ (strandIso χ₀ (S.wordSig.dual x)).hom) =
      ε G ≫ G.map (genHom (.cup x)) ≫ δ G (Obj.mk [x]) (Obj.mk [S.wordSig.dual x]) :=
  match x with
  | (a, Int.ofNat n) => dualStrandIso_cup (S := S.wordSig) (a, Int.ofNat n) (strandIsoNat χ₀ a n)
  | (a, Int.negSucc 0) => predStrandIso_cup (S := S.wordSig) (a, Int.negSucc 0) (χ₀ a)
  | (a, Int.negSucc (n + 1)) =>
    predStrandIso_cup (S := S.wordSig) (a, Int.negSucc (n + 1)) (strandIsoNegSucc χ₀ a n)

/-- The induced isomorphisms at a strand and at its dual match the images of the cap. -/
theorem strandIso_cap (χ₀ : ∀ a : S.Obj, F.obj (Obj.mk [(a, 0)]) ≅ G.obj (Obj.mk [(a, 0)]))
    (x : S.wordSig.Label) :
    ((strandIso χ₀ (S.wordSig.dual x)).hom ⊗ₘ (strandIso χ₀ x).hom) ≫
        μ G (Obj.mk [S.wordSig.dual x]) (Obj.mk [x]) ≫ G.map (genHom (.cap x)) ≫ η G =
      μ F (Obj.mk [S.wordSig.dual x]) (Obj.mk [x]) ≫ F.map (genHom (.cap x)) ≫ η F :=
  match x with
  | (a, Int.ofNat n) => dualStrandIso_cap (S := S.wordSig) (a, Int.ofNat n) (strandIsoNat χ₀ a n)
  | (a, Int.negSucc 0) => predStrandIso_cap (S := S.wordSig) (a, Int.negSucc 0) (χ₀ a)
  | (a, Int.negSucc (n + 1)) =>
    predStrandIso_cap (S := S.wordSig) (a, Int.negSucc (n + 1)) (strandIsoNegSucc χ₀ a n)

omit [MonoidalCategory D] [F.Monoidal] [G.Monoidal] in
/-- A square of morphisms commutes when both of its sides are carried to the same morphism by
compatible isomorphisms. -/
theorem natural_of_comparisons {E : Type u₂} [Category.{v₂} E] {A A' B B' P Q : E}
    {p : A ⟶ B} {q : A' ⟶ B'} {c : A ⟶ A'} {d : B ⟶ B'} {φA : A ≅ P} {ψA : A' ≅ P}
    {φB : B ≅ Q} {ψB : B' ≅ Q} {m : P ⟶ Q} (h1 : p ≫ φB.hom = φA.hom ≫ m)
    (h2 : q ≫ ψB.hom = ψA.hom ≫ m) (h3 : c ≫ ψA.hom = φA.hom) (h4 : d ≫ ψB.hom = φB.hom) :
    p ≫ d = c ≫ q := by
  rw [← cancel_mono ψB.hom, Category.assoc, h4, h1, Category.assoc, h2, ← Category.assoc, h3]

variable [RigidCategory D]

variable (S) in
/-- Two strong monoidal functors carrying the interpretation in the word category to the same
interpretation are related by exactly one monoidal natural isomorphism compatible with the
comparison isomorphisms at the variables. -/
theorem existsUnique_natIso_wordInterp (j : Interpretation S D) (F G : Obj S.wordSig ⥤ D)
    [F.Monoidal] [G.Monoidal]
    (φ : ∀ t : ObjTerm S.Obj, F.obj (t.eval (wordInterp S).obj) ≅ t.eval j.obj)
    (ψ : ∀ t : ObjTerm S.Obj, G.obj (t.eval (wordInterp S).obj) ≅ t.eval j.obj)
    (hφ : (wordInterp S).IsComparison F j φ) (hψ : (wordInterp S).IsComparison G j ψ) :
    ∃! θ : F ≅ G, NatTrans.IsMonoidal θ.hom ∧
      ∀ a : S.Obj, θ.hom.app ((wordInterp S).obj a) ≫ (ψ (ObjTerm.var a)).hom =
        (φ (ObjTerm.var a)).hom := by
  let χ₀ : ∀ a : S.Obj, F.obj (Obj.mk [(a, 0)]) ≅ G.obj (Obj.mk [(a, 0)]) :=
    fun a => φ (.var a) ≪≫ (ψ (.var a)).symm
  have ha := extendIso_isMonoidalFamily (strandIso χ₀)
  have hcup : ∀ x : S.wordSig.Label,
      F.map (genHom (.cup x)) ≫ (extendIso F G (strandIso χ₀) [x, S.wordSig.dual x]).hom =
        (extendIso F G (strandIso χ₀) []).hom ≫ G.map (genHom (.cup x)) :=
    fun x => (extendIso_natural_cup_iff (strandIso χ₀) x).mpr (strandIso_cup χ₀ x)
  have hcap : ∀ x : S.wordSig.Label,
      F.map (genHom (.cap x)) ≫ (extendIso F G (strandIso χ₀) []).hom =
        (extendIso F G (strandIso χ₀) [S.wordSig.dual x, x]).hom ≫ G.map (genHom (.cap x)) :=
    fun x => (extendIso_natural_cap_iff (strandIso χ₀) x).mpr (strandIso_cap χ₀ x)
  obtain ⟨hφ1, hφ2⟩ := ((wordInterp S).isComparison_iff F j φ).mp hφ
  obtain ⟨hψ1, hψ2⟩ := ((wordInterp S).isComparison_iff G j ψ).mp hψ
  have hcomp : ∀ t : ObjTerm S.Obj,
      (extendIso F G (strandIso χ₀) (t.eval (wordInterp S).obj).as).hom ≫ (ψ t).hom =
        (φ t).hom := by
    intro t
    rw [hφ1 t, hψ1 t]
    refine compIso_comp_of_family ha (natural_evaluation_rightDual ha hcap)
      (natural_evaluation_leftDual ha hcap) _ _ (fun a => ?_) t
    change ((φ (.var a)).hom ≫ (ψ (.var a)).inv) ≫ (ψ (.var a)).hom = _
    simp
  have hbox : ∀ f : S.Mor,
      F.map (genHom (Gen.box f : Gen S.wordSig)) ≫
          (extendIso F G (strandIso χ₀) (Gen.box f : Gen S.wordSig).cod).hom =
        (extendIso F G (strandIso χ₀) (Gen.box f : Gen S.wordSig).dom).hom ≫
          G.map (genHom (Gen.box f : Gen S.wordSig)) := fun f =>
    natural_genHom_of_gen (a := fun X => (extendIso F G (strandIso χ₀) X.as).hom)
      (Gen.box f : Gen S.wordSig) (eval_wordObj S (S.dom f)) (eval_wordObj S (S.cod f)).symm
      (natural_of_comparisons (hφ2 f) (hψ2 f) (hcomp (S.dom f)) (hcomp (S.cod f)))
  have hgen : ∀ g : Gen S.wordSig,
      F.map (genHom g) ≫ (extendIso F G (strandIso χ₀) g.cod).hom =
        (extendIso F G (strandIso χ₀) g.dom).hom ≫ G.map (genHom g) := by
    intro g
    cases g with
    | cup x => exact hcup x
    | cap x => exact hcap x
    | box f => exact hbox f
  refine ⟨natIsoOfGen (strandIso χ₀) hgen, ⟨natIsoOfGen_isMonoidal (strandIso χ₀) hgen,
    fun a => ?_⟩, ?_⟩
  · change ((φ (.var a)).hom ≫ (ψ (.var a)).inv) ≫ (ψ (.var a)).hom = _
    simp
  · rintro θ ⟨hθ, hθa⟩
    have hθ' := natIsoOfGen_isMonoidal (strandIso χ₀) hgen
    refine Iso.ext (natTrans_ext_of_singleton _ _ ?_)
    rintro ⟨a, n⟩
    induction n using Int.induction_on with
    | zero =>
      refine (cancel_mono (ψ (.var a)).hom).mp ((hθa a).trans ?_)
      change _ = ((φ (.var a)).hom ≫ (ψ (.var a)).inv) ≫ (ψ (.var a)).hom
      simp
    | succ k ih =>
      exact (app_dual_eq_iff θ.hom (natIsoOfGen (strandIso χ₀) hgen).hom
        ((a, (k : ℤ)) : S.wordSig.Label)).mpr ih
    | pred k ih =>
      refine (app_dual_eq_iff θ.hom (natIsoOfGen (strandIso χ₀) hgen).hom
        ((a, -(k : ℤ) - 1) : S.wordSig.Label)).mp ?_
      have hd : S.wordSig.dual (a, -(k : ℤ) - 1) = (a, -(k : ℤ)) :=
        Prod.ext rfl (Int.sub_add_cancel _ _)
      rw [hd]
      exact ih

end Uniqueness

/-- The word category of an autonomous signature, with the interpretation by strands of winding
number `0` and boxes, is a free autonomous category over the signature. -/
theorem isFree_wordInterp : IsFree.{u, u, u, u₂, v₂} (wordInterp S) :=
  fun _ _ _ _ j => ⟨exists_isComparison_wordInterp S j,
    fun F G _ _ φ ψ hφ hψ => existsUnique_natIso_wordInterp S j F G φ ψ hφ hψ⟩

end Autonomous
