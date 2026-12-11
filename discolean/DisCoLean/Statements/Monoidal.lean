import DisCoLean.Monoidal
import DisCoLean.Mathlib

/-!
# DisCoPy diagrams are the morphisms of the free premonoidal category

The model is `discopy.monoidal.Diagram` with one box per layer and no colours,
as `Diagram.encode` writes it. Morphisms are untyped, with `dom` and `cod` as
the Python has, so every law is a plain equality; a law about `f ≫ g` assumes
`cod f = dom g`. The definitions are restated by `rfl` and each theorem names
one broken implementation it rules out. `Audit.lean` covers this file, and
`test_monoidal.py` links the model to the Python, not a proof.
-/

namespace DisCoLean.Statements.Monoidal

open _root_.DisCoLean.Monoidal.Staircase
open _root_.DisCoLean.Monoidal (StrictPremonoidal)
open _root_.DisCoLean.Monoidal.Staircase (Signature)

/-! ## Definitions: strict premonoidal categories -/

section
variable (C : StrictPremonoidal) (X Y Z : C.Ob) (f g h : C.Hom)

local infixl:65 " ≫ " => C.comp
local infixl:70 " ⊗ " => C.tensor
local infixr:75 " ⋊ " => C.whiskerLeft
local infixl:75 " ⋉ " => C.whiskerRight

/-- A category: identities and an associative composition. -/
theorem category_def (fg : C.cod f = C.dom g) (gh : C.cod g = C.dom h) :
    C.dom (C.id X) = X ∧ C.cod (C.id X) = X
    ∧ C.dom (f ≫ g) = C.dom f ∧ C.cod (f ≫ g) = C.cod g
    ∧ C.id (C.dom f) ≫ f = f ∧ f ≫ C.id (C.cod f) = f
    ∧ (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  ⟨C.dom_id X, C.cod_id X, C.dom_comp f g fg, C.cod_comp f g fg,
    C.id_comp f, C.comp_id f, C.assoc f g h fg gh⟩

/-- The objects are a monoid. -/
theorem monoid_def :
    C.unit ⊗ X = X ∧ X ⊗ C.unit = X ∧ (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  ⟨C.unit_tensor X, C.tensor_unit X, C.tensor_assoc X Y Z⟩

/-- Each object whiskers morphisms on the left and on the right, as a functor. -/
theorem whisker_def (fg : C.cod f = C.dom g) :
    C.dom (X ⋊ f) = X ⊗ C.dom f ∧ C.cod (X ⋊ f) = X ⊗ C.cod f
    ∧ C.dom (f ⋉ X) = C.dom f ⊗ X ∧ C.cod (f ⋉ X) = C.cod f ⊗ X
    ∧ X ⋊ C.id Y = C.id (X ⊗ Y) ∧ C.id X ⋉ Y = C.id (X ⊗ Y)
    ∧ X ⋊ (f ≫ g) = (X ⋊ f) ≫ (X ⋊ g) ∧ (f ≫ g) ⋉ X = (f ⋉ X) ≫ (g ⋉ X) :=
  ⟨C.dom_whiskerLeft X f, C.cod_whiskerLeft X f, C.dom_whiskerRight f X,
    C.cod_whiskerRight f X, C.whiskerLeft_id X Y, C.id_whiskerRight X Y,
    C.whiskerLeft_comp X f g fg, C.comp_whiskerRight f g X fg⟩

/-- Whiskering is strictly unital and associative. No interchange is asked. -/
theorem strict_def :
    C.unit ⋊ f = f ∧ f ⋉ C.unit = f
    ∧ (X ⊗ Y) ⋊ f = X ⋊ (Y ⋊ f) ∧ f ⋉ (X ⊗ Y) = (f ⋉ X) ⋉ Y
    ∧ (X ⋊ f) ⋉ Y = X ⋊ (f ⋉ Y) :=
  ⟨C.unit_whiskerLeft f, C.whiskerRight_unit f, C.tensor_whiskerLeft X Y f,
    C.whiskerRight_tensor f X Y, C.whisker_assoc X f Y⟩

/-- The tensor of two morphisms does the first one first. -/
theorem tensorHom_def : C.tensorHom f g = (f ⋉ C.dom g) ≫ (C.cod f ⋊ g) := rfl

/-- A strict premonoidal functor preserves all of it, on the nose. -/
theorem functor_def (D : StrictPremonoidal) (F : Functor C D) (fg : C.cod f = C.dom g) :
    D.dom (F.map f) = F.ob (C.dom f) ∧ D.cod (F.map f) = F.ob (C.cod f)
    ∧ F.map (C.id X) = D.id (F.ob X) ∧ F.map (f ≫ g) = D.comp (F.map f) (F.map g)
    ∧ F.ob C.unit = D.unit ∧ F.ob (X ⊗ Y) = D.tensor (F.ob X) (F.ob Y)
    ∧ F.map (X ⋊ f) = D.whiskerLeft (F.ob X) (F.map f)
    ∧ F.map (f ⋉ X) = D.whiskerRight (F.map f) (F.ob X) :=
  ⟨F.dom_map f, F.cod_map f, F.map_id X, F.map_comp f g fg, F.ob_unit,
    F.ob_tensor X Y, F.map_whiskerLeft X f, F.map_whiskerRight f X⟩

/-- The product of a list of objects. -/
theorem prod_def (Xs : List C.Ob) : C.prod [] = C.unit
    ∧ C.prod (X :: Xs) = X ⊗ C.prod Xs := ⟨rfl, rfl⟩

end

/-! ## Definitions: Diagram(S), for a signature `S` of objects and boxes -/

variable {S : Signature}

/-- A layer is a box between wires. -/
theorem layer_def (l : Layer S) : l.dom = l.left ++ S.dom l.box ++ l.right
    ∧ l.cod = l.left ++ S.cod l.box ++ l.right := ⟨rfl, rfl⟩

/-- A diagram is a domain and its boxes_and_offsets, as `Diagram.encode` writes them:
each box at its offset, decoded to a list of layers, each starting where the
previous one ends.
Rules out: boxes_and_offsets that do not fit, which Python's `Diagram.decode` rejects. -/
theorem diagram_def (X : List S.Ob) (l : Layer S) (ls : List (Layer S))
    (b : S.Box) (o : Nat) (I : List (S.Box × Nat)) :
    (Composable X [] ↔ True) ∧ codFrom X [] = X
    ∧ (Composable X (l :: ls) ↔ l.dom = X ∧ Composable l.cod ls)
    ∧ codFrom X (l :: ls) = codFrom l.cod ls
    ∧ Layer.at X b o = ⟨X.take o, b, X.drop (o + (S.dom b).length)⟩
    ∧ decode X ((b, o) :: I) = Layer.at X b o :: decode (Layer.at X b o).cod I
    ∧ (Fits X ((b, o) :: I) ↔ o + (S.dom b).length ≤ X.length
      ∧ (Layer.at X b o).dom = X ∧ Fits (Layer.at X b o).cod I)
    ∧ ∀ f : Diagram S, f.inside = decode f.dom f.boxes_and_offsets
      ∧ Composable f.dom f.inside ∧ f.cod = codFrom f.dom f.inside :=
  ⟨Iff.rfl, rfl, Iff.rfl, rfl, rfl, rfl, Iff.rfl, fun f => ⟨rfl, f.composable, rfl⟩⟩

variable [DecidableEq S.Ob]

/-- The identity is empty, composition concatenates, whiskering adds wires
to every layer, a box is one layer. -/
theorem operations_def (X : List S.Ob) (f g : Diagram S) (b : S.Box) :
    (Diagram.id X).dom = X ∧ (Diagram.id X).inside = []
    ∧ (f.cod = g.dom → (f.comp g).dom = f.dom
      ∧ (f.comp g).inside = f.inside ++ g.inside)
    ∧ (Diagram.whiskerLeft X f).dom = X ++ f.dom ∧ (Diagram.whiskerLeft X f).inside
      = f.inside.map (fun l => ⟨X ++ l.left, l.box, l.right⟩)
    ∧ (f.whiskerRight X).dom = f.dom ++ X ∧ (f.whiskerRight X).inside
      = f.inside.map (fun l => ⟨l.left, l.box, l.right ++ X⟩)
    ∧ (Diagram.box b).dom = S.dom b ∧ (Diagram.box b).inside = [⟨[], b, []⟩] :=
  ⟨rfl, rfl, fun h => ⟨Diagram.dom_comp h, Diagram.inside_comp h⟩,
    rfl, Diagram.inside_whiskerLeft X f, rfl, Diagram.inside_whiskerRight f X, rfl,
    Diagram.inside_box b⟩

/-! ## Theorems -/

/-- Diagram(S) is a strict premonoidal category, with these operations.
Rules out: whiskering that drops the wires of a layer, so that `Z ⋊ f` and
`f` end on different objects. -/
theorem premonoidal : let C := Diagram.premonoidal S
    C.Ob = List S.Ob ∧ C.Hom = Diagram S ∧ C.unit = ([] : List S.Ob)
    ∧ C.tensor = (List.append : List S.Ob → _) ∧ C.dom = (Diagram.dom : Diagram S → _)
    ∧ C.cod = (Diagram.cod : Diagram S → _) ∧ C.id = (Diagram.id : _ → Diagram S)
    ∧ C.comp = (Diagram.comp : Diagram S → _)
    ∧ C.whiskerLeft = (Diagram.whiskerLeft : _ → Diagram S → _)
    ∧ C.whiskerRight = (Diagram.whiskerRight : Diagram S → _) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The tensor of diagrams is `f ⋉ dom g` then `cod f ⋊ g`, as `Diagram.tensor`.
Rules out: a tensor that does the second diagram first. -/
theorem tensor_def (f g : Diagram S) : f.tensor g
    = (f.whiskerRight g.dom).comp (Diagram.whiskerLeft f.cod g) := rfl

/-- Interchange fails for boxes: the two orders of `f ⊗ g` are equal only
when `f` and `g` are one and the same scalar.
Rules out: a model that quotients diagrams by interchange. -/
theorem not_monoidal (f g : S.Box) :
    let (f', g') := (Diagram.box f, Diagram.box g)
    (f'.whiskerRight (S.dom g)).comp (Diagram.whiskerLeft (S.cod f) g')
      = (Diagram.whiskerLeft (S.dom f) g').comp (f'.whiskerRight (S.cod g))
    ↔ f = g ∧ S.dom f = [] ∧ S.cod f = [] := Diagram.interchange_iff f g

/-- Diagram(S) is free: objects of `C` for the generating objects, and for
each box a morphism between the products of its domain and codomain, extend
to a strict premonoidal functor.
Rules out: a functor that whiskers the image of a box on the wrong side. -/
theorem lift (C : StrictPremonoidal) (ob : S.Ob → C.Ob) (ar : S.Box → C.Hom)
    (dom : ∀ b, C.dom (ar b) = C.prod ((S.dom b).map ob))
    (cod : ∀ b, C.cod (ar b) = C.prod ((S.cod b).map ob)) :
    ∃ F : Functor (Diagram.premonoidal S) C,
      (∀ x, F.ob [x] = ob x) ∧ ∀ b, F.map (Diagram.box b) = ar b :=
  ⟨Lift.functor C ob ar dom cod, Lift.obs_singleton C ob, Lift.map_box C ob ar cod⟩

/-- The extension is unique: strict premonoidal functors from Diagram(S)
that agree on the generating objects and on the boxes are equal.
Rules out: a diagram that is not a composite of whiskered boxes. -/
theorem lift_unique (C : StrictPremonoidal) (F G : Functor (Diagram.premonoidal S) C)
    (ob : ∀ x, F.ob [x] = G.ob [x])
    (ar : ∀ b, F.map (Diagram.box b) = G.map (Diagram.box b)) : F = G :=
  Functor.unique F G ob ar

end DisCoLean.Statements.Monoidal

/-! ## The terms of `discopy.monoidal`

The model of `discopy.monoidal.TermBase` is its planar linear kappa calculus on
boxes of one output, for terms with no stack: `Open S Γ b` is `Γ ⊢ e : b`,
nameless, a variable being where it stands in `Γ`. -/

namespace DisCoLean.Statements.Monoidal.Term
open _root_.DisCoLean.Monoidal.Term _root_.DisCoLean.Monoidal.Staircase
open _root_.DisCoLean.Monoidal (StrictPremonoidal)
open _root_.DisCoLean.Monoidal.Staircase (Signature)

variable {S : _root_.DisCoLean.Monoidal.Term.Signature} [DecidableEq S.Ob]

/-! ## Definitions: planar linear terms -/

/-- A variable is an identity, a call evaluates its arguments, the last one
first, then its box, and `let x = e in body` evaluates `e` where `x` stands,
between the wires of `Γ₁` and `Γ₂`, then the body. -/
theorem eval_def (x : S.Ob) (f : S.Box) (args : Args S Γ (S.dom f))
    (e : Open S Δ a) (body : Open S (Γ₁ ++ [a] ++ Γ₂) b)
    (e' : Open S Γ a) (rest : Args S Γ' Δ) :
    (Open.var x).eval = Diagram.id [x]
    ∧ (Open.call f args).eval = args.eval.comp (Diagram.box (S := S.diagrams) f)
    ∧ (Open.letIn (Γ₁ := Γ₁) (Γ₂ := Γ₂) e body).eval
      = (Diagram.whiskerLeft Γ₁ (e.eval.whiskerRight Γ₂)).comp body.eval
    ∧ (Args.nil : Args S [] []).eval = Diagram.id []
    ∧ (Args.cons e' rest).eval
      = (Diagram.whiskerLeft Γ rest.eval).comp (e'.eval.whiskerRight Δ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Theorems -/

/-- A term `Γ ⊢ e : b` evaluates to a diagram from `Γ` to `b`.
Rules out: a `let` that puts the context of its expression right of the
context of its body. -/
theorem boundary (e : Open S Γ b) : e.eval.dom = Γ ∧ e.eval.cod = [b] := e.boundary

/-- `eta`, for a constant: a box applied to a variable for each of its inputs
evaluates to the box.
Rules out: arguments evaluated with their contexts in the reverse order. -/
theorem eta (f : S.Box) :
    (Open.call f (vars (S := S) (S.dom f))).eval = Diagram.box (S := S.diagrams) f :=
  eval_call_vars f

/-- `reading`: a diagram with one output reads as a term that evaluates back
to it, box for box.
Rules out: a reading that binds the outputs of a box at the wrong offset. -/
theorem reading (d : Diagram S.diagrams) (h : d.cod = [b]) : (toTerm d h).eval = d :=
  eval_toTerm d h

end DisCoLean.Statements.Monoidal.Term

/-!
# What is proved of the categories compiled from `discopy.abc`

`ABC.lean` and the files of `ABC/` are generated by `python -m discopy.lean`
from the classes of `discopy.abc`, and `test/lean.py` checks they are up to
date. The theorems here are about them: a compiled category is a category of
Mathlib, and Diagram(S) is an `ABC.PremonoidalCategory` on the nose.
`Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Monoidal.Coherence

open _root_.DisCoLean.Monoidal.Staircase DisCoLean
open _root_.DisCoLean.Monoidal (StrictPremonoidal)
open _root_.DisCoLean.Monoidal.Staircase (Signature)
open CategoryTheory.Extrinsic (Hom Cat)

/-- A compiled category is a category of Mathlib, whose morphisms from `A`
to `B` are the arrows typed so, equal exactly when the arrows are related.
Rules out: a compiled `cut` whose typing does not let `comp` land in the
hom-set it should, and a category whose morphisms forget the relation. -/
theorem toMathlib_hom {C0 : Type u} {C1 : Type v} [ABC.Category C0 C1] {A B : C0}
    (f g : Hom C1 A B) : Cat.homMk f = Cat.homMk g ↔ f ≈ g :=
  Cat.homMk_eq_iff

/-- A strict premonoidal category is an `ABC.PremonoidalCategory` with `=`
as its relation, i.e. it has the laws of `abc.MonoidalCategory` but the
bifunctoriality `monoidal.Diagram` declares broken, the tensor of morphisms
being `f ⋉ dom g` then `cod f ⋊ g`.
Rules out: a structure whose tensor is not the one of the staircases, or
whose relation is coarser than equality. -/
theorem monoidal (C : StrictPremonoidal) :
    (∀ {A B D E : Hom C.Ob () ()} (f : @Hom C.Hom _ C.toABC.toExtrinsicQuiver A.val B.val)
      (g : @Hom C.Hom _ C.toABC.toExtrinsicQuiver D.val E.val),
      (C.toABC.tensor f g).val = C.tensorHom f.val g.val)
    ∧ ∀ f g : C.Hom, C.toABC.r f g ↔ f = g :=
  ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- Staircases are an `ABC.PremonoidalCategory` on the nose, not a
`MonoidalCategory`: bifunctoriality holds of diagrams up to interchange
(`laws`).
Rules out: a compiled theory that keeps the bifunctoriality the Python
declares broken, which `DisCoLean.Statements.Monoidal.not_monoidal` refutes. -/
theorem diagram (S : Signature) [DecidableEq S.Ob] (f g : (Diagram.premonoidal S).Hom) :
    (Diagram.monoidal S).r f g ↔ f = g := Iff.rfl

end DisCoLean.Statements.Monoidal.Coherence

/-!
# The free monoidal category and its functors

`Monoidal.Free` is the free monoidal category as theory: the terms of the
rules of `abc.MonoidalCategory` up to its axioms. The data structure
`Monoidal.Diagram` is `discopy.monoidal.Diagram`, an arrow of layers, and
coherence relates the two: up to interchange, diagrams are the free monoidal
category.
-/

namespace DisCoLean.Statements.Monoidal.Free
open _root_.DisCoLean.Monoidal CategoryTheory Extrinsic

variable {S : _root_.DisCoLean.Monoidal.Signature}

/-! `monoidal` has no axiom beyond those of `abc.MonoidalCategory`. -/
attribute [local instance] Free.Axioms.none

/-- The typing of terms is decided by a checker.
Rules out: a composite typed when its two terms do not meet. -/
theorem typing_decidable [DecidableEq S.Ob] (t : Free S) (A B : Ty S) :
    t.Typing A B ↔ t.check = true ∧ t.dom = A ∧ t.cod = B := Free.typing_iff

/-- Terms related by the axioms have the same types.
Rules out: an axiom relating terms of different boundaries, e.g. unitality
stated with the identity of the wrong object. -/
theorem rel_typing {t u : Free S} (h : Free.Rel t u) (A B : Ty S) :
    t.Typing A B ↔ u.Typing A B := h.typing_iff

/-- The free monoidal category is a monoidal category of Mathlib.
Rules out: a relation that misses an axiom, e.g. bifunctoriality. -/
@[reducible] def monoidalCategory : MonoidalCategory (Extrinsic.Cat (Free S)) := inferInstance

/-- A functor of DisCoPy, a morphism of monoids on the types and an arrow for
each box, extends to the free monoidal category and preserves the tensor.
Rules out: a functor that is not well defined on terms up to the axioms. -/
theorem lift {Ob' Ar' : Type} [Monoid Ob'] [ExtrinsicMonoidalCategory Ob' Ar']
    (F : Functor S Ar') :
    ∃ G : ExtrinsicFunctor (Free S) Ar', (∀ X, G.obj X = F.ob X) ∧
      (∀ b, (G.map ⟨.box b, .box b⟩).val = (F.ar b).val) ∧
      ∀ {A B C D : Ty S} (f : Hom (Free S) A B) (g : Hom (Free S) C D),
        (G.map (ExtrinsicMonoidalCategory.tensor f g)).val =
          (ExtrinsicMonoidalCategory.tensor (G.map f) (G.map g)).val :=
  ⟨F.toExtrinsicFunctor F.sound_none, fun _ => rfl,
    fun b => congrArg Subtype.val (Functor.map_box b),
    fun f g => congrArg Subtype.val (Functor.map_tensor f g)⟩

/-- The interchange law, as `monoidal.InterchangeEquation` states it on two
layers: their tensor is the left one then the right one, and the right one
then the left one.
Rules out: an interchange that forgets to whisker a layer by the boundary of
the other. -/
theorem interchange_def [DecidableEq S.Ob] (l m : Layer S (Ty S)) :
    Layer.Interchange [l.tensor m] [l.whisker 1 m.dom, m.whisker l.cod 1] ∧
      Layer.Interchange [l.tensor m] [m.whisker l.dom 1, l.whisker 1 m.cod] :=
  ⟨.left l m, .right l m⟩

/-- The tensor of typed diagrams is associative on the nose.
Rules out: a whiskering that does not normalise its layers. -/
theorem tensor_assoc [DecidableEq S.Ob] {f g h : Diagram S (Ty S)} {A B C D E F : Ty S}
    (hf : Cat.Arrow.Typing f A B) (hg : Cat.Arrow.Typing g C D) (hh : Cat.Arrow.Typing h E F) :
    (f.tensor g).tensor h = f.tensor (g.tensor h) :=
  Diagram.tensor_assoc hf hg hh

/-- Bifunctoriality: up to interchange, the tensor of two composites is the
composite of the tensors.
Rules out: a relation on diagrams that misses the interchange of two boxes
side by side. -/
theorem tensor_comp [DecidableEq S.Ob] {A B C A' B' C' : Ty S}
    (f : Hom (Diagram S (Ty S)) A B) (g : Hom (Diagram S (Ty S)) B C)
    (h : Hom (Diagram S (Ty S)) A' B') (k : Hom (Diagram S (Ty S)) B' C') :
    Cat.Arrow.Rel
      (ExtrinsicMonoidalCategory.tensor (ExtrinsicCategory.comp f g)
        (ExtrinsicCategory.comp h k)).val
      (ExtrinsicCategory.comp (ExtrinsicMonoidalCategory.tensor f h)
        (ExtrinsicMonoidalCategory.tensor g k)).val :=
  ExtrinsicMonoidalCategory.tensor_comp f g h k

/-- **Coherence of `discopy.monoidal`**: evaluating a term as a diagram is an
equivalence of categories, from the free monoidal category to diagrams up to
interchange, i.e. full, faithful and essentially surjective.
Rules out: a diagram that is not the composite of its layers, a layer that is
not the tensor of its components, and two terms with the same diagram up to
interchange that the axioms of a monoidal category do not relate. -/
theorem free (S : _root_.DisCoLean.Monoidal.Signature) [DecidableEq S.Ob] :
    (eval S).toFunctor.IsEquivalence :=
  _root_.DisCoLean.Monoidal.free S

/-- **Strictification**: the terms of the free monoidal category on types,
where the tensor is strictly associative and unital, are equivalent to the
free monoidal category of Mathlib on the signature, whose objects are formal.
Rules out: a formal morphism that is no term up to associators and unitors,
and two unrelated terms with the same formal morphism. -/
theorem strictification (S : _root_.DisCoLean.Monoidal.Signature) [DecidableEq S.Ob] :
    (Formal.ofFree S).IsEquivalence :=
  Formal.strictification S

/-- **Coherence of `discopy.monoidal`, against formal objects**: the free
monoidal category of Mathlib on a signature is equivalent to its diagrams up
to interchange, by the functor of its universal property that sends a box to
itself.
Rules out: a bracketing of a type with no diagram, and two formal morphisms
with the same diagram up to interchange that the axioms of a monoidal
category do not relate. -/
theorem coherence (S : _root_.DisCoLean.Monoidal.Signature) [DecidableEq S.Ob] :
    (Formal.eval S).IsEquivalence :=
  Formal.coherence S

end DisCoLean.Statements.Monoidal.Free
