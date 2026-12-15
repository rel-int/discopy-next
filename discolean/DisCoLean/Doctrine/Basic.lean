import DisCoLean.Doctrine.Theory
import DisCoLean.Mathlib.CategoryTheory.Extrinsic.Checker

/-!
# Doctrines: what a module of DisCoPy proves

A module of DisCoPy, e.g. `discopy.monoidal`, implements the free categories
of one kind, e.g. the free monoidal categories, one for each signature. A
`Doctrine σ T` is what DisCoLean proves of it, the same for every module: a
class on the type `σ` of its signatures, with `T` the `Theory` of its kind,
whose fields are families over signatures.

What is proved is split into stages, each a class of its own on the ones
before it, so that what a stage admits, a `sorry` in its instance, taints only
the theorems that use that stage:

| Stage | Holds |
| --- | --- |
| `Doctrine` | the theory: types, terms, their typing, the relation, the universal property |
| `Doctrine.Diagrams` | the data structure of Python: layers, steps, diagrams up to the steps |
| `Doctrine.Coherent` | evaluation of terms as diagrams is an equivalence of categories |
| `Doctrine.Formal` | the free category of Mathlib is equivalent to diagrams |
| `Doctrine.Normalising` | the normal form of diagrams, sound and complete |
| `Doctrine.Plumbed` | Python's plumbing, glued to diagrams whose plumbing is boxes |
| `Doctrine.Rewriting` | Python's rewrites, sound and complete for the relation |
| `Doctrine.Terms` | Python's terms, equivalent to diagrams with one output |

`Doctrine.Complete` asks for all of them, and `Represents` and `Decides` are
the representations and the decision procedures a module may have any number
of. A field is an obligation, what a module has to prove; what follows from
the fields is a theorem, proved once for every module.

This file holds the first stage.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- The signatures of a module of DisCoPy: each one has wires and boxes. -/
class Signature (σ : Type 1) where
  /-- The wires of a signature, `cat.Ob`. -/
  Ob : σ → Type
  /-- The boxes of a signature, `cat.Box`. -/
  Box : σ → Type

/-- A signature whose wires and boxes have decidable equality, as the objects
and the boxes of Python are hashable: what the programs of a module need. -/
class Signature.Hashable {σ : Type 1} [Signature σ] (S : σ) where
  decEqOb : DecidableEq (Signature.Ob S)
  decEqBox : DecidableEq (Signature.Box S)

/-- Any signature is hashable, classically: for a statement whose data
structure does not compare wires or boxes, e.g. the arrows of `cat`. -/
noncomputable def Signature.Hashable.classical {σ : Type 1} [Signature σ] (S : σ) :
    Signature.Hashable S :=
  ⟨Classical.decEq _, Classical.decEq _⟩

instance Signature.Hashable.instDecEqOb {σ : Type 1} [Signature σ] (S : σ) [Signature.Hashable S] :
    DecidableEq (Signature.Ob S) :=
  Signature.Hashable.decEqOb

instance Signature.Hashable.instDecEqBox {σ : Type 1} [Signature σ] (S : σ) [Signature.Hashable S] :
    DecidableEq (Signature.Box S) :=
  Signature.Hashable.decEqBox

end DisCoLean.Doctrine

namespace DisCoLean

open CategoryTheory Extrinsic Doctrine

/-- **The theory of a module of DisCoPy.** For each signature `S`, its types
with the structure of the objects of `T`, the terms of the free category,
their typing checked by a program, and the relation of its axioms, so that
the terms are a category of `T`; and the universal property: a model of the
signature in any category of `T` that respects the axioms is a functor of
`T` from the terms.

The fields that compute take `Signature.Hashable S`, as Python's objects and
boxes are hashable. -/
class Doctrine (σ : Type 1) [Signature σ] (T : outParam Theory) where
  /-- The types, `Ty`. -/
  Ty : σ → Type
  /-- The structure of the types, e.g. the monoid of `Ty` under `@`. -/
  obj (S : σ) : T.Obj (Ty S)
  /-- The domain of a box. -/
  dom {S : σ} : Signature.Box S → Ty S
  /-- The codomain of a box. -/
  cod {S : σ} : Signature.Box S → Ty S
  /-- The terms of the free category, with a constructor for each rule. -/
  Free : σ → Type
  /-- The terms are a category up to the axioms, with their typing: by
  construction. -/
  freeCategory (S : σ) : ExtrinsicCategory (Ty S) (Free S)
  /-- The terms are a category of `T` up to the axioms: by construction. -/
  free (S : σ) : T.Struct (obj S) (Free S)
  /-- A program that checks the typing of terms, sound and complete. -/
  freeChecker (S : σ) [Signature.Hashable S] : Checker (Free S)
  /-- A box, as a typed term. -/
  box {S : σ} (b : Signature.Box S) : Hom (Free S) (dom b) (cod b)
  /-- The models of a signature in a category of `T`, e.g. `monoidal.Functor`:
  where its wires and its generators go. -/
  Model (S : σ) {Ob' Ar' : Type} {o : T.Obj Ob'} [ExtrinsicCategory Ob' Ar']
    (s : T.Struct o Ar') : Type
  /-- A model respects the axioms of the module. -/
  Sound {S : σ} {Ob' Ar' : Type} {o : T.Obj Ob'} [ExtrinsicCategory Ob' Ar']
    {s : T.Struct o Ar'} : Model S s → Prop
  /-- **The universal property**: a model that respects the axioms is a
  functor of `T` from the terms, `Functor.__call__`. -/
  interpret {S : σ} {Ob' Ar' : Type} {o : T.Obj Ob'} [ExtrinsicCategory Ob' Ar']
    {s : T.Struct o Ar'} (F : Model S s) : Sound F → T.Functor (free S) s
  /-- The model on the types of the signature itself, a typed arrow for each
  box: `Functor(ob=lambda x: x, ar=...)`. -/
  boxes {S : σ} {Ar' : Type} [ExtrinsicCategory (Ty S) Ar'] (s : T.Struct (obj S) Ar')
    (ar : ∀ b : Signature.Box S, Hom Ar' (dom b) (cod b)) : Model S s
  /-- Its functor is the identity on types. -/
  interpret_obj {S : σ} {Ar' : Type} [ExtrinsicCategory (Ty S) Ar'] {s : T.Struct (obj S) Ar'}
    {ar : ∀ b : Signature.Box S, Hom Ar' (dom b) (cod b)} (h : Sound (boxes s ar)) (A : Ty S) :
    (interpret (boxes s ar) h).toExtrinsicFunctor.obj A = A
  /-- Its functor sends a box to its arrow. -/
  interpret_box {S : σ} {Ar' : Type} [ExtrinsicCategory (Ty S) Ar'] {s : T.Struct (obj S) Ar'}
    {ar : ∀ b : Signature.Box S, Hom Ar' (dom b) (cod b)} (h : Sound (boxes s ar))
    (b : Signature.Box S) : (interpret (boxes s ar) h).toExtrinsicFunctor.map (box b) ≍ ar b

namespace Doctrine

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] {S : σ}

  instance instFreeCategory (S : σ) : ExtrinsicCategory (Ty S) (Free S) := freeCategory S

  instance instFreeChecker (S : σ) [Signature.Hashable S] : Checker (Free S) :=
    freeChecker S

  /-- The typed terms from `A` to `B`. -/
  abbrev Free.Hom (S : σ) (A B : Ty S) : Type := Extrinsic.Hom (Free S) A B

  /-- The terms are an instance of the class of `discopy.abc` of the module. -/
  def freeABC (S : σ) : T.ABC (free S) := T.toABC (free S)

  /-- The typing of terms is decidable: run the checker. -/
  instance [Signature.Hashable S] [DecidableEq (Ty S)] (t : Free S) (A B : Ty S) :
      Decidable (ExtrinsicQuiver.Typing t A B) :=
    Checker.decidableTyping t A B

end Doctrine

end DisCoLean
