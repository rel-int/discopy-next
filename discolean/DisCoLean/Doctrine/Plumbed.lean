import DisCoLean.Doctrine.Diagrams

/-!
# Python's plumbing

Python stores some generators of a level as the plumbing of its layers,
e.g. the swaps of `symmetric` as a `Permutation`, which absorbs some of its
axioms, e.g. those of the symmetric group. The diagrams of `Diagrams` have
types as plumbing, every generator a box. `expand` replaces plumbing by its
boxes and `absorb` boxes by plumbing, inverse up to the relations, so that
Python's diagrams are the diagrams of the doctrine.

Where Python's plumbing is the types, e.g. `monoidal`, `spacial` and `rigid`,
the two are the same and `Plumbed.trivial` glues them.
-/

namespace DisCoLean.Doctrine

open CategoryTheory Extrinsic

/-- **Python's plumbing**, glued to the diagrams whose plumbing is types:
Python's diagrams, a category of `T` up to the steps their plumbing does not
absorb; `expand`, the functor of `T` that replaces plumbing by boxes; and
`absorb`, its inverse up to the relations. -/
class Plumbed (σ : Type 1) [Signature σ] (T : outParam Theory) [Doctrine σ T]
    [Diagrams σ T] where
  /-- Python's diagrams, e.g. `symmetric.Diagram` with `Permutation` as plumbing. -/
  Python (S : σ) [Signature.Hashable S] : Type
  /-- Python's diagrams are a category up to their steps. -/
  pythonCategory (S : σ) [Signature.Hashable S] : ExtrinsicCategory (Doctrine.Ty S) (Python S)
  /-- Python's diagrams are a category of `T`. -/
  python (S : σ) [Signature.Hashable S] :
    @Theory.Struct T _ (Doctrine.obj S) (Python S) (pythonCategory S)
  /-- Replace plumbing by its boxes. -/
  expand (S : σ) [Signature.Hashable S] :
    @Theory.Functor T _ _ _ _ _ _ (pythonCategory S) _ (python S) (Diagrams.diagram S)
  /-- Replace boxes by plumbing, inverse to `expand` up to the relations:
  `expand` is sound, `absorb (expand g) ≈ g` and `expand (absorb g) ≈ g`. -/
  absorb (S : σ) [Signature.Hashable S] : (expand S).toExtrinsicFunctor.Inverse

namespace Plumbed

  variable {σ : Type 1} [Signature σ] {T : Theory} [Doctrine σ T] [Diagrams σ T]

  instance instPythonCategory [Plumbed σ T] (S : σ) [Signature.Hashable S] :
      ExtrinsicCategory (Doctrine.Ty S) (Python S) :=
    pythonCategory S

  /-- Python's diagrams are the free category, through the diagrams whose
  plumbing is types. -/
  theorem expand_isEquivalence [Plumbed σ T] (S : σ) [Signature.Hashable S] :
      (expand S).toExtrinsicFunctor.toFunctor.IsEquivalence :=
    (absorb S).isEquivalence

  /-- Where Python's plumbing is the types, its diagrams are those of the
  doctrine, glued by the identity. -/
  @[reducible] def trivial : Plumbed σ T where
    Python S _ := Diagrams.Diagram S
    pythonCategory _ _ := inferInstance
    python S _ := Diagrams.diagram S
    expand S _ := Theory.Functor.id T (Diagrams.diagram S)
    absorb _ _ :=
      { quote := _root_.id
        quote_congr := _root_.id
        quote_map := fun _ => Setoid.refl _
        map_quote := fun _ => Setoid.refl _
        obj_surjective := fun A => ⟨A, rfl⟩ }

end Plumbed

end DisCoLean.Doctrine
