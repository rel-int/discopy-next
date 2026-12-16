# discolean

`discolean` is the Lake package of DisCoPy's Lean, built on
[Mathlib](https://github.com/leanprover-community/mathlib4): its library
`DisCoLean` holds the categories of [`discopy.abc`](../discopy/abc.py)
compiled to Lean, the proof that diagrams are the arrows of the free category
with each structure, one module of DisCoPy at a time, and the models of the
algorithms of [`discopy/egraph.py`](../discopy/egraph.py), linked to the Python
by a differential test, and the terms of `cat` and `monoidal`.

## Layout

The files mirror the modules of `discopy/`: `discopy/X.py` is
`DisCoLean/X.lean`, or the directory `DisCoLean/X/` with `DisCoLean/X.lean`
importing its parts, each named after the class it models, and the namespace
is the path, e.g. `DisCoLean.Monoidal.Diagram` in
`DisCoLean/Monoidal/Diagram.lean`. `Statements/X.lean` restates what is proved
of `X`, `Statements.lean` imports them all and `Audit.lean` checks them.
`ABC.lean` and `ABC/` (generated, but `ABC/Objects.lean`), `Mathlib.lean`,
`Doctrine.lean` and `Doctrine/`, and `Oracle.lean` have no Python module.

Names are DisCoPy's, whatever Lean's conventions, e.g. `to_staircases`,
`normal_form`, `boxes_and_offsets`, `decode_layer` and `is_boundary_connected`,
and the body of a namespace named after a class or a data structure is
indented. A name ending in `?` returns `none` where Python raises. The
exceptions are what Lean cannot write: `comp` for `then`, a keyword;
`X * Y` and `1` for the tensor and the unit of types, the product of the
free monoid; and the names of `DisCoLean/Mathlib/`, written for Mathlib.
`whisker X f Y` is `f.whisker(left=X, right=Y)`, the whiskering of
`abc.Precategory`, with `whisker_left` and `whisker_right` its rules on one
side. Proof helpers with no Python counterpart keep Lean's names.

## The architecture of a level

DisCoLean keeps theory and implementation apart, and relates them by a
coherence theorem at each level of the hierarchy.

The theory is
[`DisCoLean/Mathlib/CategoryTheory/Extrinsic/`](DisCoLean/Mathlib/CategoryTheory/Extrinsic/),
independent of DisCoPy, written for Mathlib and proved with no `sorry`:

- an `ExtrinsicQuiver` is raw arrows with a typing judgement `Typing f A B`,
  and `Extrinsic.Hom Ar A B` is the subtype it types, e.g. the diagrams from
  `A` to `B`;
- a `Checker` computes the judgement, which is then decidable and functional;
- an `ExtrinsicCategory` has identities and composition of typed arrows, with
  the laws of a category up to a chosen `Setoid` of raw arrows, and an
  `ExtrinsicMonoidalCategory` a tensor over a monoid of objects. The relation
  is the one a program computes, on raw arrows, and `Hom Ar A B` has the
  setoid of a subtype, `f ≈ g ↔ f.val ≈ g.val` by `Iff.rfl`: a law between
  arrows of the same boundary is stated on `Hom`s, and a strict law, which
  changes the boundary by an equality of objects, on raw arrows;
- `Rel.hom_induction` is the induction on a relation between typed arrows,
  for `Cat.Arrow.Rel`, `Cat.Free.Rel` and `Monoidal.Free.Rel`: related arrows
  have the same types (`Rel.typing_iff`), so every case is stated on `Hom`s
  and a proof by induction carries no typing;
- `Free.Hom.induction` is the induction on a typed term, a case for each rule,
  and `Functor.map` is `Functor.__call__` on a typed term, with `map_id`,
  `map_box`, `map_comp` and `map_tensor`: the recursion `Functor.apply` on raw
  terms is stated nowhere else;
- `Cat.Arrow.Hom`, `Layer.Hom` and `Diagram.Hom` are the typed arrows, layers
  and diagrams, with their operations (`comp`, `cons`, `whisker`, `tensor`)
  and `Cat.Arrow.Hom.induction`, the identity and a typed box then a typed
  arrow. A lemma takes no typing beside a raw arrow: what mentions `Typing` is
  the judgement itself, i.e. its definition, its inversion lemmas, its
  checker, the constructors of a relation on raw arrows and the proof that an
  operation keeps it, which is the property of the `Hom` it returns;
- `Extrinsic.Cat Ar` is the `Category` of Mathlib that the raw arrows present,
  a `MonoidalCategory` when they tensor: the one place a quotient appears;
- an `ExtrinsicFunctor` presents a functor, and one with an `Inverse` up to
  the relations an equivalence of categories, which is how coherence is
  stated: full, faithful and essentially surjective;
- `Normalising` is a normal form on raw arrows whose laws are stated on
  `Hom`s, and which decides the relation where it is complete.

The implementation is Python's data, raw and with no quotient: an arrow is a
list of boxes with a domain and a codomain, and what `__init__` checks is an
inductive judgement with a checker proved sound and complete.

A level `X` is the directory `DisCoLean/X/`, with the same files at every
level:

| File | What it holds |
| --- | --- |
| `Signature.lean` | the generators, as Python's `Ob` and `Box` |
| `Free.lean` | the free `X`-category as theory: a constructor for each `@rule` of `abc.XCategory`, its typing, and a relation with a constructor for each `@axiom`; it has the laws by construction |
| `Functor.lean` | Python's `Functor`, and its universal property: it extends to `Free`, by induction on the relation |
| `Arrow.lean`, or `Plumbing.lean`, `Layer.lean` and `Diagram.lean` | Python's data structure and its typing judgement |
| `Congruence.lean` | the local steps the level compares up to, and its laws up to them |
| `Coherence.lean` | `eval` and its inverse `quote`, so that `Free S ≌ Arrow S` |
| `Encoding.lean`, `Normalisation.lean` | the programs that compare, and that they compute the relation |

Levels share their code as the Python classes do. `Cat.Arrow` is generic in
its boxes, any raw arrows with a typing judgement, so that a monoidal diagram
is an arrow of layers and inherits the identity, the composition, the
judgement, its checker and the laws of a category
(`Cat.Arrow.category`), whatever the steps of the level. `Monoidal.Layer` and
`Monoidal.Diagram` are generic in the plumbing of a level, a monoid over the
monoid of types: the types themselves for `monoidal`. A level below gives its
plumbing and the steps its plumbing does not absorb, the interchange law among
them (`Monoidal.Congruence`), and inherits the laws of a monoidal category.
A level also gives the axioms it adds to those of `abc.MonoidalCategory`
(`Monoidal.Free.Axioms`), and inherits the free category, the universal
property and, where its plumbing is its types, the coherence theorem.

A signature may also have bubbles, `monoidal.Bubble`, none by default: boxes
of second order, each sending an arrow from `argDom b` to `argCod b` to one
from `bubbleDom b` to `bubbleCod b`, e.g. `Curry` of `closed`. A term has the
rule `bubble`, a functor sends a bubble to a map on arrows that respects their
relation (`Functor.BubbleCongr`), as Python's sends it to `cod.bubble`, a layer
holds a bubble around the layers of its arg (`Layer.Box.bubble`), and a step
inside a bubble is a step (`Layer.Step.bubble`, `Layer.PythonStep.bubble`):
coherence and `Interchange.rel_iff_python` hold with bubbles, by induction on
the steps nested in them.

### The doctrine of a module

What every module of DisCoPy proves is one hierarchy of classes in
[`DisCoLean/Doctrine/`](DisCoLean/Doctrine/), each a stage that extends
those before it, all indexed by the type `σ` of the module's signatures:

| Stage | What it holds |
| --- | --- |
| `Theory` | the class of `discopy.abc` the module's categories belong to, e.g. `Theory.monoidal`: the structure of the objects, what a category of it adds as a mixin over an `ExtrinsicCategory`, what a functor preserves |
| `Doctrine` | the types, the free category as terms, its checker, and the universal property: a model that respects the axioms is a functor |
| `Diagrams` | Python's layers, their checker and steps, and the diagrams, `Cat.Arrow` of layers up to `Cat.Arrow.Rel` |
| `Coherent` | `eval` and its inverse up to the relations: the diagrams are the free category |
| `Formal` | the free category of Mathlib, equivalent to the diagrams |
| `Normalising` | `Diagram.normal_form`, sound and complete where it normalises |
| `Plumbed` | Python's plumbing, e.g. `Permutation`, and `expand` with `absorb` its inverse |
| `Rewriting` | Python's step classes, which generate the relation, and `Diagram.normalization`; `rewrite.Rewrite` is `Cat.Rewrite` for every module, sound and complete for `Cat.Arrow.Rel`, the equivalence one step in context generates |
| `Terms` | `TermBase`, its typing, `eval`, `to_term`, the normal forms and Python's axioms: terms are the diagrams with one output |

`Complete` holds when a module has them all; `Represents` and `Decides` are
the other representations of its free category, e.g. the staircases, and the
procedures that decide its relation, e.g. `InterchangeEquation`, as many as it
has. `Statements/Doctrine.lean` states once the theorems every module then
has, and `DisCoLean/X.lean` gives the instances of `X`, one per stage, named
after it, e.g. `Braided.coherent`. A stage not proved yet is admitted by a
`sorry` in its instance or in a named definition it uses; `Audit.lean` prints
the table of which stages each module proves, and fails when a stage is
missing, admitted without being listed there, or proved while still listed.
The levels from `monoidal` on are a `Monoidal.Level`, a monoidal signature and
axioms, and [`DisCoLean/Monoidal/Doctrine.lean`](DisCoLean/Monoidal/Doctrine.lean)
builds their first stages once.

The modules are those of [`DisCoLean/Lattice.lean`](DisCoLean/Lattice.lean),
generated by `discopy.lean` from Python: each module of `discopy` with a free
category, its `Arrow` or `Diagram`, with its parents, the modules of its
bases, the applications left out; `test/lean.py` fails until it is
regenerated, and `Audit.lean` until each module has a doctrine.
`closed.monoidal` is a level with bubbles: its wires have their
exponentials (`Closed.Monoidal.Wire`), `Eval` is a box and `Curry` a bubble,
and it has no axiom, as Python's free closed diagrams break the laws of
currying, so it inherits the first stages of `monoidal`. A module whose
bubble no level has yet (`Curry` over the swaps or copies of `closed`,
`Feedback` of `feedback` and `traced`, `Bang` of `linear`) is a
`Doctrine.Module` admitted as a whole, `module := sorry`, over a signature
whose wires have its type constructors, and `Audit.lean` lists it in
`wholesale`. `premonoidal` has no module in Python,
whose `monoidal` implements `abc.PremonoidalCategory` and
`abc.MonoidalCategory` at once: its doctrine,
[`DisCoLean/Premonoidal/Doctrine.lean`](DisCoLean/Premonoidal/Doctrine.lean),
is `Monoidal.Free` without the interchange law and `Monoidal.Diagram` up to
`Layer.merge` alone, coherent by the readback of every monoidal level.

### `cat`: proved

[`DisCoLean/Cat/`](DisCoLean/Cat/) has no `sorry`. `Cat.Free` has the laws of
`abc.Category` by construction, `Cat.Functor.map_congr` is the universal
property, by `Rel.hom_induction`, each axiom closed by the law of the same
name in the codomain, and `Cat.free` is the coherence theorem: `eval` is
an equivalence of categories from the free category to arrows compared on the
nose. Its three proofs are inductions on a judgement: the relation of arrows,
the typing of terms and the typing of arrows.

### `monoidal`: laws and coherence proved, normalisation owed

[`DisCoLean/Monoidal/`](DisCoLean/Monoidal/) follows the same files, and all
of them but `Normalisation.lean` have no `sorry`.

- `Monoidal.Free`, the typing of terms, its checker, that related terms have
  the same types, and the universal property `Monoidal.Functor.map_congr`.
- `Layer.lean`: `Layer.Normal` is the judgement of the words `Layer.normalise`
  returns, which keeps the boundary and the boxes and is idempotent. Two words
  are the same layer when they have the same normal form, a congruence for the
  concatenation of words (`normalise_append_congr`), and the laws of
  `Layer.whisker` and `Layer.tensor` are equations of words up to it, e.g.
  `whisker_whisker` and `whisker_tensor`.
- `Diagram.lean`: `Diagram.Hom`, the typed diagrams, whose whiskering and
  tensor are maps of typed layers. `Diagram.whisker` and `Diagram.tensor`, the
  programs on raw diagrams, agree with them on typed ones (`Hom.whisker_eq`,
  `Hom.tensor_eq`): a typed diagram keeps its layers when it is whiskered.
- `Congruence.lean`: `Diagram.category`, the laws of `abc.MonoidalCategory` up
  to the steps of a level, for any plumbing. The tensor is associative and
  unital on the nose; it is a congruence since a step whiskered is a step, by
  induction on the relation; and bifunctoriality is `rel_exchange`, a diagram
  going past a diagram beside it, by induction on each typed diagram from the
  interchange of two layers.
- `Coherence.lean`: `Monoidal.free`, evaluation is an equivalence of
  categories from the free monoidal category to diagrams up to interchange.
  Its three proofs are inductions that stay in typed terms and diagrams: on
  the relation of diagrams, an interchange read back being an instance of
  bifunctoriality (`Diagram.Hom.quote_congr`); on a typed term, reading back
  sending the composition and the tensor of diagrams to those of terms
  (`quote_eval`); and on a typed diagram, a layer read back as the tensor of
  its components evaluating to itself, a type at a time on the nose and a box
  at a time by interchange (`eval_quote`).

The plumbing of a level is a monoid over the monoid of types with one law
beyond those of a strict monoidal category: plumbing that tensors into a type
is types (`Plumbing.eq_id_of_mul_eq_id`), so that a layer keeps its boxes when
it is whiskered. Plumbing composes on matching types (`Plumbing.comp`) and
is natural in its wires (`Plumbing.Natural`): a box slides through the
plumbing under it when that plumbing carries the codomain of the box as a
block, `symmetric.Slide`. The steps of a level are closed under whiskering
(`Congruence.whisker`), which holds of the splits of a layer. Two more steps
are closed under whiskering, the merge of two layers of plumbing into their
composition (`Layer.Merge`) and the slide of a box through plumbing
(`Layer.Slide`), and hold of types on the nose; they are not among the steps
of a level yet, which needs Python's steps (`Layer.PythonStep`) to have them
too, so that `Interchange.rel_iff_python` still holds.
[`Monoidal/Gluing.lean`](DisCoLean/Monoidal/Gluing.lean) presents the
plumbing by structural generators, a `Gluing`: each evaluates to plumbing
other than a type and plumbing is written as a word of generators, e.g. a
permutation as adjacent swaps. `Gluing.absorb` sends a typed diagram whose
generators are boxes to one whose generators are plumbing, a layer at a
time, and `Gluing.expand` sends one back, a layer the tensor of its
components. That they are inverse up to the steps of each side is owed, as
is the instance of `Plumbing.Natural` for permutations.

These are owed, in `Normalisation.lean`:

- `Diagram.interchangeEquation_iff` and `Diagram.normalising`: that the orbit
  and the normal form of Python compute the relation, the latter on
  boundary-connected diagrams by Delpeuch and Vicary, Normalization for planar
  string diagrams and a quadratic equivalence algorithm, LMCS 18(1), 2022,
  Theorem 2.14 and Corollary 2.16.

The programs themselves are there and compute as Python's: `Layer.normalise`,
`whisker`, `tensor`, `encode`, `decode`, `to_staircases`, `interchange`,
`InterchangeEquation.orbit`, `normalize`, `normal_form` and
`is_boundary_connected`. `test_monoidal.py` compares them with
`discopy.monoidal` through the oracle
([`DisCoLean/Monoidal/Oracle.lean`](DisCoLean/Monoidal/Oracle.lean)), on
diagrams with several boxes per layer.

Colours are to be a second judgement, not a second data structure: a type is
a raw path of wires, and a coloured type a path the colours of its wires type,
as `cat.Arrow` checks. This is not written yet.

### The levels of boxes and axioms: free categories and coherence proved, plumbing owed

A level below `monoidal` adds generators and axioms, and both are data of the
same shape at every level, in `DisCoLean/X/`:

- `Signature.lean`: `X.Signature`, the objects and the boxes; `X.Structural`,
  the boundaries of the generators the level adds, e.g. `Braid(left, right,
  is_dagger)`; and `Signature.toMonoidal`, the monoidal signature on both. A
  class `X.Structure` on a monoidal signature says where these generators
  are, each a typed term `Free.Hom S A B`, i.e. a term with the proof that it
  goes from `A` to `B`, so that a level inherits from its parents as the
  Python classes do: `symmetric` gives a `Balanced.Structure` whose braid is
  its swap and whose twist is the identity, and inherits the axioms of
  `balanced`.
- `Free.lean`: `X.Ax`, an inductive relation on the typed terms of each
  boundary, `Free.Hom S A B → Free.Hom S A B → Prop`, with a constructor for
  each `@axiom` of `abc.XCategory` and one for those of each parent. An axiom
  relates two terms of the same type by construction: there is no proof that
  it does, and where the two sides have equal boundaries that are not the
  same expression, e.g. `1 * A` and `A * 1` for `scalar_sliding`, the
  constructor says which equality it retypes them along with `Hom.cast`. The
  morphisms an axiom is about, e.g. `Braided.braid`, `Rigid.cups` or
  `Rigid.transpose`, are typed terms too. `X.Ax` is the instance of
  `Monoidal.Free.Axioms` of the level, so that `X.Free S` is the free
  monoidal category on its generators up to its axioms.
- `Coherence.lean`: `X.free`, evaluation is an equivalence of categories from
  `X.Free S` to monoidal diagrams on the generators of the level, up to
  interchange and the axioms.

`Monoidal.free` is proved once, for any axioms: a step of the diagrams of a
level is an interchange or an axiom, evaluated and whiskered (`Layer.Step`),
and the three inductions of the coherence of `monoidal` each gain one case.
No level has a `sorry` in these files.

| Level | Wires | Generators | Axioms of its own | Plumbing in Python |
| --- | --- | --- | --- | --- |
| `Spacial` | objects | none | `scalar_sliding` | types |
| `Braided` | objects | `Braid` | `braid_then_inverse`, `inverse_then_braid`, `braid_naturality` | `BraidWord` |
| `Balanced` | objects | `Braid`, `Twist` | the twist and its dagger, `twist_naturality` | `BraidWord` |
| `Symmetric` | objects | `Swap` | those of `balanced`, on the swaps | `Permutation` |
| `Rigid` | an object and a winding number | `Cup`, `Cap` | `snake_equations` | types |
| `Pivotal` | an object, an adjoint or not | `Cup`, `Cap` | `pivotality` | `TemperleyLieb` |
| `Ribbon` | as `pivotal` | those of `pivotal` and `balanced` | `yanking` | `Tangle`, `BraidWord` |
| `Compact` | as `pivotal` | `Cup`, `Cap`, `Swap` | `reidemeister_1_cap`, `reidemeister_1_cup` | `Brauer`, `Permutation` |

Where `abc` states an axiom that defines a morphism on a type from those on
its wires, the morphism is defined by it here and the axiom holds by
construction: the hexagons define `Braided.braid`, `balanced_twist` and
`twist_unit` define `Balanced.twist`, `cups_coherence` and `caps_coherence`
define `Rigid.cups` and `Rigid.caps`, and `trace_duals` the traces of
`yanking`. Three things differ from `abc` and are not proved equivalent to it:
the snake equations are stated of the wires and not of the types, a box has
its transposes and no adjoint boxes `Box.r` and `Box.l`, and the axioms of
`permutation` are left to the plumbing.

The diagrams of these files have types as plumbing, so that a braid, a swap,
a cup or a cap is a box. They are the diagrams of Python for `spacial` and
`rigid`, whose plumbing is types. For the other six, Python stores these
generators as plumbing that absorbs some of the axioms, and this is what is
owed:

- [`Symmetric/Plumbing.lean`](DisCoLean/Symmetric/Plumbing.lean) has
  `symmetric.Permutation` with what `__init__` checks, its tensor and its
  codomain, proved to be plumbing in the sense of `Monoidal.Plumbing`, and
  `symmetric.Diagram` on it. That it is equivalent to the diagrams whose
  swaps are boxes is not stated yet: it is a `Monoidal.Gluing` of
  `Permutation` by `Swap`, not written, a transposition for each swap and a
  word of adjacent swaps for each permutation, and it needs the steps
  symmetric diagrams are compared up to. It rests on Moore's presentation of the symmetric group
  by adjacent transpositions, stated on Mathlib alone and admitted with its
  references in
  [`Mathlib/GroupTheory/Perm/Coxeter.lean`](DisCoLean/Mathlib/GroupTheory/Perm/Coxeter.lean):
  Mathlib has Coxeter systems and the matrix of type A, and not that the
  symmetric group is one.
- `BraidWord`, `TemperleyLieb`, `Tangle` and `Brauer` are not written. Each
  comes with a theorem to admit and cite when it is: that the Garside normal
  form is a complete invariant of a braid (Garside, The braid group and other
  groups, 1969; El-Rifai and Morton, Algorithms for positive braids, 1994),
  for which Mathlib has no braid group, and the coherence theorems of pivotal,
  ribbon and compact closed categories (Selinger, A survey of graphical
  languages for monoidal categories, 2010, and the references there: Joyal
  and Street 1993, Shum 1994, Kelly and Laplaza 1980).

The levels of copies and merges, `copydiscard`, `markov`, `cartesian`,
`mergenoise`, `comarkov`, `cocartesian`, `biproduct` and `frobenius`, have
the same shape: `markov` and `cartesian` add to `copydiscard` the naturality
of discarding then of copying, and `comarkov` and `cocartesian` add to
`mergenoise` that of noise then of merging. A level with several parents is
their join, as its `Diagram` is that of its bases: `biproduct` has the
generators of `copydiscard` and of `mergenoise`, a constructor of its
`Ax` for the axioms of each, and an instance of each parent's `Structure`;
`frobenius` has the cups, the caps and the swaps of `compact` and its spiders,
its copies and its merges the spiders with one leg in and one leg out.

The categories of Mathlib these levels present are monoidal ones
(`Extrinsic.Cat`): a `BraidedCategory`, a `SymmetricCategory` or a
`RigidCategory` of Mathlib on them is not given yet.

### What has not migrated

The files below are the proofs of `main`, on their own
interfaces: `Cat.Category` and `Monoidal.StrictPremonoidal`, with a raw arrow
field called `Hom`, total composition and separate boundary laws, used by the
staircases of [`DisCoLean/Premonoidal/`](DisCoLean/Premonoidal/),
the terms of `Cat/Term.lean` and `Monoidal/Term.lean`, `Feedback/` and
`CMap/`. `Premonoidal/Coherence.lean` makes staircases an
`ABC.PremonoidalCategory` with `=` as its relation, i.e. they have the laws
of `abc.MonoidalCategory` but bifunctoriality on the nose.

### The classes generated from `discopy.abc`

`python -m discopy.lean discolean/DisCoLean` writes
[`DisCoLean/ABC/`](DisCoLean/ABC/), one file per class of `discopy.abc` and
per class of rigs of `discopy.rig`, and
[`DisCoLean/ABC.lean`](DisCoLean/ABC.lean), which imports them and lists the
classes it does not compile yet, each with the reason. Regenerate them after
a change to `discopy.abc`: `test/lean.py` fails until they are. Only
definitions are generated, never proofs.

A class of `abc` is a Lean class on a type `C1` of raw arrows, typed
extrinsically by a judgement on objects `C0` (`ExtrinsicQuiver`) and compared
up to a `Setoid`, as the Python types its arrows by `dom` and `cod` and
compares them with `==`:

- a rule that concludes an operation applied to its premises types that
  operation, which takes and returns typed arrows, e.g. `cut` gives
  `comp {A B C : C0} (f : Hom C1 A B) (g : Hom C1 B C) : Hom C1 A C`;
- an axiom is a field that compares the raw arrows of its sides,
  `(comp (comp f g) h).val ≈ (comp f (comp g h)).val`, each side typed by the
  rules of its operations, and each operation has a congruence field;
- the objects of a `Precategory K C0 C1` are the arrows of a
  `Category K C0`, an object `A : Hom C0 a b` lying between two cells one
  dimension down, and are equal on the nose (`OnTheNose C0`). Whiskering
  asks for the composability the Python assumes:
  `whiskerLeft (f : Hom C1 A.val B.val) (X : Hom C0 a b)` takes `A B : Hom
  C0 b c` and goes from `comp X A` to `comp X B`, so the class covers the
  precategories of several 0-cells, e.g. the rewrites of diagrams, and not
  only those of one;
- a `PremonoidalCategory K C0 C1` is a `Precategory` whose objects are a
  `ColouredMonoid K C0`, a type lying between two colours, where the
  composite of two objects is their tensor and whiskering is the tensor
  with an identity. Where the two sides of a composition meet only up to
  the laws of that monoid, the generator casts one with `by simp`, e.g. in
  the hexagons;
- each class has a `Functor` structure: a map of objects, a functor of the
  category they form where the objects are arrows, and a map of typed
  arrows that respects the relation and preserves each operation up to it.

[`DisCoLean/ABC/Objects.lean`](DisCoLean/ABC/Objects.lean) is written by
hand: `OnTheNose`, the unit of a coloured monoid, the laws of its tensor as
`simp` lemmas, and the natural numbers as the objects of a `PRO`.
[`DisCoLean/Mathlib.lean`](DisCoLean/Mathlib.lean) makes an `ABC.Category` an
`ExtrinsicCategory`, hence a category of Mathlib, `Extrinsic.Cat C1`, and an
`ABC.MonoidalCategory` whose objects have one colour (`OneColour C0`) a
strict `MonoidalCategory` of Mathlib on it.

### Coherence against the free monoidal category of Mathlib

[`Mathlib/CategoryTheory/Monoidal/Free/Generators.lean`](DisCoLean/Mathlib/CategoryTheory/Monoidal/Free/Generators.lean)
is the free monoidal category on generating morphisms,
`FreeMonoidalCategory.On V`, written as Mathlib's `FreeMonoidalCategory` with
one more constructor: formal objects, formal morphisms quotiented by the
relations of a monoidal category, and `On.project`, the monoidal functor of
its universal property. It depends on Mathlib alone.

[`Mathlib/CategoryTheory/Quotient/Monoidal.lean`](DisCoLean/Mathlib/CategoryTheory/Quotient/Monoidal.lean)
makes the quotient of a monoidal category by a relation stable under
whiskering a monoidal category, which Mathlib does not have, and
[`Mathlib/CategoryTheory/Monoidal/Free/Strictification.lean`](DisCoLean/Mathlib/CategoryTheory/Monoidal/Free/Strictification.lean)
strictifies `On V`. A formal object has a word in the free monoid, and Mac
Lane's coherence theorem, Mathlib's `FreeMonoidalCategory.subsingleton_hom`,
gives one morphism of structure `can` between two objects with the same
word. The morphisms between the formal objects of words, with the tensor
conjugated by `can`, are a strict monoidal category on the free monoid,
`On.Strict V`, on the nose and up to any relation stable under whiskering.

[`Monoidal/Formal.lean`](DisCoLean/Monoidal/Formal.lean) makes
`monoidal.Diagram` an `ABC.MonoidalCategory` up to interchange and defines
the free category of a level in the style of Mathlib, `Formal S`: the free
monoidal category on the signature, quotiented by the axioms of the level in
any context. `Formal.coherence` is that `Formal.eval S : Formal S ⥤ Cat
(Diagram S (Ty S))`, a box going to its diagram, is an equivalence of
categories, proved for any `Free.Axioms S` on a signature with no bubble,
which Mathlib's free monoidal category has none of, hence for the levels
above `monoidal` at once, each a one-line `coherence` in its
`Coherence.lean`; the `formal` stage of `monoidal`, whose signatures may have
bubbles, is admitted. The proof factors through the strict terms:

| step | statement | how |
| --- | --- | --- |
| `Formal.lift` | a typed term is a formal morphism | `Functor.__call__` into `On.Strict` |
| `Formal.lift_congr` | related terms have the same lift | `Functor.map_congr`, each axiom a law of `On.Strict` |
| `Formal.exists_lift` | every formal morphism is a lift up to `can` | induction on the morphism |
| `Functor.formal_map_lift` | `On.project` on a lift is `Functor.__call__` | induction on the typed term |
| `Formal.strictification` | `ofFree : Cat (Free S) ⥤ Formal S` is an equivalence | full and essentially surjective by `exists_lift`, faithful since `Monoidal.free` is |
| `Formal.coherence` | `eval` is an equivalence | `ofFree ⋙ eval ≅ Monoidal.eval`, two out of three |

`Monoidal.Free` and `Monoidal.Functor` are what the proof goes through, so
they stay. What a level still owes is its presentation: here a braid, a cup
or a twist is a generator on wires and its axioms are those of
`Free.Axioms`, not yet the `BraidedCategory` of Mathlib on `Formal S`, nor
the plumbing of Python that absorbs them.


## The model of `discopy.egraph`

A pure model of `partition`, the pure `EGraph` and the `Builder`, with
theorems proved on the model. Nothing here is a proof about the Python:
the two are linked by a differential test, the model run as an oracle against
the Python on generated cases.

The model mirrors `discopy/egraph.py` as of `45f9200`. A change to the
algorithms there is followed here, or the differential test says so.

| file | what it holds |
| --- | --- |
| [`DisCoLean/ABC/`](DisCoLean/ABC/) | the categories of `discopy.abc`, one file per class, generated by `python -m discopy.lean` |
| [`DisCoLean/Mathlib.lean`](DisCoLean/Mathlib.lean) | a compiled category is an extrinsic category, hence a category of Mathlib |
| [`DisCoLean/Monoidal/Coherence.lean`](DisCoLean/Monoidal/Coherence.lean) | the legacy premonoidal model's compiled laws and the coherence of `monoidal.Diagram` |
| [`DisCoLean/Statements/Monoidal.lean`](DisCoLean/Statements/Monoidal.lean) | what is proved of the compiled categories, restated |
| [`DisCoLean/Statements/EGraph.lean`](DisCoLean/Statements/EGraph.lean) | the definitions and the main theorems of the e-graph restated |
| [`DisCoLean/EGraph/Partition.lean`](DisCoLean/EGraph/Partition.lean) | `partition` and the proof of `partition_least` |
| [`DisCoLean/EGraph/Classes.lean`](DisCoLean/EGraph/Classes.lean) | lists of classes: normal ones are equal when they relate the same spiders |
| [`DisCoLean/EGraph/Graph.lean`](DisCoLean/EGraph/Graph.lean) | the e-graph, `merge` and `add`, with the lemmas `merge_equivalence` is made of and `add_hashcons` |
| [`DisCoLean/EGraph/Rebuild.lean`](DisCoLean/EGraph/Rebuild.lean) | `rebuild`, its termination, and that it is the least congruent equivalence |
| [`DisCoLean/EGraph/History.lean`](DisCoLean/EGraph/History.lean) | operations and the fold of a history |
| [`DisCoLean/EGraph/UnionFind.lean`](DisCoLean/EGraph/UnionFind.lean) | the labels of the builder: `root` with path halving, which ends on the root and keeps every root |
| [`DisCoLean/EGraph/Builder.lean`](DisCoLean/EGraph/Builder.lean) | the `Builder`, method by method, and `build`, what it freezes into after a history |
| [`DisCoLean/EGraph/Invariant.lean`](DisCoLean/EGraph/Invariant.lean) | the invariant of the builder, stated on the root of each spider |
| [`DisCoLean/EGraph/Hashed.lean`](DisCoLean/EGraph/Hashed.lean) | entering a node in the hash-cons keeps it |
| [`DisCoLean/EGraph/Place.lean`](DisCoLean/EGraph/Place.lean) | placing a node keeps it |
| [`DisCoLean/EGraph/Link.lean`](DisCoLean/EGraph/Link.lean) | a class joining another keeps it |
| [`DisCoLean/EGraph/Union.lean`](DisCoLean/EGraph/Union.lean) | `union` keeps it, relates its two spiders and lowers what `rebuild` has left to do |
| [`DisCoLean/EGraph/Drain.lean`](DisCoLean/EGraph/Drain.lean) | `rebuild` keeps it and ends with an empty worklist |
| [`DisCoLean/EGraph/Freeze.lean`](DisCoLean/EGraph/Freeze.lean) | what a builder freezes into, where `merge` and `rebuild` are those of the e-graph |
| [`DisCoLean/EGraph/Add.lean`](DisCoLean/EGraph/Add.lean) | appending a node on new spiders keeps the invariant |
| [`DisCoLean/EGraph/Building.lean`](DisCoLean/EGraph/Building.lean) | `add` is that of the e-graph, the builder of an e-graph, and the laws `building` and `adding` |
| [`DisCoLean/Statements/Monoidal.lean`](DisCoLean/Statements/Monoidal.lean) | the same for diagrams: strict premonoidal categories, Diagram(S) and what is proved of it |
| [`DisCoLean/Monoidal/Category.lean`](DisCoLean/Monoidal/Category.lean) | strict premonoidal categories |
| [`DisCoLean/Monoidal/Diagram.lean`](DisCoLean/Monoidal/Diagram.lean) | the new plumbing-parameterised `Ty`, `Layer` and `Diagram` scaffold |
| [`DisCoLean/Monoidal/Encoding.lean`](DisCoLean/Monoidal/Encoding.lean) | `Diagram.encode` and `decode`: the boxes_and_offsets of each layer, the staircases, and `toStaircase`, the encoding of a diagram on wires |
| [`DisCoLean/Premonoidal/Diagram.lean`](DisCoLean/Premonoidal/Diagram.lean) | the encoding with one box per layer on wires: a domain and the boxes at their offsets that fit it, decoded to layers, proved strict premonoidal and not monoidal |
| [`DisCoLean/Premonoidal/Functor.lean`](DisCoLean/Premonoidal/Functor.lean) | strict premonoidal functors, the functor out of Diagram(S) and its uniqueness |
| [`DisCoLean/Premonoidal/Interchange.lean`](DisCoLean/Premonoidal/Interchange.lean) | interchangers, the diagrams one away (`Diagram.interchanges`), equality up to interchange, a congruence in which the interchange law holds |
| [`DisCoLean/Premonoidal/Oracle.lean`](DisCoLean/Premonoidal/Oracle.lean) | diagrams read and written as `Diagram.encode` does, for the oracle |
| [`DisCoLean/Monoidal/Oracle.lean`](DisCoLean/Monoidal/Oracle.lean) | `Monoidal.Diagram` with several boxes per layer, read and written as `Diagram.encode` does, and its operations for the oracle: composition, tensor, whiskering, `to_staircases`, `interchange`, `normalize`, `normal_form` and equality up to interchange |
| [`test_monoidal.py`](test_monoidal.py) | the differential test of diagrams against `monoidal.Diagram`, of staircases and of `Monoidal.Diagram` |
| [`DisCoLean/Cat/Category.lean`](DisCoLean/Cat/Category.lean) | the legacy total-composition category interface |
| [`DisCoLean/Cat/Arrow.lean`](DisCoLean/Cat/Arrow.lean) | the new unindexed arrow of composable generators, reusing the bundled ABC interface |
| [`DisCoLean/Cat/Term.lean`](DisCoLean/Cat/Term.lean) | the terms of `cat`, nameless, and the five laws of `cat.TermBase` |
| [`DisCoLean/Monoidal/Term.lean`](DisCoLean/Monoidal/Term.lean) | planar linear terms of `monoidal`, their diagrams and the reading of a diagram |
| [`DisCoLean/Statements/Cat.lean`](DisCoLean/Statements/Cat.lean) | what is proved of the terms of `cat`, restated; those of `monoidal` are in `Statements/Monoidal.lean` |
| [`DisCoLean/CMap/Runs.lean`](DisCoLean/CMap/Runs.lean) | the map of a diagram as the named wires its layers meet |
| [`DisCoLean/CMap/Sweep.lean`](DisCoLean/CMap/Sweep.lean) | `CMap.sweep` and `Diagram.decode`, and that the order a sweep returns decodes to the map |
| [`DisCoLean/CMap/Match.lean`](DisCoLean/CMap/Match.lean) | `CMap.complement`, `CMap.context`, `Match.substitute` and the soundness of the substitution |
| [`DisCoLean/Statements/CMap.lean`](DisCoLean/Statements/CMap.lean) | what is proved of planar double-pushout rewriting, restated |
| [`DisCoLean/Feedback/Category.lean`](DisCoLean/Feedback/Category.lean) | strict feedback categories: a strict monoidal category with a delay, the five laws of feedback and a sixth, the delay preserves it |
| [`DisCoLean/Feedback/Term.lean`](DisCoLean/Feedback/Term.lean) | the terms and the equations of the compact semicategory a feedback category generates |
| [`DisCoLean/Feedback/Interaction.lean`](DisCoLean/Feedback/Interaction.lean) | the geometry of delayed interaction: a term runs on the morphisms of the feedback category, equal terms the same |
| [`DisCoLean/Feedback/Full.lean`](DisCoLean/Feedback/Full.lean) | the inclusion of the feedback category is faithful and full |
| [`DisCoLean/Feedback/Functor.lean`](DisCoLean/Feedback/Functor.lean) | feedback functors, the identity and the delay among them |
| [`DisCoLean/Feedback/Compact.lean`](DisCoLean/Feedback/Compact.lean) | compact semicategories and their functors |
| [`DisCoLean/Feedback/Free.lean`](DisCoLean/Feedback/Free.lean) | the well typed terms are a compact semicategory, the free one on the feedback category |
| [`DisCoLean/Statements/Feedback.lean`](DisCoLean/Statements/Feedback.lean) | what is proved of the geometry of delayed interaction, restated |
| [`DisCoLean/ZW/Diagram.lean`](DisCoLean/ZW/Diagram.lean) | the generators and the diagrams of the qubit ZW calculus over a commutative ring |
| [`DisCoLean/ZW/Rules.lean`](DisCoLean/ZW/Rules.lean) | its rules: those of a PROP, 33 axioms with no label, 7 rules of the labels, and the congruence they generate |
| [`DisCoLean/ZW/Semantics.lean`](DisCoLean/ZW/Semantics.lean) | the matrix of a diagram, indexed by bit strings |
| [`DisCoLean/ZW/Soundness.lean`](DisCoLean/ZW/Soundness.lean) | equal diagrams have the same matrix |
| [`DisCoLean/ZW/Calculus.lean`](DisCoLean/ZW/Calculus.lean) | derived rules: `w` is cocommutative for the swap, the swap satisfies Yang-Baxter and moves through a cap |
| [`DisCoLean/ZW/NormalForm.lean`](DisCoLean/ZW/NormalForm.lean) | the normal form of a matrix, built from controlled states |
| [`DisCoLean/ZW/Universality.lean`](DisCoLean/ZW/Universality.lean) | the matrix of the normal form of a matrix is this matrix |
| [`DisCoLean/ZW/Hom.lean`](DisCoLean/ZW/Hom.lean) | the category of diagrams up to the rules, where an equation of the calculus is an equality that `rw` rewrites with ([`Attr.lean`](DisCoLean/ZW/Attr.lean) registers its simp set) |
| [`DisCoLean/ZW/Rewriting.lean`](DisCoLean/ZW/Rewriting.lean) | towards the normal form: `m` is a commutative monoid and the transpose of `w`, `w` and `c` are coassociative, `c` copies `\|0⟩` and `\|1⟩`, the negation is its own transpose |
| [`DisCoLean/ZW/Controlled.lean`](DisCoLean/ZW/Controlled.lean) | the controlled states as a predicate on morphisms, closed under a label; the normal form of the scalar one is the empty diagram |
| [`DisCoLean/Statements/ZW.lean`](DisCoLean/Statements/ZW.lean) | what is proved of the ZW calculus, restated |
| [`DisCoLean/ZW/Completeness.lean`](DisCoLean/ZW/Completeness.lean) | every diagram is a composite of layers; the calculus is complete when the states in normal form are closed under each generator at any position |
| [`DisCoLean/ZW/Symmetry.lean`](DisCoLean/ZW/Symmetry.lean) | wire counts restated (`cast`), the swap of two blocks of wires, natural in both, and the merge commutative at any arity |
| [`DisCoLean/ZW/Merge.lean`](DisCoLean/ZW/Merge.lean) | the merge is associative at any arity and splits over two blocks of wires (`merge_add`); the medial law of sums of controlled states |
| [`DisCoLean/ZW/CopyW.lean`](DisCoLean/ZW/CopyW.lean) | a copy passes through `w` (`copyW`): the bialgebra rule `nat^m_c` with two inputs bent up and one output bent down |
| [`DisCoLean/ZW/Sum.lean`](DisCoLean/ZW/Sum.lean) | the sum of two controlled states is a controlled state (`Ctrl.plus`) |
| [`DisCoLean/ZW/Natural.lean`](DisCoLean/ZW/Natural.lean) | the morphisms the merge is natural in (`MergeHom`), the swap among them; a swap of the first two wires of a controlled state |
| [`DisCoLean/ZW/Closure.lean`](DisCoLean/ZW/Closure.lean) | the states in normal form are closed under a swap and under a label at any position; a generator needs its closure on the first wires only |
| [`DisCoLean/ZW/Additive.lean`](DisCoLean/ZW/Additive.lean) | every controlled state is `Additive` on the legs of `w` (`Ctrl.additive`): `w` itself is (`pairW`), from `unx`, `nat^m_w` and `copyW` |
| [`DisCoLean/ZW/Tensor.lean`](DisCoLean/ZW/Tensor.lean) | the tensor of two controlled states is one (`Ctrl.tensor`), so the states in normal form are closed under a generator that is one of them (`closedUnder_of_St`) |
| [`DisCoLean/ZW/States.lean`](DisCoLean/ZW/States.lean) | the cup, `w₂`, `w₃` and `z₃` are states in normal form, so the states in normal form are closed under each at any position |
| [`DisCoLean/ZW/Cap.lean`](DisCoLean/ZW/Cap.lean) | the cap is a negation, `m`, a negation and the counit of `w` (`cap_eq`), each going through the first node of a state in normal form, so the states in normal form are closed under a cap at any position |
| [`DisCoLean/ZW/Cross.lean`](DisCoLean/ZW/Cross.lean) | `m` slides through a crossing (`natMX`), a crossing of two copies of a wire is a curl (`c_cross`); a crossing of the first two wires of a controlled state exchanges its middle branches and negates its last (`plus_cons_cons_cross`), so the states in normal form are closed under a crossing at any position |
| [`DisCoLean/ZW/Complete.lean`](DisCoLean/ZW/Complete.lean) | the ZW calculus is complete (`complete`): the rules prove two diagrams equal exactly when they have the same matrix (`eqv_iff`), and every diagram rewrites to the normal form of its matrix (`eqv_nf`) |
| [`DisCoLean/Interaction/Context.lean`](DisCoLean/Interaction/Context.lean) | the context semantics of Lamping's algorithm: a stack of marks for each level, what each agent pushes and pops, and the level an agent has once it crossed another |
| [`DisCoLean/Interaction/Lamping.lean`](DisCoLean/Interaction/Lamping.lean) | the execution of an active pair is invariant under annihilation and commutation, and a pair with no rule stops every token |
| [`DisCoLean/Statements/Interaction.lean`](DisCoLean/Statements/Interaction.lean) | what is proved of Lamping's algorithm, restated |
| [`DisCoLean/Karoubi.lean`](DisCoLean/Karoubi.lean) | the retracts of a reflexive object in a cartesian closed category, a full subcategory of Mathlib's Karoubi envelope, its products and exponentials |
| [`DisCoLean/Karoubi/Adjunction.lean`](DisCoLean/Karoubi/Adjunction.lean) | semicategories, the Karoubi envelope of one, and that it is right adjoint to forgetting identities |
| [`DisCoLean/Statements/Karoubi.lean`](DisCoLean/Statements/Karoubi.lean) | Scott's theorem, that the retracts are cartesian closed, and the adjunction `U ⊣ K`, restated |
| [`DisCoLean/Doctrine/`](DisCoLean/Doctrine/) | the stages of a doctrine, from `Theory` to `Complete`, and their generic theorems |
| [`DisCoLean/Monoidal/Interchange.lean`](DisCoLean/Monoidal/Interchange.lean) | Python's steps, `monoidal.Interchange` and `Layer.merge`, and that with the axioms they generate the relation of diagrams |
| [`DisCoLean/Monoidal/Doctrine.lean`](DisCoLean/Monoidal/Doctrine.lean) | `Monoidal.Level`, and the first stages of every level from `monoidal` on |
| [`DisCoLean/Premonoidal/Doctrine.lean`](DisCoLean/Premonoidal/Doctrine.lean) | the doctrine of `abc.PremonoidalCategory`: `Monoidal.Free` without the interchange law, `Monoidal.Diagram` up to `Layer.merge`, and its coherence |
| [`DisCoLean/Lattice.lean`](DisCoLean/Lattice.lean) | generated: each module of `discopy` with a free category and its parents, which `Audit.lean` reads |
| [`DisCoLean/Statements/Doctrine.lean`](DisCoLean/Statements/Doctrine.lean) | what every module with a doctrine proves, stated once |
| [`Audit.lean`](Audit.lean) | fails on `sorry`, `native_decide` or an axiom beyond `propext`, `Quot.sound`, `Classical.choice` in a theorem of `DisCoLean/Statements`, which restates the main ones; other files are not audited; then prints which stage of a doctrine each module proves or admits |
| [`Oracle.lean`](Oracle.lean) | the `oracle` executable: one JSON case per line in, the model's answer out |
| [`test_oracle.py`](test_oracle.py) | the differential test against the Python |

What is modelled, and what is not:

- `partition n pairs` is modelled by its result, the least spider related to
  each spider, not by its union-find: the model rewrites the whole list of
  classes for each pair.
- An e-graph is a list of nodes and the class of each spider: a node is a
  box, given by a number, whether it is deterministic, and its input and
  output spiders. There is no `Hypergraph`: no domain or codomain, and
  left-monogamy and acyclicity are neither modelled nor needed.
- `rebuild` runs on fuel, the sum of the classes, where the Python loops
  until nothing changes: `rebuild_congruent` shows the fuel is enough.
- `add` leaves out the `partition` of `EGraph.__init__`, which changes nothing
  on normal classes.
- The `Builder` keeps `least` and `parents` in arrays where the Python has
  dictionaries, has no `heads` or `known`, since a node carries the number of
  its box, and cuts `union` in three methods, `union`, `join` and `link`. Its
  loops, in `root` and `rebuild`, run on fuel, which `building` shows is
  enough. That law, a builder freezes into what its operations give in turn,
  is proved for a valid e-graph whose nodes read spiders that are there, and
  for the histories the Python accepts: each box added reads spiders that are
  there and has the number of outputs of its head, each merge relates spiders
  that are there.
- Spiders are natural numbers and have no type: `partition` takes any pairs,
  in the Python as in the model, and it is `EGraph.__init__` that refuses
  classes relating spiders of two types. A valid e-graph of the model has
  one number of outputs for each head, which the Python reads off the type.

## Diagrams are the morphisms of a premonoidal category

[`DisCoLean/Statements/Monoidal.lean`](DisCoLean/Statements/Monoidal.lean) models
[`monoidal.Diagram`](../discopy/monoidal.py) as `Diagram.encode` writes it, a
domain and a list of boxes with offsets, and proves that these diagrams are a
strict premonoidal category in which interchange holds for two boxes only
when they are one and the same scalar: with any other box, Diagram(S) is not
monoidal. It is the free one: generating objects and boxes sent into a strict
premonoidal category extend to exactly one strict premonoidal functor. The
model mirrors
`discopy/monoidal.py` as of `c842a24`.

- Morphisms are untyped, with `dom` and `cod`, as in the Python, so that
  `(X ⊗ Y) ⋊ f = X ⋊ (Y ⋊ f)` is an equality of morphisms with no transport
  along `(X ++ Y) ++ Z = X ++ (Y ++ Z)`. Composition is total and every law
  about it assumes its arguments composable: where the Python raises, the
  model returns its first argument and nothing is said of it.
- A functor is tested against `monoidal.Functor` into diagrams only, where
  it sends each box to a diagram; the theorem is about any codomain.
- One box per layer: a `Layer` with several boxes, which `foliation` makes
  and `encode` flattens, is not modelled.
- No colours: types are lists of wires, the free monoid, where a coloured
  `Ty` is a path and its tensor is partial.
- `Sum`, `Bubble` and the subclasses of `Diagram` are not modelled.

## Terms are diagrams

[`DisCoLean/Statements/Cat.lean`](DisCoLean/Statements/Cat.lean) models the
kappa calculus of [`cat.TermBase`](../discopy/cat.py), and the section `Term` of
[`DisCoLean/Statements/Monoidal.lean`](DisCoLean/Statements/Monoidal.lean) the
planar linear one of [`monoidal.TermBase`](../discopy/monoidal.py), as of `b66485d`. Nothing links
the model to the Python but its definitions: there is no differential test.

- Terms are nameless and indexed by their boundary: in `cat` a context has
  one variable, so that `Open S a b` is `x : a ⊢ e : b`; in `monoidal` a
  variable is where it stands in the context, `Open S Γ b` is `Γ ⊢ e : b`.
  Alpha-equivalent terms are equal and substitution captures nothing, where
  the Python names its variables (which is how `rel-int/discopy-next#704`
  showed up).
- In `cat`, the five laws of `cat.TermBase` are proved: `eta`,
  `normal_form_soundness`, `normal_form_idempotence`,
  `normal_form_completeness` and `reading`. Evaluation into any category
  factors through the free one, so beta reduction is sound under every
  functor.
- In `monoidal`, only terms with no stack and boxes with one output: a term
  evaluates into Diagram(S) of the premonoidal model, its arguments the last
  one first as the Python does, from its context to its output, eta holds for
  a box, and a diagram with one output reads as a term that evaluates back
  to it, box for box. The reading gives a `let` to every box, the last one
  included, where the Python gives none to the last. No normal form, no
  kappa with a stack or offset, no boxes of several outputs, and none of
  `symmetric` or `copydiscard`.

## The geometry of delayed interaction

[`DisCoLean/Statements/Feedback.lean`](DisCoLean/Statements/Feedback.lean)
restates what is proved: a feedback category `C` generates a compact
semicategory, the free one on it (`free_exists`, `free_unique`), and the
functor sending a morphism of `C` to itself as a positive morphism is
faithful (`inclusion_faithful`) and full (`inclusion_full`). The files of
`DisCoLean/Feedback/` import no Mathlib. The statement leaves choices open,
and these are the ones made:

- A feedback category is strict monoidal with no symmetry, its delay `∂` a
  strict monoidal functor, its feedback taking `f : X ⊗ ∂M ⟶ Y ⊗ M` to
  `X ⟶ Y` with the memory on the right, under the six laws of
  [`abc.FeedbackCategory`](../discopy/abc.py), the five of the papers and
  the delay preserves the feedback (`delay_feedback`): `StrictFeedback`.
- An object of the compact semicategory is a pair `(X⁺, X⁻)` of objects of
  `C`, read `X⁺ ⊗ X⁻`: its positive part and its negative part are kept
  apart, so that a positive object commutes with a negative one and nothing
  else commutes. A positive morphism `pos f` goes from `(dom f, I)` to
  `(cod f, I)`, a negative one `neg f` from `(I, cod f)` to `(I, dom f)`, so
  the positive category is `C` and the negative one its opposite. The tensor
  is whiskering by an object on the left.
- The half-delay from positive to negative is the identity of `C`, sending
  `pos f` to `neg f`, and the one back is the delay, sending `neg f` to
  `pos (∂f)`: both are contravariant and both composites are the delay. The
  delay is not cut in two equal halves, which `C` need not have.
- The cup goes from `x ⊗ ½x = (X, X)` to the unit for `x` positive, and the
  cap from the unit to `½x ⊗ x = (∂X, X)` for `x` negative. Sliding says a
  morphism goes around either: `neg f` then the cup of `dom f` is `pos f`
  then the cup of `cod f`, and the cap of `cod f` then `neg f` is the cap of
  `dom f` then `pos (∂f)`. Both are monoidal.
- The feedback of `f` is the loop of the cap of its memory, `f`, then the
  cup: this equation, on the positive side and on the negative one, is what
  makes the positive category and the opposite of the negative one feedback
  categories, and the inclusion preserves the feedback.
- No identity is asked on a mixed object and there is no snake equation: the
  snake of a cap and a cup goes from `X` to `∂X`. Hence a semicategory.

The proof is a geometry of interaction. A term `t : X ⟶ Y` runs on the
morphisms of `C`: it takes `ψ : P ⊗ Y⁺ ⟶ B ⊗ N ⊗ Y⁻` to
`P ⊗ X⁺ ⟶ B ⊗ N ⊗ X⁻`, a positive morphism composed before `ψ`, a negative
one after it, a cup whiskering it and a cap feeding it back. Equal terms run
the same (`interaction_sound`), each law of feedback used by one equation:
vanishing and joining by the cap of the unit and of a tensor, sliding by its
dinaturality, strength and tightening by the two loops. A positive morphism
runs the identity of its codomain to itself, hence faithful. A term followed
by a morphism of `C` with its output bent by a cup is what the term runs it
to, bent, by induction on the term, hence full.

A `CompactSemicategory` is this reading with nothing of `C` left in it: a
positive and a negative feedback category `pos` and `neg`, objects the pairs
of an object of each, morphisms compared up to `eqv`, the half-delays
`posHalf` from `pos` to `neg` and `negHalf` back, feedback functors with
either composite the delay (`half_delays_feedback`),
`cup X : (X, posHalf X) ⟶ I` for `X` positive and
`cap Y : I ⟶ (negHalf Y, Y)` for `Y` negative, and the laws the equations of
`Eqv` are instances of. The well typed terms are one, `Term.compact C`, with
`C` on both sides: that its positive and negative morphisms are
subcategories is the faithfulness above, on each side. It is the free one on
`C`: a feedback functor `F` from `C` to the positive category of a compact
semicategory `D` evaluates a term in `D`, the negative side through the
half-delay of `D`, equal terms evaluate the same (`eval_sound`), and this
evaluation is a functor of compact semicategories that is `F` on `C`
(`free_exists`), the only one up to `eqv` (`free_unique`).

- Both half-delays preserve the feedback, a law of compact semicategories
  the reading above does not say. Freeness uses that of `posHalf`: the
  evaluation relates the negative loop of `F f` to the half-delay of its
  positive loop. That of `negHalf` is why a feedback category is asked the
  sixth law: the composite of the half-delays is the delay, which then
  preserves the feedback in the positive and the negative category of every
  compact semicategory, so a feedback category whose delay does not is
  embedded in none. On the terms `negHalf` is the delay of `C`, and the law
  is that of `C`. `abc.FeedbackCategory` asks it too, and the property
  matrix checks it on every feedback category of the Python; nothing here
  says whether it follows from the five other laws.
- A composition of two terms that do not compose is the first one, picked by
  excluded middle on the equality of objects: the laws say nothing of it.
- The negative morphisms are a subcategory, the opposite of `C`
  (`inclusion_faithful_neg`), but nothing says a term between negative
  objects is a negative morphism: a term runs from its codomain, which
  cancels cups and not caps
  ([next#973](https://github.com/rel-int/discopy-next/issues/973)).
- No symmetry, so no `wait`, and no theorem links `StrictFeedback` to the
  compiled `DisCoLean.ABC.FeedbackCategory`, which states the same six laws
  and does not ask the delay to be a functor. Its feedback takes a morphism
  and a memory, or a number of wires, and reads the domain and the codomain
  off the morphism, which an untyped `StrictFeedback` cannot: the link has
  to go from the compiled structure to the strict one
  ([next#973](https://github.com/rel-int/discopy-next/issues/973)).
- The Python counterpart is `interaction.Semicompact`, over a symmetric
  feedback category: the forward leg and the backward leg a term runs to,
  with a residual and a delayed memory. No theorem says it is the compact
  semicategory of terms, nor the free one: the Python is tested, not proved.

## Lamping's rules keep the execution of an active pair

[`DisCoLean/Statements/Interaction.lean`](DisCoLean/Statements/Interaction.lean)
restates what is proved of `lamping`, the interaction system of Gonthier,
Abadi and Lévy in [`discopy/interaction.py`](../discopy/interaction.py). A
token carries a context, a stack of marks for each level. An agent pushes the
context of a token that enters one of its auxiliary ports and pops that of one
entering its principal port, where the token stops if the context cannot be
popped. The execution of an active pair, `redex`, takes a token from an
auxiliary port of one agent to an auxiliary port of the other. The files of
`DisCoLean/Interaction/` import no Mathlib.

- Two agents of the same shape and level let every token through by the port
  it entered, with the context it had (`annihilation`). The beta rule is the
  case of an abstraction and an application, which are of one shape.
- Two agents of different levels send every token the way the net of their
  copies does, each copy lifted by the other agent (`commutation`): one above
  a croissant goes a level down, one above a bracket a level up, as
  `discopy.interaction.LEVELS` says. This holds for any two shapes, erasers
  included.
- With no croissant and no bracket no level changes (`commutation_nodes`),
  which is the abstract algorithm on fans indexed by their level, as in
  elementary affine logic.
- Two agents of the same level and of different shapes stop every token
  (`stuck`): `lamping` has no rule for them, and none is needed.
- An agent pushes back what it popped (`partial_bijection`).

No `sorry` stands in for what follows: it is not stated in Lean
([next#1117](https://github.com/rel-int/discopy-next/issues/1117)).

- A context is a function from the levels to stacks, where the Python has a
  tuple with every level beyond its last empty, and an agent is a shape and a
  level: there is no net. That a rule which keeps the execution of a pair
  keeps that of any net the pair is in is the functoriality of `Execution`
  into the `Int` of partial functions, which the Python has by construction
  and the Lean does not model.
- `commuted`, the execution of the net two agents commute to, is written from
  the wiring of `discopy.interaction.commute`: pop the copy of the second
  agent, then push the copy of the first. It is a definition, not a theorem
  about a net.
- The readback of the sharing graph of a term is its beta normal form:
  neither `Net.sharing` nor `readback` is modelled, and
  `test_readback_is_the_normal_form` in `test/interaction.py` checks it on
  random terms, before and after reduction.
- No differential test links these definitions to
  `discopy.interaction.Context`: the Python is tested, not proved.
## The retracts of a reflexive object are cartesian closed

[`DisCoLean/Statements/Karoubi.lean`](DisCoLean/Statements/Karoubi.lean)
restates Scott's theorem: in a cartesian closed category `C`, an object `U`
with `U ⟶[C] U` a retract of it has its idempotents form a cartesian closed
category (`retracts_cartesianClosed'`), the full subcategory `Retracts U` of
Mathlib's `Karoubi C` on the idempotents on `U`. The choices made:

- The products are Church's pairs `λz. z x y` in `U`, coerced by the
  idempotents, and the terminal object the constant idempotent on a point of
  `U`, the abstraction `λx.λy.x`: the reflexive object is all the theorem
  assumes, not that `U ⊗ U` is a retract of `U` too.
- The Python counterpart is `karoubi.Retract`, Python's `object` with its
  coercions, e.g. `bool` and `str`, as idempotents, and `karoubi.Typed`. No
  theorem is about it: Python functions are not a category Lean can state,
  and the property matrix checks the laws on sampled inputs instead.

The same file restates that the Karoubi envelope `K`, from semicategories to
categories, is the **right** adjoint of the functor `U` forgetting identities,
`U ⊣ K`: a functor `C ⥤ K S` is a semifunctor `U C ⟶ S`, the idempotent on
the image of `A` being the image of `𝟙 A` (`adjunction_bijective`), naturally
in `C` and `S`, with both triangle identities (`triangles`). The choices made:

- The left adjoint of `U` adjoins identities. The envelope is a left adjoint
  only on categories, to the inclusion of the Cauchy complete ones and up to
  equivalence, which is not stated.
- `Cat` and `SemiCat` are not built as categories: the adjunction is the
  natural bijection of homs and the triangle identities, as equalities of
  functors and semifunctors. `K` sends a semicategory with objects in
  `Type u` and morphisms in `Type v` to a category with objects in
  `Type (max u v)`.

## Planar double-pushout rewriting is sound

[`DisCoLean/Statements/CMap.lean`](DisCoLean/Statements/CMap.lean)
models the rewriting of [`CMap`](../discopy/cmap.py) as of `dc8abfe`:
`complement` sweeps the kept boxes with the hole as one more box, `context`
reads the order of the sweep as a `Match`, and `Match.substitute` puts a
diagram in the hole. A diagram has a map when its layers run from the wires
of its domain to those of its codomain meeting its boxes, each with the names
of its wires (`Runs`). Proved: what a sweep returns decodes to a diagram with
the map (`encode_sound`), putting the pattern back gives the host's map
(`match_sound`, the doctest of `CMap.match`), and putting the right side of a
rule gives a diagram whose map is the host's with the image replaced
(`rewrite_sound`, the double pushout).

- Where a state goes, `CMap.gap`, is any function: soundness holds whatever
  it answers. Completeness, that the sweep finds an order on every map some
  line sweeps, rests on the faces of the planar map and is not proved, so
  neither is that every pushout complement is found.
- `CMap.homomorphisms` and `CMap.hole` are not modelled: the kept boxes and
  the wires of the hole are hypotheses; `match_sound` and `rewrite_sound`
  also assume that the boxes of the host are the kept ones and the image.
- One box per layer, no colours, as in the premonoidal model, and no
  scalars apart from boxes: loops and spacial components are not modelled.
- There is no differential test against the Python.

## The ZW calculus is sound and universal

[`DisCoLean/Statements/ZW.lean`](DisCoLean/Statements/ZW.lean) is about the
qubit ZW calculus of Hadzihasanovic over a commutative ring `R`
(arXiv:1709.08086, Chapter 5), which no module of DisCoPy implements:
`discopy.photonic.core.zw` is the bosonic calculus. A diagram is a term on
eight generators, typed by its numbers of wires, and its matrix has the bit
strings of its outputs for rows and those of its inputs for columns. Proved,
over every commutative ring: two diagrams the rules prove equal have the same
matrix (`sound`), every matrix is that of its normal form (`universal`), two
diagrams have the same matrix exactly when they have the same normal form
(`nf_unique`), and two diagrams with the same matrix are equal by the rules
(`complete`), so the rules prove two diagrams equal exactly when they have the
same matrix (`eqv_iff`).

- Completeness, Theorem 5.27 of the thesis, is proved in two steps.
  [`DisCoLean/ZW/Completeness.lean`](DisCoLean/ZW/Completeness.lean) shows that
  two diagrams with the same matrix are equal in the calculus when the states
  in normal form are closed under each generator applied at any position
  (`complete_of_closure`).
  [`DisCoLean/ZW/Closure.lean`](DisCoLean/ZW/Closure.lean) proves the closure
  under the swap and under a label, and
  [`DisCoLean/ZW/States.lean`](DisCoLean/ZW/States.lean) under the cup, `w₂`,
  `w₃` and `z₃`, from the tensor of two states in normal form
  ([`DisCoLean/ZW/Tensor.lean`](DisCoLean/ZW/Tensor.lean)), and
  [`DisCoLean/ZW/Cap.lean`](DisCoLean/ZW/Cap.lean) under the cap, which is a
  negation, `m`, a negation and the counit of `w`, and
  [`DisCoLean/ZW/Cross.lean`](DisCoLean/ZW/Cross.lean) under the crossing,
  which on the first two wires of a controlled state exchanges the two middle
  branches and negates the last.
  [`DisCoLean/ZW/Complete.lean`](DisCoLean/ZW/Complete.lean) puts the eight
  closures together.
- The rules are the finite ones of Definitions 4.29 and 5.3 to 5.9 as
  transcribed in [`DisCoLean/ZW/Rules.lean`](DisCoLean/ZW/Rules.lean), not the
  spider schemes at the end of Section 5.2: equation (5.3) stands for `frm`
  and `frm'`, as the thesis allows, and `m` is the mirror image of the
  thesis's picture. Completeness holds for these rules; no person has yet
  checked the transcription against the thesis figures.
- The normal form is built by recursion on the wires from controlled states,
  not from spiders of every arity.
- An axiom with no label is checked by the kernel on the matrices over the
  integers, and the map from the integers carries it to every ring.
- The symmetry is natural in every diagram by a rule, not by one rule per
  generator.

How to build and run it is in
[CONTRIBUTING.md](../CONTRIBUTING.md#run-the-lean-proofs).

## Drawing terms with DisCoPy

[`DisCoLean/Monoidal/Draw.lean`](DisCoLean/Monoidal/Draw.lean) draws the terms
of `Monoidal.Free S` in the infoview with DisCoPy itself, as a
[ProofWidgets](https://github.com/leanprover-community/ProofWidgets4) widget:
`Free.toJson` writes a closed term as JSON, one constructor per rule, and
[`draw.py`](draw.py) interprets it in `discopy.monoidal.Diagram` by the
functor that is the identity on boxes and returns `Diagram.to_svg`, an
`Equation` for two terms. `#draw t` and `#draw t, u` draw at a command, the
panel `DrawPanel` draws a goal `Free.Rel t u` or `t = u`, and the presenter
"DisCoPy diagram" draws a selected subterm. The Python is `DISCOPY_PYTHON`, or
the repository's `.venv`, or `python3`. [`Diagrams.lean`](Diagrams.lean)
shows all three, and building it runs the Python:

```shell
lake build Diagrams
uv run pytest discolean/test_draw.py discolean/draw.py  # from the root
```
