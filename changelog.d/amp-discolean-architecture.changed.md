DisCoLean's architecture scaffold shares unindexed arrows across diagram
levels, with typing proofs bundled in homs and `C0`/`C1` parameters in the
generated ABC interfaces. The staircase model of the coherence theorem is
the encoding of a diagram on wires, a domain and the boxes at their offsets,
and shares the signature of monoidal diagrams; decoding and encoding are
proved inverse up to splitting into staircases, and the coherence theorem is
proved of monoidal diagrams up to interchange: evaluation is the unique
functor to a lawful model, up to its relation
([next#670](https://github.com/rel-int/discopy-next/issues/670)).
The layer signatures are informed by DisCoPy's factory declarations, without
replicating their mechanism. A typed path evaluator is shared between `cat`
and monoidal diagrams, with separate interpretations for boxes and plumbing
and support for semantic codomains.
Monoidal and symmetric layers share a checked normalised-word constructor;
symmetric plumbing supplies finite permutations and atomic swaps, with
identity permutations represented by empty diagrams rather than layers.
The diagram hierarchy now has spacial, braided and balanced scaffolds:
braid plumbing stores Garside coordinates, balanced boxes add signed atomic
twists, and the maps to symmetric diagrams have bundled typing signatures.
General braid normalisation, level maps and their proofs remain stubs.
Generated model classes now bundle the chosen setoid and inherited laws;
typed functors preserve those relations rather than literal arrow equality.
The shared architecture extends through symmetric, with typed normalisation
and optional term presentations. Coloured wires form a category of region
paths, enriched layers reuse the same component words, and an unindexed
2-category interface specifies horizontal composition and interchange.
New law proofs and several algorithms remain explicit `sorry` stubs.
Monoidal diagrams now compare up to interchange in Lean: `encode`/`decode`,
`to_staircases`, `interchange`, `InterchangeEquation.orbit` and `normalize`
compute as in Python, the orbit decides the chosen relation and
`normal_form` takes a proof that no step repeats. A step is proved to keep
the boundary, land on a staircase and, for discrete plumbing, be undone by
another, so that for discrete plumbing the orbit, whose fuel is proved to
suffice, decides the relation. `normalize` is proved to end where no right
interchanger applies, and the normal form is complete on boundary-connected
diagrams: right interchangers are proved locally confluent, and their
termination there is cited from Delpeuch and Vicary, unproved.
Whiskering and the tensor of monoidal diagrams compute as in Python's
`Layer.normalise`, merging wires into adjacent plumbing, with their
boundaries proved; the laws of free arrows are proved, and those of monoidal
diagrams wherever they hold on the nose, the associativity of the tensor
included for strict plumbing, and bifunctoriality up to interchange for
discrete plumbing, and that interchange is a congruence for composition and
tensor. Splitting a diagram into staircases is proved to always decode, so
every monoidal law is proved with no `sorry` for discrete plumbing.
The oracle and its differential test now cover `Monoidal.Diagram`, with
several boxes per layer: composition, tensor, whiskering, `to_staircases`,
`interchange`, `normalize`, `normal_form` and equality up to interchange
agree with `discopy.monoidal`; Lean's `interchange` now fails, as Python's
does, on a layer with several boxes when `i = j`.
DisCoLean now uses DisCoPy's names, e.g. `to_staircases`, `normal_form` and
`boxes_and_offsets`, and indents the namespaces of classes and data
structures.
DisCoLean gains a blueprint of the architecture of a level,
`DisCoLean/Architecture.lean`, and the theory it rests on in
`DisCoLean/Mathlib/CategoryTheory/Extrinsic/`: categories presented by raw
arrows, a typing judgement and a relation, the categories of Mathlib they
present, and coherence as an equivalence of categories.
DisCoLean's `cat` and `monoidal` are rewritten on that architecture: each
level has the same files, `Signature`, `Free`, `Functor`, the data structure
with its inductive typing judgement, `Congruence`, `Coherence` and
`Normalisation`. A monoidal diagram is a `Cat.Arrow` of layers, generic in the
plumbing of its level. Coherence for `cat` is proved as an equivalence of
categories, and so is the universal property of the free monoidal category;
the laws and the coherence of monoidal diagrams are stated and owed. The
scaffolds of the levels up to `symmetric`, `ABC/Model.lean` and the earlier
proofs on staircase encodings are removed.
The laws of monoidal diagrams and their coherence are now proved in Lean with
no `sorry`, for any plumbing: the tensor is associative and unital on the
nose, a congruence, and bifunctorial up to interchange, and evaluating a term
of the free monoidal category as a diagram is an equivalence of categories up
to interchange. That the orbit and the normal form compute this relation is
still owed.
DisCoLean now has the levels up to `compact`: `spacial`, `braided`,
`balanced`, `symmetric`, `rigid`, `pivotal`, `ribbon` and `compact` each have
a signature, the boundaries of the generators they add, their axioms as an
inductive that inherits those of its parents, and a coherence theorem proved
with no `sorry`: the free category of the level is equivalent to monoidal
diagrams on its generators, up to interchange and its axioms. The coherence
of `monoidal` is proved once for any such axioms. `symmetric.Permutation` is
plumbing in Lean; that plumbing absorbs axioms is owed, and rests for
`symmetric` on Moore's presentation of the symmetric group, admitted and
stated on Mathlib alone.
