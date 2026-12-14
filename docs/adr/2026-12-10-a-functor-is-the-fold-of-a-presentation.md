# A functor is the fold of a presentation

## Context

Each level of the hierarchy writes its own `Functor` class: 39 of them, some 2,400 lines, most
overriding `__call__` to match the classes of the boxes of the level one by one. Nothing states
what they have in common, i.e. that a functor preserves the structure of its level, and nothing
checks it: no `@axiom` mentions a functor and the property matrix draws none.
[`2026-12-04-a-functor-requires-the-category-of-its-codomain.md`](2026-12-04-a-functor-requires-the-category-of-its-codomain.md)
made every class declare the abc its codomain must subclass; a dozen of those declarations
disagree with the abc of the level's own diagrams.

daydream6728 asked on 2026-12-10 for "a stronger refactor that would generate `X.Functor`s
automatically. @rules and @axioms define a presentation of a free X-category. we can
automatically generate a notion of X-functor, both its own `@axiom`s, defined by preservation of
generators, and its implementation in `__call__`, which satisfy the axioms by construction",
and ruled on fifteen questions the same day, to "prioritize correctness and structure rather
than backwards compatibility".

The abc of a level `X` is an algebraic theory: its `@rule`s are the operations, each a sequent
over objects and morphisms, and its `@axiom`s the equations. A category of the level is a model
of it and `X.Diagram` the free model on its wires and boxes. A functor out of a free model is a
homomorphism, and the universal property says there is exactly one for each choice of images
of the generators: the fold of the terms.

## Decision

- **A functor is its data**: a domain, a codomain, `ob_map` on the generating objects and
  `ar_map` on the boxes. Nothing else changes how it maps.
- **Its laws are generated.** The class of functors of a level states one
  `testable.Preservation` law for each rule `r` of the level, `F(r(p)) = r(F(p))`, the rule on
  the right being that of the codomain.
- **A functor is strict on objects and equal on arrows as far as its codomain is.** The two
  sides of a law have the same domain and codomain by `==`: the law is typed by the sequent of
  the rule read in the codomain, which checks the object expressions of the rule, e.g. that the
  image of an adjoint is the adjoint of the image. They are equal as arrows of the codomain,
  i.e. by its `Equation`, not `==`: a rule of the free category that computes, e.g. the braid of
  two types by the hexagons, is preserved only as far as the codomain satisfies the hexagons,
  which is what being a model means. The two sides are `==` exactly when the rule is a
  constructor of the free category.
- **Its `__call__` is the fold, and the term does it.** `F(t)` is `t.fold(F)`: each data
  structure of a free model folds itself, the functor being the algebra it folds along. An
  object goes through `ob_map`, a type to the tensor of the images of its atoms, an arrow to
  the composite of the images of its boxes, a layer to their tensor, a sum to the sum, and a
  hypergraph or a lambda term to the same shape over the images, as a lambda term already does
  with `eval`. A box is the one case that reads a rule: it is the conclusion of one rule on
  premises it can give back, and `Rule.fold` maps them by their sorts in its sequent, an
  object, a morphism and each object of a tuple by the functor, a number or a permutation by
  nothing. A box that concludes no rule is a generator, mapped by `ar_map`. So `args` and
  `method` are a rule and its premises, a daggered box concludes `dagger` or the inverse rule of
  its level, and no branch of `__call__` names a class: it has none.
- **A functor preserves the rules both its ends have.** A box maps by its rule when the level
  of the functor and its codomain both have it, and as a generator when the level has not, or
  when the codomain declares that it has the rule only trivially. This is one
  statement of three behaviours written separately today: a monoidal functor reads a braid off
  `ar_map`, a functor into a category with no dagger reads a daggered box off `ar_map`, and
  `Functor.below` picks the class of functors of the highest level whose rules the codomain
  has.
- **The level of a functor is data of its own**, not read off its ends: the dual rail encoding
  goes from ribbon diagrams to ribbon diagrams and sends a braid to a box, so it is a monoidal
  functor between two categories that both have braids. `X.Functor` has the level `X`.
- **A codomain that lacks a rule of the level is an error**, not a reason to read the box off
  `ar_map`: `to_stream` maps with a function for `ar_map`, which would otherwise take an
  undelayed trace for a box and give it a stream, where it has none. Lowering the level is
  explicit, `Functor.below`.
- **The data respects the presentation.** A homomorphism out of a presented algebra exists only
  when the images of the generators satisfy its relations. A level whose generators satisfy
  none takes any data. Two kinds do: an object that is its own adjoint goes to one that is, and
  a box that concludes two rules, see `Functor.relations`, goes to an object on which the two
  agree in the codomain, see `Functor.respects`. ZX and photonic have the second kind: their cup is
  a spider of two legs, the cup of two wires is nested and their spider is not, so no functor
  of ZX diagrams sends a wire to two. The strategy draws only such data; a constructor cannot
  check an equation and does not try.
- **Parsing is a law of the domain**, stated before any functor: for every term,
  `rule(**premises)` gives the term back. With it the fold satisfies every preservation law
  whose rule is a constructor by construction, and the others as far as the codomain is a
  model.
- **Objects fold the same way.** The object expressions of a sequent are the
  `testable.Constructor`s, `Tensor`, `L`, `R`, `Delay`, `Over`, `Under`, `Bang`. A functor
  sends a generating object through `ob_map` and a constructor to itself in the codomain, so
  `ob_map` only ever sees atoms.
- **Plumbing concludes a rule.** A braid word, a matching, a tangle, a cospan, a function of
  copies and a matrix are the normal forms of the free category on no box, each the conclusion
  of a rule whose premises are its data, as a permutation already concludes `permuting`. The abc
  gives the rule by the generators, and a codomain may do better, e.g. a tensor permutes its
  axes at once.
- **There is one class of functors per level and none is written.** `X.Functor` is built by
  its factory. What a level needs is in its rules and what a codomain means is in the codomain:
  a functor into tensors is the fold into hypergraphs followed by one contraction.
- **The codomain is checked once.** `requires` is derived, not declared: a functor requires
  what the functors above it require and the abc that states each rule of its domain,
  `Functor.levels`, and its constructor raises when the codomain is not one of each,
  `Functor.admits`. The dagger is the one rule a codomain may lack, as `has_dagger` already
  says.
- **Functors compose by their data**, with `(F >> G)(f) = G(F(f))` as a generated law.
- The classes named `Functor` in `interaction`, `para`, `semicompact`, `enriched` and
  `kleisli` are constructions on categories, not homomorphisms out of a free one, and are
  outside this record.

## Consequences

- The laws come first: they are stated and drawn against the functors as written, so that each
  later step says which cells it changed. `Functor.strategy` draws the functors of a free
  category into itself: a type for each of some generating objects, drawn as the level draws
  its own, so that the objects a law draws are keys of the functor it draws, and the box of the
  same name for each box. Two fixes made the laws hold as drawn on 2026-12-10: the strategy
  respects the presentation, as above, and a ZX spider with no phase concludes `spider`, where
  a functor sent it to a box of the same name.
- The oracle is as strong as its strategy. It draws no functor into a concrete category, e.g.
  tensors or Python functions, and no box whose image is a composite diagram: both are the
  next laws to draw, the first being the test that a codomain is a model.
- The fold moves in two steps. First `cat.Functor.__call__` becomes `other.fold(self)` and each
  box of plumbing says how the functors of its level map it, which empties the `__call__` of
  `braided`, `pivotal`, `ribbon`, `compact`, `frobenius`, `copydiscard`, `comarkov` and `biproduct`.
  Then the boxes that ask `isinstance(functor, Functor)` to tell their level conclude a rule
  instead, and the remaining classes of functors go.
- `requires` is derived from the rules and `Functor.below(cod)` is the first class of functors
  along the method resolution order that admits `cod`, since 2026-12-14. Eleven classes still
  declare `requires`, for three reasons, each a gap between the rules and the hierarchy:
  - five levels add axioms and no rule, so that their rules cannot tell them from the level
    below: `pivotal`, `ribbon`, `compact`, `biproduct` and `closed.copydiscard`;
  - three levels have structure that concludes no rule yet: `linear.cat`, `linear.monoidal`
    and the algebras of `lambek.cfg`;
  - three functors are partial on purpose and state the smaller level they require:
    `lambek.pregroup` into a rigid category, `quantum.channel` into a compact one and
    `lambek.modality` into a closed one.
- A fourth partial functor is admitted by `Functor.admits` rather than by a declaration: the
  traces of a feedback level do not count against a codomain with feedback, e.g. streams,
  which have no trace, and a trace met on the way raises. It is the one case checked box by
  box.
- "The codomain subclasses every abstract base class of the level" is stronger than the rules
  and does not hold yet. Of the 433 pairs of a class of functors and a codomain that the
  first 106 files of the unit suite and doctests construct, measured on 2026-12-14, 64 fail
  it, and 51 of those lack nothing but `SymmetricFeedbackCategory`, with
  `BalancedTracedCategory` for eight of them: no class but the free diagrams declares either,
  neither streams, drawings and Python functions nor maps, hypergraphs and tensors, which are
  all symmetric with feedback. Declaring them, and stating that a compact category is one, is
  what lets the five levels of axioms be derived as well.
- A functor into a codomain that lacks a rule of its domain raises at construction, where
  some raised at the first box they could not map: a dataflow functor into Python functions,
  a network functor into a category with no merge, a functor of two levels into a category
  of one of them. `Functor.below(cod)` is the functor to use there.
- The second bullet of the 2026-12-04 record stands as a theorem rather than a declaration, and
  its last, that a functor class of two levels requires the abc of its first base, is replaced:
  it requires the rules of both.
- A box that a functor maps by its structure concludes a rule. `Curry`, `Trace`, `Feedback`,
  `Wait`, a braid under, an inverse twist and the delay of a box do, the feedback on the left
  by the rule `feedback_left` that `FeedbackCategory` gains, and the head, the tail and the
  followed-by of `dataflow` by the rules `heading`, `tailing` and `following` that
  `DataflowCategory` gains, whose functor keeps a `__call__` for the head and the tail of an
  object alone. Still to come: the bang boxes of `linear` and the crossed compositions of
  `lambek.categorial`, whose operations no abstract class states as rules, the rotations of a
  rigid box, and the rule `dagger` of `DaggerCategory`, which every strategy of a dagger
  category would then draw: it waits for a run of the whole property matrix.
- A box of plumbing is a `monoidal.Plumbing`: a functor that preserves the rules of its level
  maps its generators, by the one `Plumbing.fold`.
- A codomain that has a rule only trivially declares it inapplicable, and a box that concludes
  it is then a generator to the functor: a drawing, a hypergraph and a map are traced, their
  delay the identity, yet keep a delayed box, a wait and a feedback as they are. This replaces
  the functor testing whether its codomain overrides `delay`.
- A cup of a self-dual type concludes `counit` as any other, and a box may no longer set
  `rule = None` to escape its rule.
- Functors as written are replaced over a few large branches and pull requests are opened once
  the whole is ready, as daydream6728 asked.

## Status

Accepted, 2026-12-10, on daydream6728's rulings. It refines one of them: the laws were put to
him as exact, `==`, and they are on objects, while two arrows are compared by the codomain's
`Equation`, for the reason given above.
