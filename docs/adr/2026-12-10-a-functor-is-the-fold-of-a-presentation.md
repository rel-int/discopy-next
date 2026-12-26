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
  nothing. A box that concludes no rule is a generator, mapped by `ar_map`. This is the one
  dispatch of the fold, `Box.fold`: the rule when the functor preserves one, `Functor.rule`,
  else `ar_map`. A daggered box concludes `dagger`, the rule of the operation it daggers by, or the
  inverse rule of its level. A box of `args`, a bubble, is a representation, not a structure:
  it concludes the rule of its own class when it has one, e.g. a curry `curry_left`, a
  feedback `feedback_right` and a bang `bang`, the rule of the operation of `ComonadCategory`, each
  stated where its structure lives and independent of the others, and is otherwise a
  generator indexed by its args, e.g. a cut, an elementwise tensor or a frame. Most bubbles
  are not functorial in their args: the negation of a cut and a function applied entry by
  entry preserve neither identities nor composition, so no law sends a bubble to the bubble
  of the images of its args, and no abstract class states one.
- **A functor preserves the rules both its ends have.** A box maps by its rule when the level
  of the functor and its codomain both have it, and as a generator when the level has not, or
  when the codomain declares that it has the rule only trivially. This is one
  statement of three behaviours written separately before: a monoidal functor reads a braid
  off `ar_map`, a functor into a category with no dagger reads a daggered box off `ar_map`, and
  `Functor.below` picks the class of functors of the highest level whose rules the codomain
  has.
- **The dagger is not required.** A free category of DisCoPy is a free category with
  daggers, and the category underlying it is free too, on the boxes and their daggers: adding
  a dagger adds generators, where adding a trace does not. So `cat.Functor` requires a
  `Category` and no more, a level requires the rules its domain adds to that, and a daggered
  box into a codomain with no dagger is a generator, read off `ar_map`, e.g. into Python
  functions. `has_dagger` is gone: a category whose dagger depends on a parameter, the integer
  diagrams over a category with none, declares `rules["dagger"]` inapplicable. A free category where
  only some morphisms have a dagger, e.g. a rigid, a closed or a copy-discard one, weakens the
  rule to the level where all do, `rules["dagger"].weaken(within=MonoidalCategory)`, as it already
  weakens the dagger laws; the strategy of terms and the preservation law read it. A bubble
  with no rule of its own is a generator like any other: a functor sends it through `ar_map`,
  rebuilds it on the image of its boundary into a codomain of its class, keeping its args, or
  else to a box of its name, and a dictionary into drawings gives the drawing of a bubble, as
  `Box.to_drawing` does. A rule is also what a strategy derives terms by, so the terms a free
  category draws now include daggered boxes, and every law is checked on them; a consumer that handles neither, e.g. the
  layout by quadratic programming, draws its terms `within=MonoidalCategory`. The law that
  functors preserve the dagger refuted the default image on ZX diagrams, on `main` too
  ([#1187](https://github.com/rel-int/discopy-next/issues/1187)): a Hadamard is its own
  dagger and its default image, a box of the same name, is not, so that cell is declared
  failing until a default image keeps the class of its generator.
- **The level of a functor is data of its own**, not read off its ends: the dual rail encoding
  goes from ribbon diagrams to ribbon diagrams and sends a braid to a box, so it is a monoidal
  functor between two categories that both have braids. `X.Functor` has the level `X`.
- **A codomain that lacks a rule the level requires is an error**, not a reason to read the
  box off `ar_map`: `to_stream` maps with a function for `ar_map`, which would otherwise take
  an undelayed trace for a box and give it a stream, where it has none. Lowering the level is
  explicit, `Functor.below`. A box that concludes a rule the codomain lacks has no default
  image either: a dictionary gives it or the functor raises.
- **The keys of a functor are its generators.** A key of `ar_map` is a box that concludes no
  rule the functor preserves, and a key of `ob_map` is a generating object: one wire with no
  winding, time step or dagger, unless the functor is of a level that reads those as
  generators too, e.g. a monoidal functor from rigid diagrams reads `x.r`. The image of any
  other key was never read, so the constructor refuses it with a `ValueError`,
  `Functor.check_keys`: a daggered box into a category with daggers, a delayed wire into a
  category with a delay, a type of two wires. A box is checked by `Functor.rule` and an
  object by mapping it and recording what the functor reads, which is right for every level
  without a line written for any.
- **A feedback functor comes with a natural isomorphism.** Between two categories with
  delays `d` and `d'`, it is a monoidal functor `F` with `γ: d' F => F d`, natural, monoidal
  and invertible, and it preserves the wait, the delay and the feedback up to it:
  `F(wait(x)) = wait(F x) >> γ(x)`, `F(f.d) = γ(a)⁻¹ >> F(f).d >> γ(b)` for `f: a -> b`, i.e.
  the naturality square, and `F(fbk(f)) = fbk((F(x) @ γ(m)) >> F(f))` for
  `f: x @ m.d -> y @ m`. The direction is the one the feedback needs: `F(f)` takes `F(m.d)`
  and the feedback of the codomain gives `F(m).d`. Invertible, because the delay of a box is
  a rule and not a generator, so its image has to be determined. The data is `delay_map`, a
  component `γ(x): F(x).d -> F(x.d)` for each generating wire, whose inverse is its dagger;
  the image of a delayed wire is its codomain, `γ` is the identity on a wire that is already
  delayed, and a functor with no `delay_map` is strict, `F(x.d) == F(x).d`. This is what a
  key `x.d` of `ob_map` was reaching for, and it failed on the first delayed box: an image
  for `x.d` alone gives no map from `F(x).d` to it.
- **The data respects the presentation.** A homomorphism out of a presented algebra exists only
  when the images of the generators satisfy its relations. A level whose generators satisfy
  none takes any data. Two kinds do: an object that is its own adjoint goes to one that is, and
  a box that concludes two rules goes to an object on which the two agree in the codomain.
  `Functor.respects` checks both. A rule the functor is declared to preserve only on
  some functors, or not at all, is not checked. The strategy draws only such
  data; a constructor cannot check an equation and does not try.
- **A hypergraph object is self-dual and its cup is its spider; compact stays nested.** In a
  hypergraph category every object `X` carries a special commutative Frobenius algebra, that
  of `X @ Y` being the interleaving of those of `X` and `Y`, and `ε ∘ μ` and `δ ∘ η` satisfy
  the snake equations, so every object is its own dual ([Fong & Spivak,
  2019](https://arxiv.org/abs/1806.08304)). A hypergraph type is then self-dual on the nose,
  `(x @ y).r == x @ y`, and its cup is the spider with two legs in, interleaved:
  `HypergraphCategory` states `self_duality`, `cup_spider`, `cap_spider` and restates
  `cups_coherence` as `cups(x @ y, x @ y) == x @ swap(y, x) @ y >> cups(x, x) @ cups(y, y)`.
  A rotation keeps the order of the wires, and `converse` is an alias of `.r`. The
  transpose and the dagger have the same type but differ: `f† = (f̄).r`, so `f.r ==
  f.dagger()` holds only when `f` is self-conjugate, as in relations, peirce and real
  matrices but not in Hilbert spaces, ZX or circuits. In a pivotal dagger category the
  dagger, the transpose and the conjugate are three distinct symmetries forming the Klein
  four-group. So the hypergraph level states no law equating them. Only plumbing, which has
  no data, and `quantum.gates.SelfConjugate` rotate to their dagger. ZX diagrams, whose objects `rigid.Nat` were already
  self-dual, interleave too, and so does `Dim`: a tensor category is a hypergraph category,
  whose cups on `Dim(2, 3)` are the identity on it bent, interleaved. Compact, rigid,
  pivotal, ribbon and pregroup keep their nested duals: ribbon, pivotal and rigid have no
  symmetry to interleave with, and a compact diagram stays a ribbon one. Functors stay
  strict. Where a nested level meets an interleaved one, i.e. when the `is_self_dual` flags
  of the types of the domain and of the codomain differ, the adjoint of a wire goes to the
  image of the wire reversed, and the swaps are part of the image of a cup: the functor of
  the rigid level, which states cups, inserts them, never `cat.Functor`. So a compact
  diagram evaluates as a `Tensor` as it did, `F(x.r) == F(x)[::-1]`. Before, the cup went to the nested cup and the spider to the
  interleaved one, so a functor sending a wire to two sent one morphism to two, and
  `F(f @ g) != F(f) @ F(g)` once whiskering merged a spider into a cospan whose generator
  was the cup ([#1248](https://github.com/rel-int/discopy-next/issues/1248)); every
  hypergraph, peirce, photonic and ZX functor may now split a wire, and the matrix draws
  such functors with no restriction.
- **Parsing is a law of the domain**, stated before any functor: for every term,
  `rule(**premises)` gives the term back. With it the fold satisfies every preservation law
  whose rule is a constructor by construction, and the others as far as the codomain is a
  model.
- **Objects fold the same way.** The object expressions of a sequent are the
  `testable.Constructor`s, `Tensor`, `L`, `R`, `Delay`, `Over`, `Under`, `Bang`. A functor
  sends a generating object through `ob_map` and a constructor to itself in the codomain, so
  `ob_map` only ever sees atoms. Since 2026-12-25 each wire with structure says so in its own
  `fold`, as a box does: an adjoint, an exponential, a product, a delay, a bang, a head or a
  tail asks `Functor.preserves` for its level and is a generator to a functor that does not.
  An exponential is delayed as a whole, so the delay comes before the exponential.
- **Plumbing concludes a rule.** A braid word, a matching, a tangle, a cospan, a function of
  copies and a matrix are the normal forms of the free category on no box, each the conclusion
  of a rule whose premises are its data, as a permutation already concludes `permuting`. The abc
  gives the rule by the generators, and a codomain may do better, e.g. a tensor permutes its
  axes at once. This is the target too, and the one dispatch still beside `Box.fold`, see the
  consequences.
- **There is one class of functors per level and none is written.** `X.Functor` is built by
  its factory, as `X.Swap` is: its domain and codomain are the level, its bases the functors of
  the bases of the level, and its laws and `requires` are read off the presentation. What a
  level needs is in its rules and what a codomain means is in the codomain: a functor into
  tensors is the fold into hypergraphs followed by one contraction. A level writes a class only
  for data or behaviour its presentation cannot say, see the consequences below.
- **The codomain is checked once, at construction.** A functor requires what the functors
  above it require and the abc that states each rule of its domain, `Functor.levels`, and its
  constructor raises a `TypeError` when the codomain is not one of each, `Functor.admits`. The
  dagger is the rule a codomain may lack, as above. A class declares
  `requires` only for what its rules cannot say.
- **Functors compose by their data**, with `(F >> G)(f) = G(F(f))` as a generated law,
  `testable.Composition`, which every class of functors that has a strategy states. On its
  first run it refuted `Functor.then` as written on `main`
  ([#1183](https://github.com/rel-int/discopy-next/issues/1183)): the composite kept a
  dictionary on the keys of the first functor, so a generator the first maps by default never
  reached the second. Dictionaries with defaults are not closed under composition, so the maps
  of a composite are functions unless those of the second functor are empty: a
  `cat.Composite`, the pair of its factors, so that two composites of the same functors are
  equal and `Int(F) >> Int(G) == Int(F >> G)` still holds as an equation.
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
- The oracle is as strong as its strategy. It draws a functor of a level into itself whose
  image of a box is either the box of the same name or a composite of two, so that the laws
  see an image that is not a generator. It draws no functor into a concrete category, e.g.
  tensors or Python functions, which is the test that a codomain is a model, and none with a
  `delay_map`: a functor that is not strict preserves the wait, the delay and the feedback up
  to its isomorphism and not on the nose, so the three generated laws hold of the strict
  functors the strategy draws and the square is shown by the doctest of `feedback.monoidal.Functor`.
- The fold moves in two steps. First `cat.Functor.__call__` becomes `other.fold(self)` and each
  box of plumbing says how the functors of its level map it, which empties the `__call__` of
  `braided`, `pivotal`, `ribbon`, `compact`, `hypergraph`, `copydiscard`, `comarkov` and `biproduct`.
  Then the boxes that ask `isinstance(functor, Functor)` to tell their level conclude a rule
  instead, and the remaining classes of functors go.
- **A functor raises at construction, which changes behaviour.** Before, the constructor
  checked the one abc its class declared and a missing structure surfaced at the first box
  that needed it, or not at all: a `feedback.symmetric.Functor` into `symmetric.Diagram` was
  built, and sent a `Feedback` to a nameless box of args. Now the constructor refuses a
  codomain that lacks a rule of the domain. The classes that became stricter, measured against
  `main` on 2026-12-14, are the functors of two levels, which now require both: every
  `feedback.X` and `traced.X` requires a trace beside `X`, `closed.symmetric` and
  `linear.symmetric` a symmetry, `linear.copydiscard` a `LinearCategory`, the `dataflow`
  functors a `DataflowCategory` and `neural.network` a `ComarkovCategory` and a trace. Code
  that built such a functor to map diagrams that happen to use one level only gets a
  `TypeError` and uses `Functor.below(cod)`, the functor of the highest level the codomain
  has, which reads the other boxes off `ar_map`.
- `Functor.below(cod)` is the first class of functors along the method resolution order that
  admits `cod`.
- **A structure that no rule states is the `level` of a box.** Plumbing, i.e. a matching, a
  tangle, a Brauer diagram or a matrix, is a normal form modulo the axioms of its level, so the
  fold is well defined only into a model of them, e.g. not from biproduct diagrams into a
  hypergraph category, whose copy and merge are no bialgebra. The structural boxes of a linear
  category conclude no rule yet. Each states its `Box.level` and `Functor.levels` reads it, so
  `pivotal`, `ribbon`, `compact`, `biproduct`, `linear.cat` and `linear.monoidal` no longer
  declare `requires`. Six classes still do
  ([#1357](https://github.com/rel-int/discopy-next/issues/1357)):
  - `cartesian` and `cocartesian` add axioms and no box;
  - `lambek.cfg` maps algebras, whose structure concludes no rule yet;
  - `lambek.pregroup`, `quantum.channel` and `lambek.modality` are partial on purpose and state
    the smaller level they require.
- **The classes of functors that are still written**, 24 of the 46 there were on 2026-12-24:
  - `cat`, `monoidal`, `closed.monoidal` and `feedback.monoidal` hold the fold itself, the map
    of terms and the `delay_map`, and `dataflow.symmetric` refuses a `delay_map`;
  - `cartesian`, `cocartesian`, `lambek.modality`, `peirce.temporal` and
    `photonic.core.diagram` add one declaration or one default to the class that is built;
  - `tensor`, `quantum.channel`, `quantum.circuit`, `hopf` and `lambek.pregroup` have a codomain,
    or images, of their own ([#1358](https://github.com/rel-int/discopy-next/issues/1358));
  - `lambek.categorial` maps the crossed compositions, which no rule states, until
    [#1267](https://github.com/rel-int/discopy-next/pull/1267) makes them generators;
  - `rewrite`, `cospan.hypergraph`, `enriched`, `interaction`, `karoubi`, `op`, `para` and
    `semicompact` are functors on a construction, not of a level.
- A fourth partial functor is admitted by `Functor.admits` rather than by a declaration: the
  traces of a feedback level do not count against a codomain with feedback, e.g. streams,
  which have no trace, and a trace met on the way raises. The cause is in the hierarchy:
  `feedback.Diagram` is one level for feedback and trace.
- "The codomain subclasses every abstract base class of the level" would derive all of
  `requires` and does not hold yet. Of the 396 pairs of a class of functors and a codomain
  that the unit suite and doctests construct, measured on 2026-12-14, 60 fail it, and 46 of
  those lack nothing but `SymmetricFeedbackCategory` and `BalancedTracedCategory`: no class
  but the free diagrams declares them, neither streams, drawings and Python functions nor
  maps, hypergraphs and tensors, which are all symmetric with feedback.
- The second bullet of the 2026-12-04 record stands as a theorem rather than a declaration, and
  its last, that a functor class of two levels requires the abc of its first base, is replaced:
  it requires the rules of both.
- A box that a functor maps by its structure concludes a rule. `Curry`, `Trace`, `Feedback`,
  `Wait`, a braid under, an inverse twist and the delay of a box do, the feedback on the left
  by the rule `feedback_left` that `FeedbackCategory` gains, and the head, the tail and the
  followed-by of `dataflow` by the rules `heading`, `tailing` and `following` that
  `DataflowCategory` gains. Since 2026-12-15 a daggered box concludes `dagger`, which every strategy
  of a free category now draws, so the laws are checked on daggers of terms, and `Box.fold`
  has no branch for it, nor for a bubble or a drawing: a bubble with no rule of its own is a
  generator, and a bang concludes `bang`, so the laws of a comonad check that a functor
  preserves it. The crossed compositions of
  `lambek.categorial` conclude no rule: composition and crossed composition are names of
  combinatory categorial grammar, not structure of a closed category, and the free biclosed
  category has no swap to derive a crossed composition from. They are primitive generators,
  indexed by their types: a functor sends them only through `ar_map`, otherwise to a box of
  their name, or to themselves on the image of their types into categorial diagrams, and the
  terms `FX` and `BX` read the same entry, so diagrams and terms agree. Their image in a
  closed symmetric codomain is opt-in, `symmetric_image`, an entry a functor's `ar_map` gives.
  A rotated box of a rigid category folds to the rotation of its image, which no rule states
  ([#1359](https://github.com/rel-int/discopy-next/issues/1359)), conjugated by the reversal of
  its wires when the domain and the codomain disagree on being their own adjoints.
- **Plumbing is the dispatch that is left.** A box of plumbing is a `monoidal.Plumbing`: a
  functor that preserves the rules of its level maps its generators, by the one
  `Plumbing.fold`, which asks `Functor.preserves(level)` where a box asks `Functor.rule`.
  The rule it would conclude is one for each of the eight levels with a normal form, with
  the diagram of its generators as premise: the identity in an abstract category and the
  merging of layers in a free one, which is what `Plumbing.fold_generators` computes. It is
  not stated yet because of what it costs the property matrix, not the code: every class of
  functors at or below a level states one preservation cell for each rule it inherits, so
  eight rules add some 150 cells, and the three laws of this round already add 141, about
  ten seconds each ([#1167](https://github.com/rel-int/discopy-next/issues/1167)).
- **Only the tensor of objects is still applied by `monoidal.Functor.__call__`**, with the
  colours and the types that are numbers or dimensions; every other constructor is applied by
  the wire that has it.
- A codomain that has a rule only trivially declares it inapplicable, and a box that concludes
  it is then a generator to the functor: a drawing, a hypergraph and a map are traced, their
  delay the identity, yet keep a delayed box, a wait and a feedback as they are. This replaces
  the functor testing whether its codomain overrides `delay`. It is a special case of
  `Functor.rule` that the hierarchy causes, a traced category being a feedback category
  ([#1167](https://github.com/rel-int/discopy-next/issues/1167)).
- **A cup concludes `counit` on its left and a cap `unit`, whatever its type**, but for the
  cup of a hypergraph wire, which is its spider, above. In a rigid
  category `counit(a): a @ a.r -> 1` and `unit(a): 1 -> a @ a.l`, and `a.r.l == a == a.l.r`,
  so every cup is the counit on its left and every cap the unit on its left. A pivotal level
  adds an equation on objects, `a.l == a.r`, hence `a.r.r == a`: the cup `x.r @ x -> 1` is
  `counit(x.r)`, a second instance of the one rule and not a second generator. A functor
  preserves the counit on `a` when `F(a.r) == F(a).r`, and on both `x` and `x.r` only when
  `F(x).r.r == F(x)`: the image of an object that is its own double adjoint is one, the
  relation on objects stated above. Until 2026-12-14 a cup whose type had `x.l == x.r` set
  `rule = None` and every rigid functor sent it to `cod.cups` of the images of its two
  sides. That is the counit whenever the functor is strict, so the branch served one functor
  that is not: the ribbon functor into `hopf.Intertwiner`, where a module is isomorphic to
  its double dual by the pivotal element and equal to it only when `S² = 1`
  ([#1165](https://github.com/rel-int/discopy-next/issues/1165)). `hopf.Functor` now keeps
  that branch itself, the one `__call__` of a level that names a class of boxes, and no box
  sets `rule = None` to escape its rule: a box with no rule is a generator, e.g. a spider
  with a phase.
- **A cup is a generator to a functor of a level below rigid**, whatever its codomain, e.g.
  to a symmetric functor between two compact categories, which sends it to the box of the
  same name on the image of its boundary, as on `main`. This is the level of a functor being
  data of its own: a symmetric monoidal functor between compact categories sends a dual to a
  dual, but nothing makes it send the chosen cup to the chosen cup. The default image of the
  adjoint `x.r` is wrong there, on `main` too: it is `x`
  ([#1166](https://github.com/rel-int/discopy-next/issues/1166)).
- The oracle is two members of `cat.Functor`: `strategy`, which every category of the matrix
  has, and `respects`, the predicate of "the data respects the presentation". The laws
  themselves are `testable.Preservation`.
- **It costs code before it saves any.** Against `main` on 2026-12-14, `discopy/` gains 253
  lines of code and 820 of docstrings, a doctest being due for each new rule and method. Of
  the 80 classes of functors, 30 override `__call__` where 37 did, in 422 lines where there
  were 593, and 23 more methods named `rule` or `premises` say which rule a box concludes.
  What it buys is that a functor is checked: 724 generated laws in the property matrix, a
  codomain refused at construction, and one place, `Box.fold`, where a box meets a functor.
- Functors as written are replaced over a few large branches and pull requests are opened once
  the whole is ready, as daydream6728 asked.

## Status

Accepted, 2026-12-10, on daydream6728's rulings. It refines one of them: the laws were put to
him as exact, `==`, and they are on objects, while two arrows are compared by the codomain's
`Equation`, for the reason given above.
