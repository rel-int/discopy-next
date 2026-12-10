# Steps are gerunds and carry their proofs

## Context

[#1015](https://github.com/rel-int/discopy-next/pull/1015) made the laws of `discopy.abc` and the
axioms of NPR ([BonchiEtAl24](https://arxiv.org/abs/2401.07055), Fig. 9) rewrite steps: a law is
an `Inequation` or an `Equation` of its category, and its instance at some arguments is a step
of `discopy.rewrite`. The steps were verbs (`Interchange`, `Slide`, `Erase`, `Iterate`) and so
were some laws (`double_negation`), and a derived rule such as iteration in `peirce.beta` had
its proof as a free function (`lemma`) next to helpers that composed lists of steps in the
order of their region (`compose`). The black region reverses the order, which a helper
(`Diagram.entailment`) reversed by hand for each law. toumix ruled on the names and the
structure in thread
[T-01a259c7](https://ampcode.com/threads/T-01a259c7-75bb-76e5-ba42-d9b5ea876a46) on 2026-12-10.

## Decision

A law is a noun and a step a gerund: the law `braid_naturality` has the step `Sliding`,
`bifunctoriality` has `Interchanging`, `copy_naturality` has `Copying`, `double_cut` has
`DoubleCutting`, and a step read backwards is captioned by its opposite, e.g. `Deiterating`.

A derived step is a generating 2-cell like any other, with a `proof` property: the 3-cell, an
`Equation` of the rewrites of its category, from the step to a rewrite of axioms and other
steps. A `rewrite.Functor` that sends each step to its proof unfolds a rewrite into axioms;
nothing else expands lemmas. A rewrite is carried into a cut by `negative` and
`Rewrite.bubble`, as `~step` does.

The order of the black region is reversed by its category: the `Inequation` of `Denial` takes
its terms in the white order and is a step from its last term to its first, so that a law is
stated once with `cls.Inequation` and its `Denial` instance is the black figure.

## Consequences

- Renamed steps keep no alias, as for modules ([2026-11-20](2026-11-20-renames-take-no-alias.md)):
  branches stacked on #1015, e.g. [#1046](https://github.com/rel-int/discopy-next/pull/1046),
  rename their uses when they merge it.
- A step of `Denial.Inequation` breaks the rule that a step goes from its first term to its
  last; code that reads a step's boundary reads `dom` and `cod`, not `terms`.
- Deiteration stays a law of `peirce.alpha`: two of the eight cases of iteration in `beta`
  need lemmas not derived yet, [#1045](https://github.com/rel-int/discopy-next/issues/1045),
  and their `proof` is `None`.
- A proof in the black region is the dagger of its chain read backwards, the inequations of
  `Denial` already going the other way.

## Status

Accepted, 2026-12-10, carried out by [#1015](https://github.com/rel-int/discopy-next/pull/1015).
