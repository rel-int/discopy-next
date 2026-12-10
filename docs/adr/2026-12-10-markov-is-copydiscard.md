# The free category with copy and discard is `copydiscard`

## Context

`discopy.markov` was the free symmetric category with a supply of commutative comonoids, and
its docstring hedged about that name: discard is not natural on its diagrams, so they form
what Fritz and Liang call the free gs-monoidal, or copy-discard, category rather than a
Markov category, which asks discard to be natural. The modules built on it, `closed.markov`,
`feedback.markov`, `feedback.closed.markov`, `dataflow.markov` and `linear.markov`, carried
the same name. toumix ruled on 2026-12-10: "rename the `markov` module to `copydiscard`, and
remove the caveats in its docs".

## Decision

- The free category with copy and discard is `discopy.copydiscard`, and each module built on
  it is `copydiscard` in its package: `closed.copydiscard`, `feedback.copydiscard`,
  `feedback.closed.copydiscard`, `dataflow.copydiscard` and `linear.copydiscard`.
- Its docs say what the category is and what holds of it, with no caveat about its name.
- Each old module stays for one release as a deprecated alias, as `discopy.traced` does: every
  name it is asked for warns and returns the one of its `copydiscard` module, so that a tree or
  a pickle saved under the old name still loads.

## Consequences

- A serialised diagram now names `copydiscard.Diagram`; one saved as `markov.Diagram` loads
  through the alias with a `DeprecationWarning` until the alias goes.
- The abstract classes keep their names: `abc.MarkovCategory`, `abc.ClosedMarkovCategory`,
  and the classes named after them, `op.Markov`, `lens.Markov` and `egraph.Markov`. So does
  `comarkov`, the dual of `copydiscard`.

## Status

Accepted 2026-12-10.
