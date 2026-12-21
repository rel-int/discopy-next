# Hypergraph is a package

## Context

`discopy.frobenius` was the free hypergraph category, i.e. symmetric with a special commutative
Frobenius algebra on every wire, and `discopy.hypergraph` beside it held the cospans of labelled
hypergraphs that encode its diagrams faithfully (Bonchi et al.), together with the double-pushout
rewriting of every level whose `to_hypergraph` goes through them. Every other level of the
hierarchy is named after its category: `compact`, `copydiscard`, `symmetric`. The request of
2026-12-21 reads: "rename the module `discopy.frobenius` to `discopy.hypergraph`, and move the current
`discopy.hypergraph` to `discopy.hypergraph.cospan` [...] No compatibility shims unless
something forces one".

## Decision

- `discopy.hypergraph` is a package. Its `__init__` is the free hypergraph category, what
  `discopy.frobenius` was, and `discopy.hypergraph.cospan` is the data structure and its
  rewriting, what `discopy.hypergraph` was.
- `discopy.frobenius` has no alias, as the closed split kept none
  (`2026-11-25-closed-is-a-package.md`).
- `discopy/__init__.py` imports `hypergraph` before `monoidal`: the package imports `cospan`,
  which every level below `cat` reads, so it has to finish loading first. Nothing else forces a
  shim.

## Consequences

- `frobenius.X` is `hypergraph.X`, and `hypergraph.X` of the old module is
  `hypergraph.cospan.X`. A serialised tree or a pickle saved under the old factory names does not
  load, and every repr prints the new ones, e.g.
  `hypergraph.cospan.Hypergraph[hypergraph.Diagram](...)`.
- The module that imports `discopy.hypergraph.cospan` loads the whole hypergraph category with
  it, since a submodule loads its package first.
- Names of laws and rewrites, e.g. `Equation.frobenius_law` or `Fusing`, keep their names: they
  name the Frobenius algebra, not the module.

## Status

Accepted, 2026-12-21, carried out by [#1295](https://github.com/rel-int/discopy-next/pull/1295).
