Breaking: `discopy.frobenius` is now `discopy.hypergraph`, the free hypergraph category, and
the cospans of labelled hypergraphs that were `discopy.hypergraph` are now
`discopy.hypergraph.cospan`, e.g. `from discopy.hypergraph import Spider` and
`from discopy.hypergraph.cospan import Hypergraph`. No alias is kept: `discopy.frobenius` does
not import, a serialised `frobenius.*` factory is read as `hypergraph.*` and a
`hypergraph.Hypergraph` one as `hypergraph.cospan.Hypergraph`, so trees and pickles saved under
the old names do not load, and reprs print the new names
([next#1295](https://github.com/rel-int/discopy-next/pull/1295)).
