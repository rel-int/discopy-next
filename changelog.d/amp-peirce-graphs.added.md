`discolean/DisCoLean/Peirce/Beta/Graphs.lean`, on the way to completeness:
the graph of a relation: a map is in the relation under a predicate exactly when
the predicate is in their equality, `le_pair_cups_iff`, so a relation below a
map is the map guarded by its domain, `eqv_guard_dom_comp`, and a coreflexive
is the guard of its domain, `eqv_guard_dom`
([next#1092](https://github.com/rel-int/discopy-next/pull/1092)).
