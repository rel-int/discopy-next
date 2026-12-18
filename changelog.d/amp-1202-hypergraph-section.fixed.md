`CMap.sweep` goes back to the last state that had another gap when boxes that
share a location get it stuck, so that `to_diagram` decodes the map or the
hypergraph of every diagram with locations: it put a state on the wrong side of
a component that waited for a box beside it. `CMap.gap` and `CMap.step` become
`CMap.gaps` and `CMap.steps`, which give every gap of the state
([next#1202](https://github.com/rel-int/discopy-next/issues/1202)).
