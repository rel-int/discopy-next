> can we package this into discopy.drawing?

Following the drawing spec of @user_01M7T5GQRECSPJCKP791K3757G, quoted on rel-int/bio#78: one strand along the backbone, cups for the pairs, regions coloured by their number of adjacent boxes, all edges the same length.

- [x] `discopy.drawing.polygon`: `to_polygons` of a closed planar diagram, every wire of length one, every bounded region a regular polygon, read from `optimiser.PlanarMap`
- [x] doctest with drawing baseline, test of unit edges and right angles, changelog fragment
- [x] decide: regular polygons, or equal lengths only with the angles left to an optimiser
- [x] decide: whether the outside region is coloured
- [WIP] @T-aba5d40d-2026-12-18 15:02 overlaps: regular polygons leave no freedom, so a long branch can hit its neighbour; check on bpRNA
- [ ] bio#78: compile with the trace and call `to_polygons` instead of its own layout
- [WIP] @T-aba5d40d-2026-12-21 09:59 Rename darts to ports, `Dart` → `Port` (toumix 12-21: "that's what we call (wire, end) tuples")
