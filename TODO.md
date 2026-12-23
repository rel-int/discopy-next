> you have the brief with the diagrams for staircases I want you to implement the drawing for that in discopy

> you're still not drawing horizontal wires horizontally

(toumix, 2026-12-22.) Brief: the pictures of [Double categories in DisCoPy](https://ampcode.com/artifacts/double-categories-in-discopy-37e38750-79ed-4243-a1c4-e5a36b1f37d9) and the rulings of #1297. Stacked on #1296.

- [x] `discopy.drawing.double`: drawings of staircases glued along an edge, with an automatic layout where every wire is straight
- [x] boxes as the region between their staircases, regions coloured, square ends of the slice, labels by the brief's rule
- [x] `Staircase.draw`, `Layer.draw` and `Diagram.draw` with it, on both diagonals
- [x] examples: a square, the two-step box, the off-centre label, the L, the 2×2 grid, the pinwheel
- [x] tests: the wiring of the picture, functoriality, interchange, nothing overlaps
- [x] docs, changelog, no existing baseline changed, run the gates
> margin between wires should be cut in half, also we should add some proper margins between the label of the box and its boundary, deforming the box if needed

- [x] wires of one edge half a unit apart, `DRAWING_DEFAULT["wire_gap"]` and `["box_margin"]` as in #1292
- [x] a margin around the label of a box, which grows near its centre to make room
- [x] examples: different numbers of steps, a composite, many wires, no wires
- [x] @toumix confirms the look ("yes look is amazing", 2026-12-23)
- [ ] @toumix confirms the new public names

> drawings shouldn't need a notion of equality (it would be isotopy) only diagrams do and double diagrams should reuse that of the 2-category
> I recommend making drawing associative with respect to the composition of the staircases in the underlying 2-category diagram, i.e. don't layout the whole thing from scratch every time, define an associative composition that takes two staircases, makes enough space for the wires to align before gluing them

- [x] `Drawing.glue`: make space on the shared staircase, then glue, associative on the nose, in place of the global layout
- [x] `>>` and `@` of squares from it, no equality of drawings
- [x] tests on coordinates, pictures redrawn and checked, docs

> yes drawing gets its own Staircase

- [x] `drawing.double.Staircase` draws any staircase and holds `glue`, `Drawing(Staircase)` draws a square and holds `>>` and `@`, no picture changed
