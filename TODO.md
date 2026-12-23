> we also need to extend this to plumbing other than identities, starting with staircase shaped permutations

(toumix, 2026-12-22, on #1344.) Stacked on #1344, the drawing of staircases.

- [x] `discopy.double.symmetric`: staircases whose plumbing can be a `Permutation`, with the squares made of them
- [x] draw a permutation in the region between its two staircases: a wire straight when it can be, two wires crossing once if swapped and else not at all
- [x] both diagonals, coloured regions
- [x] tests, doctests, reference, changelog, gates
- [x] @toumix confirms the look ("yes look is amazing", 2026-12-23)
- [ ] @toumix confirms the new public names

> drawings shouldn't need a notion of equality (it would be isotopy) only diagrams do and double diagrams should reuse that of the 2-category
> I recommend making drawing associative with respect to the composition of the staircases in the underlying 2-category diagram, i.e. don't layout the whole thing from scratch every time, define an associative composition that takes two staircases, makes enough space for the wires to align before gluing them

- [x] `Drawing.glue`: make space on the shared staircase, then glue, associative on the nose, in place of the global layout
- [x] `>>` and `@` of squares from it, no equality of drawings
- [x] tests on coordinates, pictures redrawn and checked, docs

> yes drawing gets its own Staircase

- [x] `drawing.double.Staircase` draws any staircase and holds `glue`, `Drawing(Staircase)` draws a square and holds `>>` and `@`, no picture changed
