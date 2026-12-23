> implement the back and forth between our staircase representation and their decomposition in terms of above, below and pinwheels then ask the discolean space to take care of proving its correctness formally

> printing a double diagram should print such an expression so that we get the appropriate eval(str(f)) == f property tested

> there might be a problem with boxes of non-squared shape?

> no I want to implement the composition at the level of partial double diagrams with the an optional keyword of then and tensor, so that we can indicate the coordinates at which a staircase fits into another

> so every rectangular tiling can be decomposed as above, below and pinwheels, what about parallelogram polyominos?

> let's do it axiom-driven and define an abc StaircaseCategory such that our construction is the free such category on a given double category or on an arbitrary staircase signature, then prove the free-forgetful adjunction in lean

toumix, 2026-12-23, in the discopy-double Space.

- [x] `abc.StaircaseCategory` and its laws, stacked on #1342
- [x] `double.monoidal.Partial`, its laws in the property matrix
- [ ] tests of the decomposition: every small tiling, both pinwheels, the 7-tile arrangement, empty sides, both diagonals
- [ ] `eval(str(f)) == f` for layers of several boxes: toumix rules
- [ ] @toumix confirms the public names
- [ ] tell the axioms, drawing and #1296 threads what changes for them
