> > **Should I open the first pull request now, with `double.py`, the side wire, `above` and `beside`, and the defaults for the open decisions?**
>
> yes make sure you don't edit the baselines, e.g. make sure you reproduce the behaviour where the wires of a box are aligned with that of its arguments: these should be "boxes" with wires on four sides
>
> Design: [Double categories in DisCoPy](https://ampcode.com/artifacts/double-categories-in-discopy-37e38750-79ed-4243-a1c4-e5a36b1f37d9).

- [x] `discopy/double.py`: the `Side` wire and the level, with `square`, the four sides of a square-shaped boundary, `above` and `beside`
- [x] `test/double.py`: interchange of a 2×2 grid, units, refused composites, a slice that is not a square
- [x] docs API entry and a changelog fragment
- [x] run the gates of "Run the unit tests" with next-checks
- [x] file the drawing refactor as an issue: a box as its corners and ports, ports as boxes with wires on four sides so that the wires of a box align with those of its arguments, and no baseline in `docs/_static` edited, filed as #1297
- [ ] @toumix confirms the new public names on #1296: `Proarrow` and `sides` confirmed; `square`, `beside`, `above` open (open decisions of #1297); `double.monoidal.Wire(..., is_horizontal=False)` confirmed 2026-12-22, its flag moving to `monoidal.Wire` with `is_flip` once #1300 merges; `is_horizontal(x)` open
- [x] restructure into the package `discopy.double` with `double.monoidal`: `Box` for `square`, `then` (`>>`) for `above`, `tensor` (`@`) for `beside`, per toumix's ruling
- [ ] @toumix rules on the open choices of the restructure (pinwheels, `Diagram.id`, `Functor`, the 2-category) and the names in the table of next#1296
- [x] rework per toumix's pinwheel ruling: any slice of one diagonal is a `Diagram`, `is_square`, the `diagonal` flag with NE checked
- [x] toumix's rulings: `Diagonal` (NE-SW, NW-SE), `flip`, same-diagonal check
- [x] toumix's staircase ruling: `Vertical`, `Horizontal`, `Staircase`, a `Diagram` is always a square
- [x] toumix's wire ruling: one `Wire` with `is_horizontal` for `Vertical` and `Horizontal`
- [x] toumix's type ruling: `double.monoidal.Ty` of `Wire`s only, vertical by default, foreign wires refused, no `is_horizontal(x)`
- [WIP] @T-e60427ae-2026-12-22 20:01 toumix's naming ruling: `Staircase` for the level holding `Diagram.inside` (was `Slice`), `Layer` for its layers (was `Staircase`)
