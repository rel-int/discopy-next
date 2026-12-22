> gottfried-wilhelm's review of 2026-12-22 (https://github.com/rel-int/discopy-next/pull/1343#pullrequestreview-6468944079):
>
> > rename is clean, but 4 tests break. not ready.
> > - `discopy/drawing/string.py::Diagram.then` doctest: `AttributeError: type object 'Diagram' has no attribute 'from_box'`
> > - `test/drawing/string.py::test_a_drawing_reads_back_from_its_repr`: `TypeError: Diagram.__init__() got an unexpected keyword argument 'boxes'`
> > - `test_a_drawing_reads_back_its_boxes_drawing_attributes`: same TypeError
> > - `test_a_coloured_drawing_reads_back_from_its_repr`: `NameError: name 'Diagram' is not defined`
> > nits: `permutation_box` imports `symmetric.Diagram` inside `Diagram`; unreleased fragments still say `Drawing`; the ADR's status should say the rename alone is carried out by next#1343

- [WIP] @T-4b5bff25-2299-4059-88e8-198cd8caa75c-2026-12-22 21:39 the then doctest draws with string.Diagram, not a shadowing monoidal.Diagram
- [WIP] @T-4b5bff25-2299-4059-88e8-198cd8caa75c-2026-12-22 21:39 string.Diagram's repr reads string.Diagram(...), and the repr tests eval it with string in scope
- [WIP] @T-4b5bff25-2299-4059-88e8-198cd8caa75c-2026-12-22 21:39 nits: permutation_box imports symmetric as a module, unreleased fragments say string.Diagram, the ADR status names the rename alone
- [WIP] @T-4b5bff25-2299-4059-88e8-198cd8caa75c-2026-12-22 21:39 run test/drawing/string.py and the doctests of string.py with the extras they need, and correct the PR description
