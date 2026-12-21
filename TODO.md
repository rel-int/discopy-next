> Breaking change in discopy: rename the module `discopy.frobenius` to `discopy.hypergraph`, and move the current `discopy.hypergraph` to `discopy.hypergraph.cospan`. Update every import, cross-reference, docs page, notebook and test accordingly, and document the break in the changelog for the next release. No compatibility shims unless something forces one; say if it does. Do the work yourself, don't spawn other threads. Reply to thread T-01a29a3e-b1a0-71f0-903d-2d9a242766e6 when done with what changed and anything that broke.

- [x] Move discopy/frobenius.py to discopy/hypergraph/__init__.py and discopy/hypergraph.py to discopy/hypergraph/cospan.py, with no alias
- [x] Update every import, cross-reference, repr and factory name in discopy/, test/, proptest/, benchmark/ and the fixtures
- [x] Update the docs: API index, architecture table, doctest pictures, notebooks, and an ADR for the rename
- [x] Add a changelog.d fragment documenting the break
- [WIP] @T-5d0808fd-01fe-40e1-b9e8-d5b0b38e2121-2026-12-21 20:28 Run the checks of CONTRIBUTING.md's Run the unit tests and the affected notebooks
- [WIP] @T-5d0808fd-01fe-40e1-b9e8-d5b0b38e2121-2026-12-21 21:14 Move the cospans to discopy.cospan.hypergraph instead (toumix), and drop the __init__ import-order change if no longer needed
- [WIP] @T-5d0808fd-01fe-40e1-b9e8-d5b0b38e2121-2026-12-21 21:14 Rename discopy.cmap.CMap to discopy.combinatorial.Map, the module and the class (toumix)
