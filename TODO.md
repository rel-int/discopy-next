Coding task in rel-int/discopy-next, a Python string-diagram library: port our open PR #1252 (branch `amp/1202-hypergraph-section`, closes #1202) to the renames of #1295, which merged into `main` at 1335a4e13 on 2026-12-22T12:07Z. #1295 renamed `discopy.cmap.CMap` → `discopy.combinatorial.Map` (each level's `CMap` is now `Map`), `discopy.frobenius` → `discopy.hypergraph` and the old `discopy.hypergraph` → `discopy.cospan.hypergraph`. #1252 changes `discopy/cmap.py` and `test/cmap.py`. Its point: a state can go in several gaps of the cut, so `CMap.gaps`/`CMap.steps` return every option and `sweep` backtracks, letting located diagrams decode (`ribbon.Diagram.hypergraph_section`).

Merge origin/main into the branch (no rebase, no force push), carry its changes into `discopy/combinatorial.py` and its test file (find where `test/cmap.py` went), and port every old name in its diff: doctests, the changelog fragment, docstrings. Grep the diff against main for `cmap`, `CMap`, `frobenius` and old `hypergraph` paths. Keep the behaviour unchanged.

- [x] merge origin/main, carry the change into `discopy/combinatorial.py` and `test/combinatorial.py`
- [x] port the old names in the diff: doctests, changelog fragment, docstrings
- [x] targeted tests: combinatorial tests and doctests, ribbon `hypergraph_section`, pflake8, ruff, ty
