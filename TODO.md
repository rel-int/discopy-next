> Reorganise the API docs in discopy-next:
>
> - Create a new API section page `docs/api/utils.rst` titled "utils" and add it to the "Reference API" toctree in `docs/index.rst`. It holds `testable`, `lean`, `utils` and `config`.
> - Move `testable` and `lean` out of `docs/api/syntax.rst`, and move the trailing `utils` / `config` autosummary block there into the new page too. Adjust the intro sentence of syntax.rst ("and the property tests that check their axioms") so it no longer claims to cover them.
> - In `docs/api/syntax.rst`, put `cmap` before `hypergraph`.
>
> Build the docs to check nothing breaks (no new warnings, cross-references to those modules still resolve).

- [x] Add docs/api/utils.rst with testable, lean, utils and config, in the Reference API toctree
- [x] Take them out of docs/api/syntax.rst, fix its intro, put cmap before hypergraph
- [x] Build the docs: no new warnings, cross-references resolve
- [x] Architecture table: closed.monoidal and rigid to the cat row, pivotal alone, a feedback.closed cell with its picture, comarkov and feedback.comarkov out, syntax.rst prose fixed (follow-up request from the coordinating thread)
