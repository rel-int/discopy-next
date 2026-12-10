> Ruling from toumix: rename the `markov` module to `copydiscard`, and remove the caveats in its docs (the docstrings and API docs that hedge about the name or about which Markov-category laws hold).
>
> Apply the rename consistently: `discopy/markov.py` and the modules built on it such as `feedback.markov` and `closed.markov`, imports, tests, doctests, Lean export, notebooks, docs/api/syntax.rst and the architecture table in docs/architecture.py. If the repo keeps deprecated aliases for renamed APIs, keep `discopy.markov` as a deprecated alias in the same way. Otherwise, drop it.
>
> PR https://github.com/rel-int/discopy-next/pull/1056 (branch amp/api-utils-page) is reorganising the same docs pages and the architecture table, so start from it or rebase on it once it merges, to avoid conflicts.
>
> Do the work yourself and run the tests and docs checks. Then reply to thread T-01a2615e-406a-71e6-a4c5-96e028b8e986 with what changed and which caveats you removed.

- [x] rename `markov` to `copydiscard` in `discopy`, `closed`, `feedback`, `feedback.closed`, `dataflow` and `linear`, with their tests, corpus and pictures
- [x] imports, doctests, notebooks, `docs/api/syntax.rst` and the architecture table
- [x] remove the caveats: the gs-monoidal hedge of the module docstring and "neither is assumed natural" in its terms
- [x] keep each old module as a deprecated alias, as `discopy.traced` is
- [x] the Lean export is unchanged: `python -m discopy.lean` names the abstract classes only
- [x] ADR and changelog fragment
- [x] lint, ty, vulture, tests and docs build
