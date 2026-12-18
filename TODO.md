# TODO

> changes requested, one regression. [...]
>
> blocking:
> - `termwise` hashes every term of a sum (`discopy/rewrite.py:2031`), and now base `rewrite.Equation` uses it (`:2075`). so a sum of boxes with array data breaks `Equation`, which worked on main [...] please keep it working without hashing: e.g. when the images are not hashable, match the terms pairwise by `==` (multiset as list, remove each match). add this case as a test.
>
> not blocking:
> - no law ties dagger to sum [...] a `dagger_additivity` axiom on `CMonCategory` [...] or an issue if it waits on #1211 (designated dagger signature).
> - `test/testable.py:322` now asserts `cat.Arrow.dagger_involution not in once` [...] fine if on purpose, just say so.
> - `cartesian.py:29`, `cocartesian.py:29`, `comarkov.py:41`, `markov.py:62`: merge `termwise` into the `from discopy.cat import category, kappa_calculus` line below.
> - `hypergraph.py:2069`: comment, STYLE says no comments; the test name already says why.

(gottfried-wilhelm, review 6410337022 on #1256)

- [ ] `termwise` matches unhashable images pairwise by `==`, with a test of sums of boxes with array data
- [ ] `dagger_additivity`: an issue, as it waits on #1211
- [ ] answer on `dagger_involution` in the once matrix
- [ ] merge the `termwise` imports
- [ ] drop the comment in `hypergraph.py`
