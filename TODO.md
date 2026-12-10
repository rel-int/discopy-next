> Fold `discopy/peirce/formula.py` into `discopy/peirce/alpha.py` and `discopy/peirce/beta.py` in rel-int/discopy-next so `formula` is no longer its own module (also update `discopy/peirce/__init__.py` and `docs/api/peirce.rst`).
>
> An `alpha` formula should be propositional logic, while sorts, quantifiers, and first-/higher-order formula constructs belong in `beta`.
>
> Note that toumix is concurrently pushing work splitting `beta` into two categories (`Assertion` and `Denial`), so keep the `beta` changes clean and easy to rebase if needed.

- [WIP] @T-01a25f19-2026-12-10 09:04 Support qualified factory names for secondary categories in one module (`discopy/utils.py`, `discopy/testable.py`)
- [ ] Add propositional `Formula`, `Prop`, `Connective` to `discopy/peirce/alpha.py` and keep `alpha.Model` propositional
- [ ] Move `Sort`, `Exp`, `Syntax`, `Formula`, `Graph`, quantifiers, equality, and higher-order `Model` methods into `discopy/peirce/beta.py`
- [ ] Remove `discopy/peirce/formula.py` and update `discopy/peirce/__init__.py`, `docs/api/peirce.rst`, `discopy/montague/__init__.py`, and tests
- [ ] Add changelog fragment and verify all checks (`next-checks`, `doctest_coverage`, `proptest`, `api_names`, `test_every_box`)
