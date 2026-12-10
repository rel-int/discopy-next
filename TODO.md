> Fold `discopy/peirce/formula.py` into `discopy/peirce/alpha.py` and `discopy/peirce/beta.py` in rel-int/discopy-next so `formula` is no longer its own module (also update `discopy/peirce/__init__.py` and `docs/api/peirce.rst`).
>
> An `alpha` formula should be propositional logic, while sorts, quantifiers, and first-/higher-order formula constructs belong in `beta`.
>
> Note that toumix is concurrently pushing work splitting `beta` into two categories (`Assertion` and `Denial`), so keep the `beta` changes clean and easy to rebase if needed.

- [ ] Support qualified factory names for secondary categories in one module (, )
- [ ] Add propositional , ,  to  and keep  propositional
- [ ] Move , , , , , quantifiers, equality, and higher-order  methods into 
- [ ] Remove  and update , , , and tests
- [ ] Add changelog fragment and verify all checks (, , , , )
