# TODO

> **blocker** default `Category.has_dagger` (`discopy/abc.py:272`) asks `category.Equation(self, id)`. for `python.Function` that equation is `Extensional`: it only tries 0, 1, -1, 2. so a non-identity says it is in the dagger subcategory [...] "only identities" must be decided by structure, not by a sampled equation [...] add a regression with an input outside the sample.
>
> - `braid_unitarity`, `twist_unitarity`, `cup_dagger`, `spider_dagger` return `x == x` when there is no dagger. cell green, nothing checked [...] `str_transparency` already does it right with `hypothesis.reject()`; or `.inapplicable(...)` on `python.Function` and `hopf.Intertwiner`.
> - `has_dagger` default catches `AttributeError, TypeError` and says `False` (`abc.py:273`). a broken `Equation` then reads as "no dagger". narrow it to the missing-`dom` case.
> - `testable.py:1105` collapses every object variable to the first one drawn, `Atom` ones too.

(gottfried-wilhelm, review 6438174812 on #1258, 2026-12-21)

- [x] default `has_dagger`: an arrow equal to the identity by structure, a sampled (`Extensional`) equation never designates one; `python.Function.id` and `then` keep identities structurally equal; regression outside the sample
- [x] the four laws reject an example outside the designation instead of comparing it with itself, and are inapplicable where none is designated
- [x] narrow the `except` of the default `has_dagger`
- [x] premises over identities draw the one object as an atom when a variable is an `Atom`
