> Fix #1346: an abstraction applied to an abstraction does not evaluate back from its str, since `Formula.__call__` reads the sort of a Python function's variable from the `cod` of a `Kappa`, which is its body's.

- [ ] `__call__` reads the sort from the `Lambda` a `Kappa` applies as
- [ ] Regression and changelog fragment
