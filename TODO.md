> Review round from cubic-dev-ai on #1097 (review 6300330394):
>
> 1. discopy/karoubi.py:239 [P2] The plain Karoubi envelope exposes `Ty.__matmul__`, but this line calls `cat.Arrow.tensor`, which does not exist.
> 2. discopy/testable.py:404 [P2] `object` accepts arbitrary callable values, but this observer invokes every callable with every sampled object. A valid output such as `len` therefore raises on `None`, so `Extensional(f, f)` can crash.
> 3. test/karoubi.py:33 [P3] This assertion only checks that the tensor is non-empty, so it passes for any wrong product.
> 4. discolean/DisCoLean/Karoubi.lean:11 [P3] The docstring names the category `Retracts R`, but the declaration is `Retracts U`.

- [WIP] @T-56502f57-2026-12-11 14:27 karoubi.py:239 the tensor of objects of a category with no tensor
- [WIP] @T-56502f57-2026-12-11 14:27 testable.py:404 callables of object that reject a sampled value
- [WIP] @T-56502f57-2026-12-11 14:27 test/karoubi.py:33 check the tensor of relations, not only that it is non-empty
- [WIP] @T-56502f57-2026-12-11 14:27 Karoubi.lean:11 Retracts U in the docstring
