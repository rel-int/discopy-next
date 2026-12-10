In rel-int/discopy-next, on next `main` (now including #1052, merged as e97becff), tighten how `cat.Functor.__call__` checks its argument and fix the call sites that pass the wrong domain.

Background: #1052 left two checks at the end of `cat.Functor.__call__` (around lines 1879–1880): `assert_isinstance(other, self.dom)` inside the `not issubclass(self.dom, Arrow)` branch, then `assert_isinstance(other, Arrow)`. Its first attempt, `assert_isinstance(other, self.dom)` for every domain, broke `dataflow` because `dataflow.symmetric.Diagram.to_stream` builds `self.Functor(ob, ar, dom=type(self), cod=cod)`. On `f.head.to_stream()`, `self` is a `Head` box, so the functor's domain became `Head` and it then recursed on the wrapped `Diagram`.

toumix's call: the check should be `assert_isinstance(other, self.dom.ar)`. In `abc.Category`, `ar` is the level of the hierarchy a class belongs to: a class decorated with `@category` sets it to itself, so a box's `ar` is its diagram category, and `Head.ar` is the dataflow `Diagram`.

What to do:
- In `cat.Functor.__call__`, replace both checks with a single `assert_isinstance(other, self.dom.ar)` that applies to every domain.
- `to_stream` should pass `dom=self.ar` instead of `dom=type(self)`. Search the library for other functors built with `dom=type(self)` or similar, where the intent is the category `self` lives in, and fix those the same way.
- The stricter check may reject functors that are called on arrows from a lower level than their `dom`. If the full suite or the property tests turn up such cases, fix the call site when its domain is simply wrong. If a case looks intentional, stop and report it rather than loosening the check.
- Add regression tests for `f.head.to_stream()` and `f.tail.to_stream()`, and for the error when a functor is called on an arrow outside `self.dom.ar`.

- [ ] one `assert_isinstance(other, self.dom.ar)` in `cat.Functor.__call__`
- [ ] `to_stream` builds its functor on `self.ar`, and no other functor is built on `type(self)`
- [ ] the full suite and the property matrix pass under the stricter check
- [ ] regression tests for `f.head.to_stream()`, `f.tail.to_stream()` and the error
