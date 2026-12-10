> CI on #1052: `test (3.14)` failed on `test/dataflow/symmetric.py::test_up_to_streams_tells_apart_what_the_laws_identify` (`TypeError: Expected dataflow.symmetric.Tail, got dataflow.symmetric.Diagram instead`) and `test/testable.py::test_canonical_instances` (`TypeError: Expected dataflow.markov.Head, got dataflow.markov.Diagram instead`); `proptest` failed on `dataflow.markov.Diagram.*` and `dataflow.symmetric.Diagram.*` with the same `TypeError`.
>
> cubic-dev-ai[bot] review #6286349947 (`discussion_r4877614261`):
> `discopy/grothendieck.py:661`: [P2] `Simple` accepts an `inside` morphism from a different parameterized category because `assert_isinstance` strips `category`'s generic parameter. Use `assert_exact(self.inside, self.category)` so `Simple[Matrix[int], ...]` cannot contain a `Matrix[float]` arrow.

- [x] discopy/cat.py:1878 keep assert_isinstance(other, Arrow) for Arrow domains so dataflow to_stream works
- [WIP] @T-f10388ce-2026-12-10 19:11 discopy/grothendieck.py:661 use assert_exact(self.inside, self.category) in Simple.__post_init__
