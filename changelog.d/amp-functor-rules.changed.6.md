**Breaking:** a functor into a category that lacks a rule of its domain raises a `TypeError`
when it is built, where the constructor checked one abstract base class and the missing
structure surfaced at the first box that needed it, or never: a `feedback.symmetric.Functor`
into `symmetric.Diagram` was built and sent a `Feedback` to a nameless box. The functors of
two levels now require both: every `feedback.X` and `traced.X` a trace beside `X`,
`closed.symmetric` and `linear.symmetric` a symmetry, `linear.copydiscard` a
`LinearCategory`, the `dataflow` functors a `DataflowCategory` and `neural.network` a
`ComarkovCategory` and a trace. To map diagrams into a category of a lower level, build the
functor with `Functor.below(cod)`, which reads the boxes of the other level off `ar_map`
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
