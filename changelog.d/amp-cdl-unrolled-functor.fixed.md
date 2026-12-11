The categorical deep learning notebook ties the weights of an unrolled stream
with a functor of the category under the streams, `symmetric.Functor`, since
the unrolled diagram has no feedback: `feedback.symmetric.Functor` raised a
`TypeError` on it once a functor checks its argument against `dom.ar`
([next#1071](https://github.com/rel-int/discopy-next/pull/1071), after
[next#1062](https://github.com/rel-int/discopy-next/pull/1062)).
