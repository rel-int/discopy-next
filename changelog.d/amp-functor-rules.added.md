`feedback.monoidal.Functor` takes a `delay_map`, the natural unitary isomorphism from the delay of its
codomain after the functor to the functor after the delay of its domain, given by its component at
each generating wire, which needs a dagger, and the identity by default: the image of a delayed wire is the codomain of
that component, and the functor preserves the wait, the delay and the feedback up to it, see
`feedback.monoidal.Functor.transformation` and `cat.Functor.conclude`. A dataflow functor takes none
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
