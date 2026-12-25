An object folds itself as a box does, with `fold(functor)`: an adjoint, an exponential, a
product, a delayed wire, a bang, a head or a tail gives its image under a functor that preserves
its structure and is a generator to any other, where each class of functors tested for it in its
`__call__`. A subclass of `Ob` or `Box` with structure of its own overrides `fold`
([next#PRNUM](https://github.com/rel-int/discopy-next/pull/PRNUM)).
