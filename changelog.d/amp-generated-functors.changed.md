The `Functor` of a level is built by its factory unless the level has something its rules cannot
say: 22 classes are no longer written, e.g. `symmetric.Functor` and `compact.Functor`, which are
imported and called as before. Their method resolution order follows that of the diagrams, so
that `compact.Functor` lists `ribbon.Functor` before `closed.symmetric.Functor`
([next#PRNUM](https://github.com/rel-int/discopy-next/pull/PRNUM)).
