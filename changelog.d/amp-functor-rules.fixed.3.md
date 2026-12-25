The composite of two functors sends a generator that the first maps by default to its image
under the second, `(F >> G)(f) == G(F(f))`: `Functor.then` kept a dictionary on the keys of the
first, so the second never saw it. The maps of a composite are now a `cat.Composite`, the flat
tuple of its factors, which is equal to another whenever the factors are, whatever the
brackets, evaluates back from its `repr` and serialises as its factors, unless those of the
second functor are empty dictionaries
([next#1183](https://github.com/rel-int/discopy-next/issues/1183),
[next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
