The composite of two functors sends a generator that the first does not list
through both of them, where it sent it to its default image and never asked
the second: `(F >> G)(x) == G(F(x))` for every `x`. Unless the second functor
lists nothing, the dictionaries of such a composite are
`discopy.utils.Composite`, which keep the factors, so it has no tree
([next#1384](https://github.com/rel-int/discopy-next/pull/1384)).
