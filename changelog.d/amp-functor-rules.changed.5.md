`Functor.requires` is derived, a tuple of abstract base classes: what the functors above
require and the level of each rule of the domain, see `Functor.levels`, and
`Functor.admits(cod)` says whether a category subclasses each of them, which is what the
constructor and `Functor.below` check. Twelve classes no longer declare it,
`closed.copydiscard` among them, which now requires a closed category and a Markov one, and
the ten that still do say what their rules cannot: a level of axioms, e.g. `compact`, a
level with no rule yet, e.g. `linear`, or a functor that is partial on purpose, e.g.
`lambek.pregroup` ([next#1167](https://github.com/rel-int/discopy-next/issues/1167),
[next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
