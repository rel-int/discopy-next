`Functor.requires` is derived, a tuple of abstract base classes: what the functors above
require and the level of each rule of the domain, see `Functor.levels`, and
`Functor.admits(cod)` says whether a category subclasses each of them, which is what the
constructor and `Functor.below` check. Twelve classes no longer declare it, and the eleven
that still do say what their rules cannot: a level of axioms, e.g. `compact`, a level with
no rule yet, e.g. `linear`, or a functor that is partial on purpose, e.g. `lambek.pregroup`.
A functor into a category that lacks a rule of its domain now raises at construction, where
a dataflow functor into Python functions or a network functor into a category with no merge
raised at the first box it could not map: use `Functor.below(cod)` there
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
