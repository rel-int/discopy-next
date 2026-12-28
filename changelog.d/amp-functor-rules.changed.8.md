`Declaration.annotations` evaluates the annotations of a function once for each category, by
the new `Declaration.evaluate`, and returns a read-only mapping, where it evaluated them at
every call: `Rule.fold` reads them for each box that a functor maps by its rule
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
