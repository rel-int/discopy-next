`abc.MonoidalCategory` is an `abc.Precategory`: `whisker(left=, right=)` whiskers a morphism by
objects, the classmethod `whisker(other)` of `MonoidalCategory`, `ColouredMonoid` and
`monoidal.Layer` is removed, and `Rewrite.whisker` takes `left` and `right` only, a cell one
dimension down composed, a lower one whiskering each layer, so that `above=f` is now `left=f`
and a diagram tensored beside a rewrite is `f @ rewrite`. A box writes a `data` that is an
arrow as its tree
([next#1048](https://github.com/rel-int/discopy-next/pull/1048)).
