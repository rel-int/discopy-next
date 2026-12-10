`abc.MonoidalCategory` is an `abc.Precategory`, whose `whisker(left=, right=)` whiskers a morphism
by objects. `Rewrite.whisker(left=f)` composes a diagram `f` before a rewrite of diagrams, whereas
`f @ rewrite` tensors it beside, and whiskering by a cell of higher dimension raises `TypeError`.
`quantum.channel.CQ` and `stream.Ty` subclass `abc.Monoid`, so their `then` is their tensor, and
`stream.Ty.ob` is `NoneType`. A box writes a `data` that is an arrow as its tree, and a `data` dict
whose factory names an arrow is read back as one, so a user dict that names an arrow and is not
its tree no longer reads back
([next#1048](https://github.com/rel-int/discopy-next/pull/1048)).
