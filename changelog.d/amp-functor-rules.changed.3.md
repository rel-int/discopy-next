The head, the tail and the followed-by of a dataflow category are rules, `heading`, `tailing`
and `following` of `DataflowCategory`, which a `Head`, a `Tail` and a `FollowedBy` conclude,
and the dagger of a `FollowedBy` the rule `inverse_following` of the new
`DataflowCategory.followed_by_inverse`, the dagger by default and the identity of a stream. A
dataflow functor maps them by the fold, and into a category with none raises the `TypeError`
of a missing rule in place of an `AxiomError`. `messages.NO_DATAFLOW` is removed
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
