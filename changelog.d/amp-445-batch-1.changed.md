A box's drawing attributes belong to it: its `repr` and `to_tree` carry those
it was given beyond what its constructor sets, `monoidal.Box.drawing_attributes`,
so a drawing's `repr` reads back its bubbles and wires (S1-18 of
[next#445](https://github.com/rel-int/discopy-next/issues/445), [next#1039](https://github.com/rel-int/discopy-next/pull/1039), #942); a `Sum`
is one box, with no `__iter__` or `__len__` over its terms, which `.terms`
gives (S1-11), so its `normal_form()` and `depth()` no longer fail.
