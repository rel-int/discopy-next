**Breaking**: a daggered box and a box of `args` are mapped by a rule like any other, so that
`Box.fold` is the rule a functor preserves or else `ar_map`: `DaggerCategory.daggering`, which
replaces `DaggerCategory.has_dagger`, and `BubbleCategory.bubbling`, the rule of the new
`abc.BubbleCategory`, with `Box.label` and `Arrow.label` for what a bubble keeps, restated for the
cut of an existential graph by `peirce.alpha.CutCategory`, whose boundary is the
`peirce.alpha.Negative` of that of its argument. A category whose dagger depends on a parameter
declares `daggering` inapplicable, e.g. `interaction.Compact[python.Function]`, as does a dataflow
hypergraph of copies, and a rewrite declares `bubbling` inapplicable, its bubble being that of its
domain and codomain. A box that concludes a rule the codomain lacks has no default image: a
dictionary gives it or the functor raises a `TypeError`, e.g. a daggered box into Python
functions, which was a `KeyError`, and a bubble into a drawing, which a dictionary functor drew by
itself. The `strategy` of a free category derives its terms by these two rules too, so it draws
daggered boxes and bubbles: `strategy(within=X)` for the level `X` of the category, e.g.
`MonoidalCategory`, draws the terms it drew before
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
