**Breaking**: a daggered box is mapped by a rule like any other, so that `Box.fold` is the rule a
functor preserves or else `ar_map`: `dagger` is a rule of `Category`, declared on the operation as
`then` is, whose premise is a morphism with `has_dagger`.
A category whose dagger depends on a parameter declares `rules["dagger"]` inapplicable, e.g.
`interaction.Compact[python.Function]`, as does a dataflow hypergraph of copies. A box of `args`, a
bubble, concludes the rule of its own class when it has one, e.g. a `Curry`, a `Feedback` or a
`linear` `Bang`, which concludes `bang`, now a rule of `ComonadCategory`, and is otherwise a
generator indexed by its args: a functor no longer sends a bubble to the bubble of the images of its
args, a law that most bubbles break, e.g. the cut of an existential graph or a tensor
`Elementwise`, but reads it off `ar_map`, rebuilds it on the image of its boundary into a codomain
of its class with the same args, or sends it to a box of its name, e.g. a dictionary into drawings
gives the drawing of a bubble. A box that concludes a rule the codomain lacks has no default
image: a dictionary gives it or the functor raises a `TypeError`, e.g. a daggered box into Python
functions, which was a `KeyError`. The `strategy` of a free category derives its terms by these
rules too, so it draws daggered boxes: `strategy(within=X)` for the level `X` of the category, e.g.
`MonoidalCategory`, draws the terms it drew before
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
