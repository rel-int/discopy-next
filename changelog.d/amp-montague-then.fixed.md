A `montague.Lexicon` composes with a lexicon out of formulas, e.g. one naming
the Lean type of each sort and the Lean declaration of each constant, which
gives a lexicon from English straight to Lean, and the result composes again,
as does any functor given by a function that returns terms; it raised a
`TypeError` ([next#1385](https://github.com/rel-int/discopy-next/pull/1385)).
