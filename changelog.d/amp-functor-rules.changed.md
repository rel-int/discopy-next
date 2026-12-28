A box of plumbing is a `monoidal.Plumbing`, mapped by the one `Plumbing.fold`: a functor that
preserves the rules of its `level` sends it to the image of its generators, see
`Cospan.to_generators`, and any other reads it off `ar_map`. `cat.Functor.level` names the
free category whose rules the functors of a class preserve and `Functor.preserves` says
whether a functor preserves those of an abstract base class, in place of each box testing the
class of the functor ([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
