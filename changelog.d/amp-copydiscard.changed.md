`discopy.markov` is `discopy.copydiscard`, and so are the modules built on
it: `closed`, `feedback`, `feedback.closed`, `dataflow` and `linear` each
have a `copydiscard` module in place of their `markov` one. Each old module
is a deprecated alias, so a tree or a pickle saved under it still loads
([next#1063](https://github.com/rel-int/discopy-next/pull/1063)).
