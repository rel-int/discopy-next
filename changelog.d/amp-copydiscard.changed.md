`discopy.markov` is `discopy.copydiscard`, and so are the modules built on
it: `closed`, `feedback`, `feedback.closed`, `dataflow` and `linear` each
have a `copydiscard` module in place of their `markov` one, see
`docs/adr/2026-12-10-markov-is-copydiscard.md`. Each old module is a
deprecated alias for one release, so a tree or a pickle saved under it still
loads.
