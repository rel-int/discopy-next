> New ruling from toumix, relayed by https://ampcode.com/threads/T-01a2615e-406a-71e6-a4c5-96e028b8e986:
>
> > add `markov` back as a real module, the free Markov category, i.e. copy-discard where discard is natural. Its classes subclass those of `copydiscard`. Give its Diagram a method for the normalisation algorithm that removes discarded boxes: any box whose outputs all end up discarded is deleted along with its discards. Repeat that until nothing changes, so two diagrams equal in a Markov category get the same normal form.
> >
> > That replaces the deprecated `discopy.markov` alias. Decide how old pickles and trees that used `markov` still load, and say in your reply what you chose. If the `feedback`, `closed` and other `markov` aliases should get real Markov versions too, propose that rather than doing it. Add the module to docs/api/syntax.rst and the architecture table, with discard naturality (`f >> Discard = Discard`) as its picture, and add tests and property tests for the normal form. Update the ADR to match.
>
> And cubic-dev-ai's review of 9a77934 (29 threads): old `*.markov` trees do not load in a fresh process since no package imports the alias modules; the aliases break star imports without `__all__`; tests dropped the alias names from their parametrisations; leftover "Markov" prose in `proptest/corpus/hypergraph.py`, `feedback/biproduct.py`, `neural/network.py`, `examples.md`, `dataflow.copydiscard.MarkovDiagram` and `proptest/test_strategies.py`'s `MARKOV`; stale line numbers in `.github/vulture_whitelist.py`; the ADR status format, and the ADR and changelog fragment saying every old name goes to `copydiscard` when `markov.Merge` goes to `comarkov`.

- [WIP] @amp-T-01a2617e-2026-12-10 20:38 `discopy.markov`: the free Markov category over `copydiscard`, with `Diagram.remove_discarded` and an `Equation` up to it
- [ ] old trees and pickles: `markov.*` load as the new module, the nested `*.markov` aliases imported by their packages, `__all__` on each alias
- [ ] tests and property tests of the normal form, the alias tests in a fresh process
- [ ] `docs/api/syntax.rst`, the architecture table and its picture of discard naturality
- [ ] ADR and changelog fragment, with the `markov.Merge` exception
- [ ] cubic's prose and naming findings: corpus, biproduct, network, examples, `MarkovDiagram`, `MARKOV`, vulture whitelist lines
- [ ] checks, then reply on every thread
