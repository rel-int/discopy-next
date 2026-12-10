> extend discolean with the formalisation of the documentation headline for discopy.peirce.beta: 'Diagrams are a sound and complete axiomatisation of first-order logic' with its bobcat parsing to their evaluation as a Lean theorem

- [WIP] @T-86721a08-2026-12-10 10:40 `discolean/DisCoLean/Peirce/Beta`: the diagrams of NPR (arXiv:2401.07055), white and black, their relational semantics, empty domains included, and the derivations of the laws of `beta.NPR`
- [ ] soundness: every derivation holds in every model
- [ ] the headline parsed by Bobcat, read by `montague.Lexicon`, printed as a Lean statement and proved in `Statements/Peirce.lean`, with a test that the printed and the proved statement agree
- [ ] the evaluation's gaps said in the docs: the Bobcat derivation needs `conjoin`, a bare plural reads as an existential
- [ ] completeness, or one question to toumix on how
- [ ] changelog fragment, `discolean/README.md`, the checks of CONTRIBUTING.md
