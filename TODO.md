# TODO

> another thought: the autoformalisation should contain the maths formalised into Lean but also the knowledge about the maths formalised as peirce.gamma diagrams with constants for the different Lean objects being formalised, the comments about them, the open problems, the different papers and who proves what citing whom, etc.

> the autoformalisation goes as a span: concrete < abstract > formal

> so the informal sentences, e.g. explaining the maths or the previous literature, have an abstract parsing but their formal image is vacuous (just a sorry)

> make it many sorted from the start

(toumix, 2026-12-22)

The scripts behind the design note for the call of 23 December. They are throwaway: nothing in `discopy/` changes, and this pull request is not meant to merge.

- [x] the example of ZW (arXiv:1709.08086) and NPR (arXiv:2505.05306) as facts and diagrams, hand-built
- [x] one abstract term sent to English, to Lean and to a `peirce.gamma` diagram
- [x] the example with a sort each for people, papers, theorems, declarations and calculi
- [x] proposition 8 of Spinoza's Ethics from its stored parse to a diagram, on next#1354
- [x] "says" as a constant on propositions against the `Tell` bubble, on next#1354
- [x] a claim of a Lean docstring drawn with `Say`, on next#1376
- [ ] after the call: replace this by the library change the team picks, or close it
