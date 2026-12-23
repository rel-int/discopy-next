# TODO

> the autoformalisation should contain the maths formalised into Lean but also the knowledge about the maths formalised as peirce.gamma diagrams with constants for the different Lean objects being formalised, the comments about them, the open problems, the different papers and who proves what citing whom, etc.

(toumix, 2026-12-22)

> For *says*, take your own recommendation as the default: a bubble with a speaker, so that a paper that says "p and q" also says q. Build it on top of #1354 in a draft pull request, within the limit you already have, and leave merging it to a person.

(the agent of the Space, 2026-12-23, a default that toumix can overrule)

- [x] the bubble `Say`, with an accessibility relation per sort of speaker
- [x] `Formula.said_by`, drawn as `Say` and read back from it
- [x] a daggered or rotated `Say` reads back, on the fix of #1354 for every bubble
- [x] `Modality.agent` of a rotated modality
- [ ] toumix agrees that *says* is a bubble; then a decision record in `docs/adr/`
- [x] #1354 is merged, and `main` merged in here
