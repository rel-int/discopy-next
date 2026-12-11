> toumix wants a new module, `discopy.peirce.gamma`, after Peirce's gamma graphs, beside `alpha` and `beta`. It adds extra operators on homsets for belief and desire modalities: maps Hom(x, y) → Hom(x, y), drawn as bubbles, the way cuts are negation on homsets in `alpha` and `beta`.
>
> Defaults to build from unless the code suggests better. Say on the pull request which you took:
> - The operators are indexed by an agent (Bel_a, Des_a), so "John believes" and "Mary wants" are different bubbles.
> - Belief obeys KD45 and desire obeys KD, and their laws go into the property matrix like the existing peirce laws.
> - Semantics: a functor into Rel over a set of worlds. Each modality is the box of an accessibility relation per agent (Kripke semantics), and cuts and lines of identity work as in `beta`.
> - Desire connects to the Hintikka-style "wants" in the interaction-net demo (rel-int/wiki#276, `content/alexis/inet_demo`; Montague pipeline in wiki#275). Make "John wants to find a unicorn" expressible in gamma with its de dicto and de re readings as different bubble placements, as a doctest or test.
>
> Read `alpha`, `beta`, `peirce.formula` and the ADRs first, and follow the repo's conventions (STYLE.md, changelog.d, a doctest for each public name). Do the work yourself, no further threads. If one design choice really needs toumix, ask it as a single question with your recommended option on the pull request, and keep building on that default. Reply to this thread when it's ready for review, with what is built and the one open question if there is one.

- [WIP] @T-01a266b5-2026-12-11 20:10 `discopy/peirce/gamma.py`: `Bel` and `Des` bubbles indexed by an agent, maps Hom(x, y) → Hom(x, y)
- [WIP] @T-01a266b5-2026-12-11 20:10 Kripke semantics: the standard translation into beta, a world wire and the box of an accessibility relation per agent, evaluated by a `Model`
- [WIP] @T-01a266b5-2026-12-11 20:10 KD45 for belief and KD for desire as laws of `Model` in the property matrix
- [WIP] @T-01a266b5-2026-12-11 20:10 "John wants to find a unicorn", de dicto and de re as two bubble placements, as a doctest
- [WIP] @T-01a266b5-2026-12-11 20:10 tests in `test/peirce/gamma.py`, the API page, a changelog fragment, every check of CONTRIBUTING.md
