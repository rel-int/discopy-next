> also start a thread to improve drawings for categorial grammars with an extra horizontal wire between the words, stacked upon the double diagram drawing PRs

> word_wire should be a Ty not a boolean, the empty type if needed but some empty labeled wire by default
> also don't draw the expanded boxes for type raising etc. just use the name of the rules so the diagram is smaller

> use the short names eg BX

Read as: one wire runs left to right through the word boxes, while their grammatical wires still go down. Stacked on `amp/double` (#1296), whose own `TODO.md` this replaces on this branch.

- [x] a first picture of a real sentence: `side_wire` on a drawing, `words_first` and `draw(word_wire=True)` on a categorial diagram, no existing baseline changed
- [x] @toumix says whether that is the wire he meant: "yes that's what i had in mind" (2026-12-22), of the picture where it sticks out at the two ends, so it stays as drawn
- [ ] @toumix confirms the new names: `Drawing.side_wire`, `categorial.Diagram.words_first`, `word_wire`, `categorial.Curry.combinator`
- [ ] once #1334 is merged, take its `left_to_right` in `categorial.Diagram.to_drawing`, which would refuse it, so that boxes fit their labels left to right too
- [ ] regenerate `docs/_static/lambek/word-wire.svg` and `forward-composition.svg`, new here, once `amp/double` has `main` merged in, which draws an application as a triangle
- [x] `word_wire` is a `Ty`: a wire with an empty label by default, `Ty()` for no wire
- [x] type raising and the compositions drawn as one box with the short name of their rule: `FTR`, `BTR`, `FC`, `BC`, `FX`, `BX`
