> also start a thread to improve drawings for categorial grammars with an extra horizontal wire between the words, stacked upon the double diagram drawing PRs

> word_wire should be a Ty not a boolean, the empty type if needed but some empty labeled wire by default
> also don't draw the expanded boxes for type raising etc. just use the name of the rules so the diagram is smaller

> use the short names eg BX

Read as: one wire runs left to right through the word boxes, while their grammatical wires still go down. Stacked on `amp/double` (#1296), whose own `TODO.md` this replaces on this branch.

- [x] a first picture of a real sentence: `side_wire` on a drawing, `words_first` and `draw(word_wire=True)` on a categorial diagram, no existing baseline changed
- [x] @toumix says whether that is the wire he meant: "yes that's what i had in mind" (2026-12-22), of the picture where it sticks out at the two ends, so it stays as drawn
- [x] @toumix on the new names: "words first should be the default, no need for a method, otherwise lgtm" (2026-12-23), so `words_first` is gone and `word_wire`, `categorial.Curry.combinator` and `Drawing.side_wire` stay, the last until the shared design of side wires replaces it
- [x] the words come first with `word_wire=Ty()` too, which redraws two existing baselines, `drawing/categorial-grammar.svg` and `peirce/headline.svg`: @toumix, "redraw the pictures they look much better now even without the wire" (2026-12-23)
- [ ] the shared design of side wires with #1341 is agreed on #1297: not merged before
- [ ] once #1334 is merged, take its `left_to_right` in `categorial.Diagram.to_drawing`, which would refuse it, so that boxes fit their labels left to right too
- [x] redraw `lambek/word-wire.svg` and `forward-composition.svg`, new here, and the two redrawn baselines, now that `amp/double` has `main` merged in, which draws an application as a triangle and labels as LaTeX
- [x] `word_wire` is a `Ty`: a wire with an empty label by default, `Ty()` for no wire
- [x] type raising and the compositions drawn as one box with the short name of their rule: `FTR`, `BTR`, `FC`, `BC`, `FX`, `BX`
