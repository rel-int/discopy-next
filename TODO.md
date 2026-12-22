> also start a thread to improve drawings for categorial grammars with an extra horizontal wire between the words, stacked upon the double diagram drawing PRs

Read as: one wire runs left to right through the word boxes, while their grammatical wires still go down. Stacked on `amp/double` (#1296), whose own `TODO.md` this replaces on this branch.

- [x] a first picture of a real sentence: `side_wire` on a drawing, `words_first` and `draw(word_wire=True)` on a categorial diagram, no existing baseline changed
- [x] @toumix says whether that is the wire he meant: "yes that's what i had in mind" (2026-12-22), of the picture where it sticks out at the two ends, so it stays as drawn
- [ ] @toumix confirms the new names: `Drawing.side_wire`, `categorial.Diagram.words_first`, `word_wire`
- [ ] draw through `discopy.drawing.to_drawing` once #1334 is merged, so that `word_wire` fits labels left to right too
- [ ] regenerate `docs/_static/lambek/word-wire.svg`, new here, once `amp/double` has `main` merged in, which draws an application as a triangle
