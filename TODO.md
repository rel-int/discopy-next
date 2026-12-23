> "wires in a non-self-dual pivotal category come with arrows going from each dual to its object"

Ruling 2 of Alexis (toumix), relayed from thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f, stacked on #1292:

> So in a pivotal category whose wires aren't self-dual, every wire carries an arrowhead showing its orientation, pointing from the dual towards the object. A wire of type X and one of type X^* (X.r) point opposite ways, so along a cup or a cap the arrow runs continuously from the dual leg to the object leg. Self-dual wires (e.g. `frobenius`, or compact with X.r == X) get no arrows. Check the convention against how Selinger's survey and the dodo book draw oriented wires, and say if his phrase reads otherwise. This is a bigger change, so make it its own pull request stacked on #1292, in every backend including manim (the arrows have to move with wires during #1293's slides).

- [x] `pivotal.Wire.orientation`: 1 for an object, -1 for its dual, `None` when self-dual
- [x] `Backend.draw_orientation`, an arrowhead halfway along each oriented wire, in matplotlib, TikZ and Typst, manim through the SVG
- [x] the arrows of the curves of a slide, `Backend.draw_layer`
- [x] a test that the arrows of cups, caps and a snake follow each other and that spiders get none
- [x] fix `copy.copy` of a wire stripping a transparent colour from the original, which broke drawing a transparent twist once its orientation was computed; the copy losing its ribbon is #1299
- [x] regenerate the baselines and list them in the description
- [ ] arrows on the strands of swaps, braids and permutations in `compact`
- [x] stacked on #1293 through #1292: arrows on its rails, and one at the turn of each half circle of a matching, both lost on merging it
- [x] 🚀 asks for `Wire.orientation`, `Backend.orientation`, `Backend.draw_orientation` and `DRAWING_DEFAULT["arrowhead"]`
