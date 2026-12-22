> new feature request: we need a way to draw pasting diagrams i.e. the Poincarré duals of string diagrams. this should work for drawing diagrams for all the hierarchy, implemented as a new module discopy.drawing.pasting with the current module renamed to discopy.drawing.string both with a class Diagram which replaces the current Drawing

- [x] toumix rules on the design questions of the pull request: how a pasting diagram represents regions, wires and boxes at each level, and how the rename is staged
- [WIP] @T-4b5bff25-2299-4059-88e8-198cd8caa75c-2026-12-22 21:00 rename discopy.drawing.planegraph to discopy.drawing.string and its Drawing to Diagram, behaviour and baselines unchanged, with the deprecation aliases toumix rules on
- [ ] discopy.drawing.pasting.Diagram: the Poincare dual of a string.Diagram, regions as points, wires as arrows and boxes as 2-cells, for monoidal diagrams
- [ ] extend pasting to the rest of the hierarchy as ruled: braided and symmetric crossings, rigid and pivotal cups and caps, traces and feedback, spiders, coloured regions of 2-categories
- [ ] a to_pasting or draw(pasting=True) entry point on every diagram, rendered by the existing backends
- [ ] docs: docs/api/drawing.rst, doctests with baselines under docs/_static/drawing/pasting/, an ADR for the rename
- [ ] changelog fragments: added for pasting, changed for the rename
- [ ] measure every open pull request that touches planegraph.py or Drawing against the rename and name the conflicts on the pull request
