> new feature request: we need a way to draw pasting diagrams i.e. the Poincarré duals of string diagrams. this should work for drawing diagrams for all the hierarchy, implemented as a new module discopy.drawing.pasting with the current module renamed to discopy.drawing.string both with a class Diagram which replaces the current Drawing

- [WIP] @T-4b5bff25-2299-4059-88e8-198cd8caa75c-2026-12-22 21:16 rename discopy.drawing.planegraph to discopy.drawing.string and Drawing to string.Diagram, behaviour and baselines unchanged, as ruled on #1329
- [ ] an ADR for the rename and the pasting duals, a changelog fragment
- [ ] toumix rules whether the old names keep a deprecation alias, which the ADR of 2026-11-20 forbids
