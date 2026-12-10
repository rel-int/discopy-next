> Review 6286164068 by cubic-dev-ai[bot] on 797336d5:
>
> 1. discopy/op.py:168 [P2] The quotient drops the boundary here. `Category[Function].Equation` compares only the underlying graph, which ignores codomain, so arrows with different `cod` can compare equal. Include `arrow.dom, arrow.cod` in the key, as `Simple.Equation` does.
> 2. discopy/cat.py:1835 [P2] For a plain `Functor` whose domain is a free category, such as `monoidal.Diagram`, the new early branch passes whole composites to a callable `ar_map`. Previously composites were decomposed box by box. Restrict this branch to non-free domains (or monoidal diagrams whose layers `cat.Functor` cannot decompose) so `linear.cat.Arrow`, `feedback.cat.Arrow`, and `rewrite.Rewrite` keep box-by-box decomposition.
> 3. changelog.d/amp-grothendieck.added.md:1 [P3] Qualify that recovering Markov lenses and Myers' charts holds for cartesian base categories `C`.

- [x] discopy/op.py:168 include (arrow.dom, arrow.cod) in op.Category.Equation
- [x] discopy/cat.py:1835 restrict callable diagram shortcut to MonoidalCategory domains so free cat.Arrow subclasses keep box-by-box decomposition
- [WIP] @T-f10388ce-2026-12-10 18:56 changelog.d/amp-grothendieck.added.md qualify cartesian base category C
