> Make every box in every DisCoPy diagram drawn by default with its top-right corner chopped off, so a box's orientation is always visible: its dagger, transpose and conjugate then show as the chopped corner moving (dagger: bottom right; transpose, the 180° rotation: bottom left; conjugate: top left). Alexis (toumix) asked for it.
>
> DisCoPy already draws some boxes with a cut corner (e.g. for daggers and transposes, and the interaction-net agents); find that code in `discopy/drawing/` and make it the default for every box at every level, in the matplotlib, TikZ, Typst and manim (`to_manim`, from #1066) backends. Keep a way to draw plain rectangles (an existing drawing parameter or a new one), and keep shapes that are not boxes (spiders, cups, caps, swaps, bubbles) as they are.
>
> This will change many GIF and image baselines and doctest outputs. Regenerate them, and list in the pull request which baselines changed and any notebooks or docs images that need re-rendering. Thread T-32d3007d-85e4-4ede-ad22-b52bedf1cf7a is working on #1289/#1291 in `drawing` and `rewrite` (box sliding round cups); merge `main` as they land.

- [x] Chop the top-right corner of every box by default, flipping the variants to dagger bottom right, transpose bottom left, conjugate top left, in every backend
- [x] Keep asymmetry=0 for plain rectangles, and non-box shapes as they are
- [x] Regenerate the image, GIF and manim baselines and doctest outputs
- [x] Changelog fragment, and list the changed baselines and notebooks to re-render in the PR
- [ ] Once #1293 lands, draw a lone transpose f.r as #1293's box at angle π (cut at its own top right, i.e. bottom left) with its label upside down, turning labels by the node's angle in every backend, rather than a second mechanism (input relayed from T-32d3007d via T-01a26175)
- [ ] Once #1294 lands, merge main and regenerate docs/_static/pivotal/quartet.svg (and the other baselines) with wire labels typeset as X^r
- [WIP] @T-01a2998b-c9e4-737c-b5bc-562996d356e2-2026-12-21 19:48 Ruling: box wires at least box_margin (.25, the wire-to-corner margin) apart, wider for their labels so no label meets a wire, an outline or the cut; regenerate the baselines
