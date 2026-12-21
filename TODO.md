Alexis (toumix) ruled: "DisCoPy drawing should use LaTeX rendering for the labels of boxes and wires, with the proper X \otimes Y, X \leftarrow Y e.g. for the output of Pack or Curry".

Make every drawing backend (matplotlib, TikZ, Typst, and manim's `to_manim` from #1066) typeset box and wire labels as LaTeX by default. Give types and boxes a LaTeX form: tensor as `X \otimes Y`, the closed types as `X \leftarrow Y` and `X \rightarrow Y` (e.g. the output of `Pack` or `Curry` in `discopy.closed`), adjoints as `X^r` and `X^l`, a dagger as `f^\dagger`, a transpose in rigid as `f^r` or `f^l`. Find any existing `to_latex`/`_repr_latex_`/`tikz` label code and build on it. Use matplotlib's mathtext so a full LaTeX install isn't required, with real `usetex` as an option, and keep a plain-text mode.

This changes many drawing baselines and doctest outputs. Regenerate them and list in the pull request which ones changed and which notebooks or docs images need re-rendering. Two other threads are changing `discopy/drawing` at the same time: T-01a2998b-c9e4-737c-b5bc-562996d356e2 (chopped top-right corner as the default box shape) and T-32d3007d-85e4-4ede-ad22-b52bedf1cf7a (#1293, boxes drawn turned along cups, rigid `Rotating` labels `f^r`/`f^l`). Merge `main` as they land and keep conflicts small.

- [x] `to_latex` on objects, types and boxes: tensor, closed exponentials, products, bangs, adjoints, delays, daggers, rigid transposes
- [x] box and wire labels as LaTeX in matplotlib (mathtext), TikZ and Typst, `labels="usetex"` and `labels="text"`
- [x] regenerate the drawing baselines, the TikZ and manim baselines and the doctest outputs
- [x] check the Typst output of the new labels
- [ ] list the changed baselines and the notebooks and docs images to re-render in the pull request
- [x] changelog fragment
- [ ] lint, ty, vulture, the suite
