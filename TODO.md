> no approve yet. code fine, 3 things to fix, CI still running.
>
> ran on head a454e81, `--skip-extra`: copydiscard, drawing/string, drawing/backend, manim, rewrite doctests + test/drawing/string.py → 271 passed. pflake8, ruff clean. probed `Copying`/`Discarding` on boxes with 0, 1, 2 wires each side, t from 0 to 1: no crash, `eval(repr(step)) == step` with and without dagger.
>
> 1. `docs/_static/drawing/composition.gif` is stray. its doctest (`drawing/string.py` ~L2464, `Drawing.then`) goes through matplotlib `to_gif`, which this PR does not touch. rendered it on head: byte-identical to `main`'s gif, not to the one committed here (32193 vs 43641 bytes). leftover from 06dc1e64e, whose svgs were reverted but the gif not. → `git checkout origin/main -- docs/_static/drawing/composition.gif`
> 2. encoder fix does not reach the gif already in docs. `docs/_static/rewrite/eckmann-hilton-manim.gif` still has white as (252,252,255) and yellow (252,252,0) pixels: it re-renders only when its `.py` is missing or `OVERRIDE_DOCTEST_IMAGES`. → set the flag, run `Rewrite.to_manim`'s doctest, commit the new gif. otherwise the `fixed` fragment says a thing the docs don't show.
> 3. `changelog.d/amp-copying.added.md` L2 cites next#1015 (merged, the laws-as-rewrites PR). the names land here → next#1146.
>
> nits inline.

- [WIP] @T-3928fdbf-2026-12-23 18:31 Restore main's composition.gif
- [WIP] @T-3928fdbf-2026-12-23 18:32 Re-render eckmann-hilton-manim.gif through the new encoder
- [WIP] @T-3928fdbf-2026-12-23 18:32 Cite next#1146 in amp-copying.added.md
- [WIP] @T-3928fdbf-2026-12-23 18:32 Nits: drop or test collapse's height guard, one label size in draw_wires
