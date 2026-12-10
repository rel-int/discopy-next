> Add `Rewrite.to_manim` beside `Rewrite.to_gif` in DisCoPy, so a rewrite can be rendered as a smooth manim animation instead of a GIF. Alexis (toumix) asked for it: "in general we should have discopy rewrites go to manim rather than to gif".
>
> Keep `to_gif` working, and make manim an optional dependency, so the library still imports and `to_gif` still runs without it. `to_manim` should give a manim scene or animation that continuously morphs each step of the rewrite, moving the nodes of DisCoPy's own drawings rather than crossfading. Cover `rewrite.Rewrite`, and the interaction-net `Rewriter` in `discopy.interaction` if it fits the same interface.
>
> Two pieces of related work are running now. rel-int/wiki#272 (`content/alexis/barbara.md`) has a `morph.py` that morphs between DisCoPy drawings by matching boxes by name and spiders, cuts and cups by kind. Thread T-8758461d-f74f-443f-bc26-fadf93971d5f is building a reusable rewrite-to-manim exporter on its own wiki branch. Read both and take what fits. The library version should be the general one, with tests and a doctest, following the repo's AGENTS.md and STYLE.md.
>
> Do the work yourself and do not start another thread. When it is done, reply to thread T-01a26175-0cf8-7430-bc5a-469bce85fd1f with the pull request and a rendered example.

- [x] Split Rewrite.frames into continuous moves, one function of time per layer and per laxator, which frames samples
- [x] Drawing.to_manim: a drawing as a manim mobject, drawn by DisCoPy's own backend
- [x] Rewrite.to_manim: an animation that plays each move continuously, with a doctest and tests
- [x] manim as an optional extra in all, its build dependencies installed by CI, the library importing without it
- [x] Say whether interaction.Rewriter fits: it has no frames to play
- [WIP] @T-9c3e1991-2026-12-10 22:44 Changelog fragment, next-checks, a rendered example
