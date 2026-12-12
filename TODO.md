> In rel-int/discopy-next, put in place proper doc and test machinery for the manim animations made by `Rewrite.to_manim`. Alexis (toumix) wants the manim-generated GIFs in the docs to be tested against the manim code that produces them, not by comparing GIF files for equality or up to a pixel threshold.
>
> Look at manim's own test machinery first, for example `manim.utils.testing`'s `frames_comparison` decorator and its control data, and reuse it if it fits. Also consider testing the scene's mobject data at sampled times (point coordinates, colours, z-order), which is deterministic and independent of the GIF encoder. Decide which fits best, then:
> - make doctests that write a manim GIF (through `to_manim(path=...)`) check it this way, regenerating the GIF only when the code's output changes;
> - add a pytest helper the steps' tests can use;
> - make it work in CI, where manim is an optional extra, and document how to regenerate the control data.
>
> A direction from Alexis that may settle your design: give manim a term language, the way `discopy.lean` compiles diagrams and laws to Lean terms. `to_manim` would first build a term, a syntax tree of the scene (the mobjects, the animations with their rate functions and run times, the order they play in), which can be printed as the manim Python code that renders it. Tests and doctests then check equality of terms, not of rendered frames or GIFs, and the GIF is only regenerated from the term. Look at how `discopy.lean` does it and follow the same pattern where it fits. Keep frame comparison only if something can't be checked on the term (for example the 3D ribbon simulation's numbers), and say what in your reply.

- [WIP] @T-01a26b89-2026-12-12 18:42 discopy.manim: a term of the scene, printed as manim code, evaluated to the scene
- [ ] Rewrite.to_manim builds its term first, with doctest= checking a GIF against its term
- [ ] a pytest helper: the term of a step's scene, and its mobject data at sampled times
- [ ] a doc GIF made this way, CONTRIBUTING on regenerating the control data, changelog fragment
