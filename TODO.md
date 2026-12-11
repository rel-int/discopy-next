> In rel-int/discopy-next, make `Rewrite.to_manim` return a manim `Scene` directly, so the user doesn't have to write a Scene subclass. Today you have to write:
>
> ```python
> class SpiralUnwinding(Scene):
>     def construct(self):
>         self.play(spiral(2).normalization().to_manim(run_time=.5, wire_labels=False))
>         self.wait()
> ```
>
> Alexis (toumix) wants `to_manim` to give back the Scene itself. Choose how this fits the existing API (for example, whether the animation stays reachable, and how a Scene is rendered or saved from Python, maybe through a `path=` argument like `to_gif`'s), and keep the doctest, tests and docs in line. Render the spiral(2) example with the new API to check it, then reply to thread T-01a26643-8f2d-7224-b7e1-6558e06c121d with the result, the new usage and a GIF. Do the work yourself, without creating other threads.

- [WIP] @T-5f24fd5b-2026-12-11 20:17 Rewrite.to_manim returns a Scene that plays the animation and waits, the animation at scene.animation, rendered to path= in the format of its extension
- [WIP] @T-5f24fd5b-2026-12-11 20:18 Doctest, tests and changelog fragment in line; spiral(2) rendered with the new API
