> In rel-int/discopy-next, make `Rewrite.to_manim` able to draw any rewrite step, not only the moves it already animates (interchangers, slides, `Pull`, interaction-net substitutions). Alexis (toumix) wants this for a general step that replaces a sub-diagram L with R:
>
> 1. Dotted lines appear around the sub-diagram L in the drawing.
> 2. L turns into R using manim's default interpolation (a plain `Transform` from L's drawing to R's), while the rest of the diagram moves to its new place.
> 3. The dotted lines fade away.
>
> This becomes the fallback for any step that has no dedicated animation. Base it on `to_manim` as of #1124 (which makes it return a Scene) and #1129 (thread T-3928fdbf-2c47-411d-92a8-d1495e8bd1cc, which is changing easing and other parts of `to_manim` right now); work from whichever has landed and keep your changes easy to merge with both. Test it on a few rewrites, such as a box replaced by a composite of two boxes, and a step in the middle of a larger diagram. Render each one, step through the frames yourself, and check that nothing jumps and the outline stays around the changing part. Do the work yourself, without creating other threads, then reply to thread T-01a26643-8f2d-7224-b7e1-6558e06c121d with GIFs, mp4s and what you built.

- [ ] A step with no move of its own (Step.is_substitution) draws its domain, then its codomain, instead of raising
- [ ] Rewrite.to_manim plays a layer of substitutions: dotted outline around L, L transforms into R while the context moves, outline fades
- [ ] Render a box into two boxes, a step in the middle of a larger diagram, and a substitution followed by interchangers; step through the frames
- [ ] Tests, doctests and a changelog fragment
