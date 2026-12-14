> > P2: This assertion does not prove that the crossing retains all swap wires: a missing wire is not included in `extra`, so the test still passes. Assert that the swap output is contained in the crossing output (or compare the wire-line multisets) before checking the single circle.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1164#discussion_r4915802057
>
> > P2: `Mask.draw_polygon` reads `self.current`, but this call runs before and instead of `Mask.draw_box`, the only initializer. Rendering a crossing with `picture.render(..., mask=True)` therefore raises `AttributeError`; initialize the crossing label/color in the mask backend before drawing it.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1164#discussion_r4915802073

- [WIP] @T-01a2744a-2026-12-14 15:53 Test that a crossing keeps every stroke of the swap, not only that it adds one circle
- [WIP] @T-01a2744a-2026-12-14 15:53 Mask: draw a crossing as the swap it is labelled, with no circle, so render(mask=True) does not crash
