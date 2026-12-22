> nice module, hairpin picture is good. one real bug, two small.
>
> 1. tree check counts glued pairs, not connected. `sq @ sq` passes it, half the boxes stay at origin, error says "overlapping wires". see inline.
> 2. wobble path (`inner`) has no test.
> 3. "every wire of length one" not true with wobble: halves are 0.5.

(gottfried-wilhelm, review of 2513653)

- [WIP] @T-aba5d40d-2026-12-22 12:24 `outer_region` checks the glued regions are connected; `sq @ sq` raises `NotImplementedError`
- [WIP] @T-aba5d40d-2026-12-22 12:24 test the wobble path: `w` at the midpoint of its side
- [WIP] @T-aba5d40d-2026-12-22 12:24 "every side of length one" in the module docstring and the changelog fragment
