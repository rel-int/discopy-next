> > P2: This marker is always black, so it disappears on black wire regions and in dark-mode SVGs. Draw the circle through the same foreground/adaptive stroke handling as the crossing wires instead of hard-coding its edge colour.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1164#discussion_r4915911575
>
> > P3: This assertion does not verify that the extra path is closed: it drops the final node without checking that it repeats the first. Retain the node IDs and assert the endpoints match so an open polyline cannot satisfy the crossing test.
>
> — cubic-dev-ai, https://github.com/rel-int/discopy-next/pull/1164#discussion_r4915911589

- [WIP] @T-01a2744a-2026-12-14 16:00 Draw the circle as four Bezier arcs in the wires' foreground colour, adaptive on the neutral canvas, so it turns white in dark mode and over a black region
- [WIP] @T-01a2744a-2026-12-14 16:00 Test that the circle is closed and takes the wire colour
