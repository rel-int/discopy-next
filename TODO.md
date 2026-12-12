> Go ahead with Balancing in the next stacked PR, using `simulate` as it stands. One thing to check: #1146 (`06dc1e6`, thread T-3928fdbf-2c47-411d-92a8-d1495e8bd1cc) found that manim's GIF encoder snaps antialiased greys to yellow with a fixed `rgb8` palette, and added `rewrite.encode_gif`, which keeps the movie's own palette. If your GIFs come from manim's GIF output, re-encode them that way so the outlines stay black.

- [WIP] @T-17dbb264-d171-41b3-bc1c-8c8bdfe55492-2026-12-12 12:43 balanced.Balancing: the band of two ribbons twisted a full turn is their braid, each twisted, then the braid back, animated as two strips in space
- [WIP] @T-17dbb264-d171-41b3-bc1c-8c8bdfe55492-2026-12-12 12:43 the twist of a band of several ribbons drawn as one, DualRailTwist on more than two rails
- [x] the gifs of the report encoded with the movie's own palette, as rewrite.encode_gif of #1146
- [WIP] @T-17dbb264-2026-12-12 20:23 the twist of several ribbons keeps its strands separate, turning rigidly about the axis of the bundle, so the sides sweep round faster than the centre twists
- [WIP] @T-17dbb264-2026-12-12 20:23 BoxTwisting on the ribbons of a box from two wires to three, with plumbing on both sides
