> Draw braids twice as long: each crossing should curve all the way to its box boundary, filling its layer's full height, instead of crossing in a short middle section with straight bits above and below. This should hold for braids in general (plain wires and ribbons), so the plain braid drawing changes too and its SVG baselines move. The physics thread (T-3928fdbf-2c47-411d-92a8-d1495e8bd1cc) is changing plumbing heights at the same time, so agree with it which branch takes the braid change to avoid conflicts, and compare the redrawn baselines side by side.

- [x] the strand of a braid or a swap curves over its layer's full height, and a dual rail braid's ports sit on its layer's boundary
- [WIP] @T-17dbb264-2026-12-12 19:04 the baselines redrawn and compared side by side
