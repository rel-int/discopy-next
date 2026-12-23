Ribbon diagrams and rewrites draw two rails per wire by default, including
in GIFs and Manim. Pass `dual_rail=False` for single wires.
`balanced.DualRailStep` animates ribbons in space with `discopy.drawing.strip`.
`Twisting`, `BoxTwisting` and `traced.balanced.Yanking` show both faces of
the ribbon. In Reidemeister I the bend of a cup or cap turns over and lies
flat between two concentric semicircles. Each leg takes half the twist and
bows in depth to make up the difference in arc lengths. Each link of both
edges and every cross-section of the mesh keep their lengths
([next#1133](https://github.com/rel-int/discopy-next/pull/1133)).
