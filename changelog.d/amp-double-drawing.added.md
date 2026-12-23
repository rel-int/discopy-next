`discopy.drawing.double`, the drawing of `discopy.double` with horizontal wires
drawn horizontally: `Diagram.draw` and `Staircase.draw` glue the drawings of
their layers along the staircases they share, with every wire a straight line
and every box the region between its two staircases, along either diagonal. The
gluing is associative on coordinates. A square `double.monoidal.Box` takes
drawing attributes such as `color`
([next#1344](https://github.com/rel-int/discopy-next/pull/1344)).
