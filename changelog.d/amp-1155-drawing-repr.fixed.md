`eval(repr(drawing))` reads back a `Drawing` that draws as the drawing, e.g.
that of a plain box, a conjugate, a transpose or a frame: a box read back is
given its drawing attributes at their default, `frame_corner` and `frame_name`
among them, and the repr of a `monoidal.Wire` carries its drawing flags, e.g.
`frame_boundary`, as keyword arguments
([next#1155](https://github.com/rel-int/discopy-next/issues/1155)).
