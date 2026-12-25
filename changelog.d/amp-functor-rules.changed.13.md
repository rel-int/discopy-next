**Breaking**: `Box.to_drawing` takes the drawing `functor` of the args of a bubble rather than a
list of their drawings, `to_drawing(args)`, so that drawing a box is its image under a drawing
functor: a rotated rigid box draws its rotated args with the same functor, where it raised
`NotImplementedError`, and `rewrite.Layer.frame` passes its functor to every box instead of
drawing the args of those holding a hole by hand
([next#1099](https://github.com/rel-int/discopy-next/pull/1099)).
