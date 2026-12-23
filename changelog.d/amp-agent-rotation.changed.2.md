`rigid.Diagram.snake_removal` returns the rewrite of the diagram to its normal
form by exact moves, interchanges, of one box or of a box with a block of
layers, and yanks, rather than yielding the diagrams in between, which
`rigid.Diagram.normalize` still yields; `monoidal.Diagram.rewrite_to` finds the
interchange of a box with a block
([next#1289](https://github.com/rel-int/discopy-next/pull/1289)).
