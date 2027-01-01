`pivotal.Diagram.straighten`, the diagram with the fewest cups and caps for
its planar embedding: each box turns by the half turns of
`pivotal.Diagram.rotations` with `pivotal.Diagram.rotate_boxes`, then
`rigid.Diagram.yank`, the yanking half of `snake_removal`, yanks every snake,
with `pivotal.Diagram.turns` counting the half turns of each wire.
The count treats rotated boxes as single boxes; expanding their transposes can
introduce cups and caps.
`discolean/DisCoLean/Pivotal/` proves that a diagram with a colouring of its
regions that reaches its number of cups and caps has the fewest among the
diagrams equal to it
([next#1330](https://github.com/rel-int/discopy-next/pull/1330)).
