`discopy.double`, double categories one level at a time, beginning with
`discopy.double.monoidal`, the free double category: a `Wire` that
is vertical or, with `is_horizontal=True`, horizontal, a `Ty` of such wires
only, vertical by default, a `Slice` of monoidal diagrams over it, a `Box`
with horizontal wires `left` and `right`, `>>` and `@` as vertical and horizontal composition, `Diagram.sides`, and a
`Diagram` stored as a composition of `Staircase` layers along one
`Diagonal`, with `flip` its mirror image along the other
([next#1296](https://github.com/rel-int/discopy-next/pull/1296)).
