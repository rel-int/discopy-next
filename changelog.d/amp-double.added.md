`discopy.double`, double categories one level at a time, beginning with
`discopy.double.monoidal`, the free double category with pinwheel
composites: a `Diagram` is any slice along one `Diagonal`, with `Diagram.flip` its
mirror image along the other, a `Box` a square with
proarrows `left` and `right`, `>>` and `@` compose squares vertically and
horizontally and `Diagram.sides` reads a square's four sides
([next#1296](https://github.com/rel-int/discopy-next/pull/1296)).
