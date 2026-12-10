Subscripting a subclass of a subscripted class, e.g. `Circuit[float]`, raises
`TypeError` instead of building another class (S1-23), and a permutation with
no boundary where the objects have no `Nat`, e.g. `tensor.Diagram.permutation`,
raises a `TypeError` saying to give one, `symmetric.Diagram.nat` (S3-6), both of
[next#445](https://github.com/rel-int/discopy-next/issues/445), [next#1039](https://github.com/rel-int/discopy-next/pull/1039).
