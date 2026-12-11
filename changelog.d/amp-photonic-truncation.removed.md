`discopy.photonic.core.diagram.PhotonNumberPreservation` and the
`photon_preservation_behaviour` of a box, and the classes `Mode` and `Bit`
with their `Mode.from_tree` and `Mode.cast`: `isinstance(ty, Mode)` no longer
holds, a tree of `Mode(n)` no longer loads, and `Mode(n)` is now a plain
`Ty` ([next#1077](https://github.com/rel-int/discopy-next/pull/1077)).
