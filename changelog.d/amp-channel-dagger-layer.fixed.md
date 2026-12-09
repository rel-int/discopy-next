A box rebuilt with fields its constructor does not take, e.g. the types of a
dagger or a delay, builds its layer again once they are set, so the layer of
`photonic.DualRail(1).dagger()` goes from `qmode @ qmode` to `qubit` as the
box does, and `foliation` of a diagram ending in it, as in the notebook
`optyx/feed_forward_example`, composes again.
