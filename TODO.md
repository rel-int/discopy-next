> Refactor `discopy/quantum/channel.py` so that `Channel` is parameterised by a dagger compact closed category C, the CPM-style construction over C, with today's `Channel` being the channels of complex tensors, i.e. `Channel` is `Channel[Tensor[complex]]`.
>
> What I want, from toumix:
> - `CQ` holds a pair of objects of C (classical, quantum) instead of hard-coding `Dim`; `to_dim` becomes the doubling into C's objects.
> - `then`, `dagger`, `tensor`, `swap`, `permutation`, `cups`, `caps`, `trace` and `double` go through C's own operations (composition, dagger, cups/caps, conjugate) rather than through `Tensor` directly. `to_tensor` becomes the doubling functor into C.
> - The classical wires, `copy`, `spiders`, `merge`, `measure`, `encode`, `discard` need classical structure that a bare dagger compact category does not give. Default: they use C's spiders, so they require C to be a dagger hypergraph/Frobenius category (as `Tensor` is) and raise a clear error otherwise, while the pure quantum part (CPM) only needs dagger compact. Note the decision in the PR so I can overrule it in one word.
> - `Channel[float]` and other dtype subscripts keep working as shorthand for `Channel[Tensor[float]]`, and every existing doctest, test, pickle, serialisation and the `quantum.channel.Functor` keep passing unchanged.
> - Add at least one doctest instantiating it over a second dagger compact category from the library, if one fits, to show the parameterisation is real.
>
> Follow the repo's AGENTS.md and STYLE.md. Do the work yourself; do not create another thread. Reply to this thread when it is done, or if you hit a design decision you think I need to make.
>
> One more from toumix: the existing photonic channel (in `discopy.photonic`, formerly optyx) should be refactored the same way, as an instance of the same channel construction parameterised by a dagger compact category, rather than its own separate implementation. Keep its current behaviour and tests passing.
>
> Correction from toumix on subscripts: no dtype shorthand. The parameter is always the full category, e.g. `Channel[Tensor[float]]` and `Channel[Tensor[complex]]`, with `Channel` defaulting to `Channel[Tensor[complex]]`. `Channel[float]` and other dtype subscripts should no longer be accepted; update the existing doctests and tests that use them (such as the `Channel[float]` pickle doctest) to the full form.

- [x] quantum.channel: Channel[C] over a dagger compact C, CQ a pair of objects of C, its structure through C's own operations
- [x] classical wires from C's spiders, a clear error over a category without them; the decision on the PR
- [x] subscripts are categories only: Channel[Tensor[float]], tests and doctests updated
- [x] doctests over frobenius.Diagram and compact.Diagram
- [ ] photonic: Channel.double through quantum.channel.Channel over photonic diagrams
- [ ] checks of CONTRIBUTING.md, property matrix against the baseline, changelog
