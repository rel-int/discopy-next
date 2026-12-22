> old trees break here. `dumps(Channel[float].id(Q(Dim(2))))` on main writes factory `"quantum.channel.Channel[float]"`; `loads` of it on this head raises `TypeError: A channel is over a dagger compact category, ... got <class 'float'>`, before `Channel.from_tree` runs. complex ones load fine (factory has no subscript).
>
> fix one of two:
> - map an old dtype factory `Channel[<dtype>]` to `Channel[Tensor[<dtype>]]` when loading, so the changelog promise holds
> - or say in `amp-channel-over-category.changed.2.md` that real channels saved before don't load
>
> a tree with `"inside"` and no `"convention"` only existed on this branch, 11 to 18 december: main writes `"array"`. this path and the `"inside"` half of the docstring and changelog convert a format never released, and no test hits it. drop it?
>
> nit: `the` alone on its line, reflow the paragraph.

- [WIP] @T-9055ebe2-aa57-4d37-9df8-059cdb37bf80-2026-12-22 00:28 Load legacy dtype factories, test both legacy formats and current trees, and reflow the docstring.
