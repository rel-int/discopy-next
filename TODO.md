[Gottfried's review](https://github.com/rel-int/discopy-next/pull/1578#pullrequestreview-6488790811):

> LaTeX bracket and name fixes look right. One blocker in the bubble rotation, three small things inline.
>
> blocker: `g.r.r` and `g.r.l` break when an arg has dom and cod of different length. `rebuild` keeps the args unrotated, so the 2nd rotation reads `inside` from the wrong ends, gives index `-1`, and `to_drawing()` raises.

- [WIP] @T-6c38a5cf-83e9-4410-9e68-d2512d49c480-2026-12-24 00:14 Swap inner arities at odd winding, test asymmetric rotation, guard Typst and check blank labels, share delayed LaTeX and correct the fragment.
