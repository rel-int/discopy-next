> discopy/monoidal.py:2108
> P2: `unfold` inserts each unfolded diagram as one layer, so functor images containing parallel boxes are not converted to the documented one-box-per-layer form and the added doctest fails. Iterate through `box.to_staircases().inside` and compose each image layer separately.
> 
> 
> discopy/monoidal.py:4097
> P3: `repr(Equation(space=2))` now returns `monoidal.Equation(, space=2)`, which cannot be evaluated. Preserve the empty-term case when adding `space` to the representation.
> 
> 

- [x] monoidal.py:2108 unfold draws each image one box a layer
- [WIP] @T-38162d3d-2026-12-12 10:32 monoidal.py:4097 repr of an equation with no terms
