> discopy/rewrite.py:1584
> P2: `Inequation.dagger` drops diagram equations’ `space` attribute, so `Equation(..., space=2).dagger()` changes layout and `dagger().dagger()` is not equal to the original. Preserve `space` when reconstructing equation subclasses.
> 
> 
> discopy/rewrite.py:970
> P2: Captioned GIFs drop the laxator between consecutive layers, causing a visual jump whenever their layouts differ. Build captioned output from `self.moves` or preserve the inter-layer interpolation frames.
> 
> 

- [WIP] @T-38162d3d-2026-12-12 10:22 rewrite.py:1584 a dagger keeps the space of an equation
- [ ] rewrite.py:970 captioned gifs keep the laxators between layers
