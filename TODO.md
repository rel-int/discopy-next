Implement the following design in discopy-next. Do the work yourself; do not create another thread.

1. Flip (a third-dimension symmetry of boxes). For every diagram class from monoidal up to and including balanced, add a `flip` operation that mirrors a diagram left to right: it reverses the order of tensor products on types and on layers, and sends each box to its flipped box (involutive, like `dagger` for the vertical axis and `transpose`/`conjugate` elsewhere). Keep it distinct from the existing symmetries and their axioms. Do not identify flip with dagger, conjugate, transpose, or adjoints. It defines a monoidal functor from a category to its reversed category (C → C^rev). In braided categories the flipped braid should be the braid itself (check the correct convention: the mirror of a crossing σ_{x,y} gives σ_{y,x}, with over/under preserved), and flip should commute with twist in balanced categories.

2. Half-twist. In balanced categories, add a half-twist typed as an order-reversing monoidal natural transformation from the identity functor to the flip functor: h_x : x → flip(x), with h_{x⊗y} given by braiding and h_x ⊗ h_y in the reversed order, and h composed with flip(h) equal to the twist (full twist). Check the exact coherence equations against the literature on half-twists (e.g. Bar-Natan / Snyder "balanced categories with half twists") and add them as laws/tests.

3. crossed_cups: add a class attribute `crossed_cups: bool = False` on compact diagrams. When False, the cups and caps for `x @ y` nest and the dual of `x @ y` is `y.r @ x.r`. When True (only allowed where there is a symmetry), they cross and the dual is `x.r @ y.r`. This concerns only how duals interact with the tensor product, not whether atomic objects are self-dual. Pick where to override it to True (likely frobenius) and say why.

The new public names (`flip`, `half_twist`, and `crossed_cups`) are working names. Alexis already chose `crossed_cups`. Ask him on the PR to confirm the others before merge. Context: Joseph (@daydream6728) struggled with nested vs crossing cups for multiple wires (the diagrammatic vs algebraic convention), the same issue as the doubling convention in rel-int/discopy-next#1121. If you find the PR or issue where Joseph raised it, link it.

---

- [x] `flip` on monoidal, braided and balanced diagrams, their types, wires, layers and boxes, with its laws
- [x] `flip_braid`: the flip of a braid is the braid of the flipped wires the other way round, over/under kept
- [x] `flip_twist`, `half_twist`, `HalfTwist` and the half-twist laws (Snyder–Tingley)
- [x] `compact.Diagram.crossed_cups`, crossed cups, caps, duals and rotation, with the coherence laws
- [ ] set `crossed_cups = True` in frobenius, after or inside #1267
- [ ] CI green
