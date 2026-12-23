# TODO

> Request from toumix (@user_01M60ZNDDTYM6A278J514WBXK5) in the discopy-drawing Space, rel-int/discopy-next, after seeing the monoidal QP layout of `discopy.drawing.optimiser` next to the string layout: "optimiser seems broken we want wire strictly vertical also we want to keep the same minimum margins between boxes and wires as the strict one".
>
> Another requirement from toumix in the Space: "also optimiser should make wires as central as possible".

- [x] wires strictly vertical, as a hard constraint: each wire is one variable from one box to the next
- [x] the minimum margins of the string layout, so the optimiser is never wider than `to_drawing`
- [x] no padding of cups and caps, so no wire jogs under a cap
- [x] centre each row of ports on its box, after the width is minimised
- [ ] toumix rules on the order of the cost (width, then centring, then box widths) and confirms the public names: `OpenQP.centring` added, `OpenQP.bends` and the `width`, `bend`, `square` weights of `solve` and `to_drawing` removed
