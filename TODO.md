> merge 995 into 994, then on 994 keep looking for more simplifications brought by the changes of 995

- [WIP] @T-01a25126-3329-7795-8453-9309e8fa335b-2026-12-09 19:23 One generic dual rail image for structural boxes: the DualRail factory of the box's first base that has one, on the rails of its typed fields, replacing the hand-written dual_rail of Twist, Braid, Swap, and ribbon Cup and Cap
- [ ] Rename the remaining box hook so it no longer clashes with optyx's own dual_rail(), which made to_braided raise TypeError on optyx channels; add a regression test
- [ ] Changelog fragment for optyx's to_braided
