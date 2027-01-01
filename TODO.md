> box labels still overflow, start a parallel make sure we fix that once and for all

- [x] Measure every case on main: fontsize, figsize, left_to_right, fixed width and height, daggers, nested boxes, frames, matplotlib, TikZ and Typst
- [x] Set every box label of a drawing at the largest size up to the one asked for at which each fits inside its box, in every backend
- [x] Regression test through draw, docs and changelog fragment
- [WIP] @T-8c30ac28-2026-12-23 09:07 Show Alexis before and after of every baseline that changes, and ask for his ruling
