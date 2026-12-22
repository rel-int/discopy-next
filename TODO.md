> merge of `amp/smooth-render` brings STYLE.md line 5: "DisCoPy separates syntax from drawing ... a method such as `frame` delegates to its drawing function", drawing constants in `config`. merge resolved the other way: deleted `drawing.rigid.bend_sliding`, kept all slide drawing in `discopy/rigid.py`. so this PR now breaks the rule its own base just adopted.
> 
> blocking:
> 1. move `Track`, `on_rails`, `turned`, `slide`, `curves`, `glide` (rigid.py:1466-1917) to `discopy/drawing/rigid.py`, beside `snaking`. `BendSliding.frame` and `Rotating.frame` delegate, as `Snaking.frame` does (rigid.py:1420)
> 2. `GLIDE` (rigid.py:1753) goes in `config`
> 3. then `discopy/rigid.py` drops `from discopy.drawing.backend import Backend, wire_bezier_points` and `between` (rigid.py:63-64)
> 
> names move too (`rigid.on_rails` -> `drawing.rigid.on_rails`, ...), so the names ask lists the new paths.
> 
> rest of merge fine: `test/rigid.py` + rigid/drawing doctests pass here, only failures are osqp and graphviz missing in my orb.
> 

> Gottfried's review, and the rest of the names audit's table for #1293, relayed by the coordinator (T-01a29d4c): `BendSliding.start`, `radius` and `bounds` inlined into the bend renderer, the three `track`s merged into one bend-track constructor in `drawing.rigid`, `is_cup` removed, `Rotating.track` moved.

- [x] Move `Track`, `on_rails`, `turned`, `slide`, `curves`, `glide` to `drawing.rigid`; `BendSliding.frame` and `Rotating.frame` delegate to `bend_sliding` and `rotating`
- [x] Move `GLIDE` to `config` and drop the drawing imports of `rigid`
- [x] Inline `start`, `radius`, `bounds` into `bend_sliding`, merge the `track`s into `bend_track`, remove `is_cup`, move `Rotating.track` to `rotating_track`
- [x] Merge `turned` into `on_rails` and the endpoints of `slide`, and `curves` into the path extraction of `Backend`
- [x] Move `rigid.Diagram.to_drawing`, `nested_bends` and `Box.superscript` to `drawing.rigid`, remove `pivotal.Box.superscript`, keep `TemperleyLieb.to_drawing`, which already draws with the shared `Drawing.planar_matching`
- [x] Merge `Backend.fontsize_is_scale` and `TikZ.fontsize_is_scale` into one font-size conversion
- [x] Slides end in `f.r` with one definition of the endpoints (`terms_of` into the laws): waiting on toumix, see the names coordinator, filed as #1325
- [WIP] @T-32d3007d-2026-12-22 17:53 Remove `superscript` (`rigid.Box.superscript`, `drawing.rigid.superscript`, `Backend.draw_box_label`), labels come from `to_latex` only: toumix, relayed by the names coordinator
