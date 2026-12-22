> gottfried-wilhelm, review 6467174574: "**blocking:** `closed.monoidal.Diagram.to_drawing(self)` and `closed.symmetric.Diagram.to_drawing(self)` take no `left_to_right`. so drawing any closed diagram or box against its direction now crashes, works on main [...] fix: pass `left_to_right` through in both, like the other four. add a closed box to `test_labels_fit_a_page_drawn_against_the_category` so it stays caught. non-blocking: [...] a class attribute for the drawing functor, read once in `monoidal.Diagram.to_drawing`, would drop all six and make this bug impossible. ok as follow-up issue."

- [x] Pass left_to_right through closed.monoidal and closed.symmetric, with closed boxes in the regression test
- [x] File the drawing-functor class attribute as a follow-up issue, filed as #1338
