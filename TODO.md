> fix the bug that box width doesn't scale with the labels when we go left to right

- [x] Size each box for the direction of the page it is drawn on, not only the direction of its category, so that draw(left_to_right=True) fits labels
- [x] Regression test through draw/to_drawing, changelog fragment, before/after picture
