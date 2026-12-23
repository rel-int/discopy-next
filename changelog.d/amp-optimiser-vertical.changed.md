`drawing.optimiser.to_drawing` draws every wire vertical, keeps the margins of
the string drawing, so it is never wider, and centres the ports of each box
unless that widens the drawing; `OpenQP.solve` and `to_drawing` take no weights ([next#1363](https://github.com/rel-int/discopy-next/pull/1363)).
