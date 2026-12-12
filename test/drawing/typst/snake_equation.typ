#import "@preview/cetz:0.5.2": canvas, draw
#set page(width: auto, height: auto, margin: 0.2cm)

#canvas(length: 1in, {
    import draw: *
    line((0, 0), (3, 0), (3, 1), (0, 1), close: true, fill: rgb("#ffffff"), stroke: rgb("#ffffff") + 1pt)
    bezier((1, 0.75), (0.5, 0.5), (0.6667, 0.75), (0.5, 0.6667), stroke: rgb("#000000") + 1pt)
    bezier((1, 0.75), (1.5, 0.5), (1.3333, 0.75), (1.5, 0.6667), stroke: rgb("#000000") + 1pt)
    line((0.5, 0.5), (0.5, 0), stroke: rgb("#000000") + 1pt)
    line((2.5, 1), (2.5, 0.5), stroke: rgb("#000000") + 1pt)
    bezier((1.5, 0.5), (2, 0.25), (1.5, 0.3333), (1.6667, 0.25), stroke: rgb("#000000") + 1pt)
    bezier((2.5, 0.5), (2, 0.25), (2.5, 0.3333), (2.3333, 0.25), stroke: rgb("#000000") + 1pt)
    content((0.5625, 0.6875), "n.r", anchor: "west")
    content((1.5625, 0.6875), "n", anchor: "west")
    content((2.5625, 0.9375), "n.r", anchor: "west")
})
