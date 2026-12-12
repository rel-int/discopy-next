#import "@preview/cetz:0.5.2": canvas, draw
#set page(width: auto, height: auto, margin: 0.2cm)

#canvas(length: 1in, {
    import draw: *
    line((0, 0), (2, 0), (2, 0.5), (0, 0.5), close: true, fill: rgb("#ffffff"), stroke: rgb("#ffffff") + 1pt)
    bezier((1, 0.25), (0.5, 0), (0.6667, 0.25), (0.5, 0.1667), stroke: rgb("#000000") + 1pt)
    bezier((1, 0.25), (1.5, 0), (1.3333, 0.25), (1.5, 0.1667), stroke: rgb("#000000") + 1pt)
    content((0.5625, 0.0625), "n.r", anchor: "west")
    content((1.5625, 0.0625), "n", anchor: "west")
})
