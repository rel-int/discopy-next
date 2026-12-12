#import "@preview/cetz:0.5.2": canvas, draw
#set page(width: auto, height: auto, margin: 0.2cm)

#canvas(length: 1in, {
    import draw: *
    line((0, 0), (2, 0), (2, 0.5), (0, 0.5), close: true, fill: rgb("#ffffff"), stroke: rgb("#ffffff") + 1pt)
    bezier((0.5, 0.5), (0.716, 0.329), (0.5, 0.425), (0.59, 0.3725), stroke: rgb("#000000") + 1pt)
    bezier((1.284, 0.171), (1.5, 0), (1.41, 0.1275), (1.5, 0.075), stroke: rgb("#000000") + 1pt)
    bezier((1.5, 0.5), (0.5, 0), (1.5, 0.25), (0.5, 0.25), stroke: rgb("#000000") + 1pt)
    content((0.5625, 0.4375), "x", anchor: "west")
    content((1.5625, 0.4375), "x", anchor: "west")
    content((0.5625, 0.1875), "x", anchor: "west")
    content((1.5625, 0.1875), "x", anchor: "west")
})
